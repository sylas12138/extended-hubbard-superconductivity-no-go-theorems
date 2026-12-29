module
public import NoGo.PairUniform
public import NoGo.Gram

@[expose] public section
noncomputable section
namespace Hubbard.GraphPair.Singlet
open Matrix Finset Reflect Reflect.SpinBound Reflect.Extended Cost Rotation SpinBasis
open scoped ComplexOrder
variable {Δ R : ℕ} {t₀ u₀ b₀ w₀ : ℝ} {L : Graph Δ}
variable {x z : State L} {m M : ℕ} {f : Family L}

open Filter
open scoped Topology

/-- Ordered-pair convention of PR #97, §1. -/
def bonds (L : Graph Δ) (p : Site L × Site L) := singletBond p.1 p.2

def D (x : State L) := gram (bonds L) x

lemma pairs_nonempty (L : Graph Δ) : (univ : Finset (Site L × Site L)).Nonempty :=
  ⟨(⟨0,L.pos⟩,⟨0,L.pos⟩), mem_univ _⟩

def lambda (x : State L) := largest (bonds L) (pairs_nonempty L) x

lemma canonical_exists (H : Op L) : ∃ x, Canonical H x := by
  have hcont : Continuous (fun v : State L => dotR v (H v)) :=
    Complex.continuous_re.comp (continuous_overlap_map continuous_id
      H.continuous_of_finiteDimensional)
  obtain ⟨v,hv,hm⟩ := (compact_sector L L.n).exists_isMinOn
    (nonempty_sector (by omega)) hcont.continuousOn
  exact ⟨v,⟨hv.2,hv.1⟩,fun u h => isMinOn_iff.mp hm u ⟨h.2,h.1⟩⟩

/-- Theorem A in its uniform, finite-threshold form. -/
theorem eigenvalue_bound (Δ R : ℕ) {t₀ u₀ b₀ w₀ ε : ℝ}
    (ht : 0 < t₀) (hb : 0 < b₀) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {L : Graph Δ} (C : Couplings L t₀ u₀ b₀ w₀ R),
      N ≤ L.n → L.Bipartite → ∀ (x : State L), Canonical (phys C.K C.K C.W) x →
      0 ≤ lambda x ∧ lambda x < ε * (L.n:ℝ) := by
  obtain ⟨N,hN⟩ := weight_bound Δ R (u₀:=u₀) (w₀:=w₀) ht hb hε
  refine ⟨N,?_⟩
  intro L C hL he x hx
  obtain ⟨h₀,v,hv,hv'⟩ := gram_dual_majorant (bonds L) (pairs_nonempty L) x
  rw [Fintype.sum_prod_type] at hv'
  exact ⟨h₀,hv'.trans_lt (hN C hL he x v hx (normalized_dot hv).le)⟩

/-- Arbitrary complex pair wavefunctions may depend on the whole volume.
There is no support, symmetry or momentum assumption on a. -/
theorem pair_form_bound (Δ R : ℕ) {t₀ u₀ b₀ w₀ ε : ℝ}
    (ht : 0 < t₀) (hb : 0 < b₀) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {L : Graph Δ} (C : Couplings L t₀ u₀ b₀ w₀ R),
      N ≤ L.n → L.Bipartite → ∀ (x : State L), Canonical (phys C.K C.K C.W) x →
      ∀ a : Site L × Site L → ℂ,
      let y := ∑ p, a p • (singletBond p.1 p.2 x)
      dotR y y ≤ ε * (L.n:ℝ) * ∑ p, ‖a p‖^2 := by
  obtain ⟨N,hN⟩ := eigenvalue_bound Δ R (u₀:=u₀) (w₀:=w₀) ht hb hε
  refine ⟨N,?_⟩
  intro L C hL he x hx a
  exact (gram_rayleigh (bonds L) (pairs_nonempty L) x a).trans
    (mul_le_mul_of_nonneg_right (hN C hL he x hx).2.le (by positivity))

/-- Theorem A. All half-filled ground vectors (including degeneracy);
all sizes and allowed couplings varying along a sequence. -/
theorem eigenvalue_limit (ht : 0 < t₀) (hb : 0 < b₀)
    (G : ℕ → Graph Δ) (C : ∀ n, Couplings (G n) t₀ u₀ b₀ w₀ R)
    (he : ∀ n, (G n).Bipartite) (hG : Tendsto (fun n => (G n).n) atTop atTop) :
    Tendsto (fun n =>
      sSup {y : ℝ | ∃ x : State (G n), Canonical (phys (C n).K (C n).K (C n).W) x ∧ y = lambda x}
        / ((G n).n:ℝ)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨N,hN⟩ := eigenvalue_bound Δ R (u₀:=u₀) (w₀:=w₀) ht hb (half_pos hε)
  filter_upwards [hG.eventually (eventually_ge_atTop N)] with n hn
  obtain ⟨x,hx⟩ := canonical_exists (phys (C n).K (C n).K (C n).W)
  refine normalized_sup_bound (Nat.cast_pos.mpr (G n).pos) hε ⟨_,x,hx,rfl⟩ ?_
  rintro y ⟨z,hz,rfl⟩
  exact (hN (C n) hn (he n) z hz).imp_right (fun h => h.le)

end Hubbard.GraphPair.Singlet
