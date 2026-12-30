module
public import NoGo.TripletCutFilter
public import NoGo.TripletEffectComplete
@[expose] public section
/-! # Unrestricted triplet occupation in the half-filled extended model

The mode space includes every ordered pair of sites and all three triplet
components at once. No radius parameter is fixed or sent to infinity.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound Measurement
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {Δ K B : ℕ} {G : Graph Δ} {ι : Type}

open Filter
open scoped Topology
variable {R : ℕ} {l u b w : ℝ}

/-- The occupation of the full triplet Gram matrix is uniformly subextensive. -/
theorem unrestricted_triplet_gram_bound (Δ R : ℕ) {l u b w ρ : ℝ}
    (hl : 0 < l) (hb : 0 < b) (hρ : 0 < ρ) :
    ∃ V : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x : State G),
      V ≤ G.n → G.Bipartite → Canonical (phys C.K C.K C.W) x →
      0 ≤ unrestricted x ∧ unrestricted x < ρ * G.n := by
  let r := min ρ 1
  have hr : 0 < r := lt_min hρ zero_lt_one
  have hη : 0 < r/8 := by positivity
  have h1 : r/8 ≤ 1 := by linarith only [show r ≤ 1 from min_le_right _ _]
  obtain ⟨V,hV⟩ := unrestricted_of_local (Δ:=Δ) (R:=R) (u:=u) (w:=w) hl hb hr
    (by positivity : 0 < (((r/8)^4/2)/4)/4)
    (fun _ _ he => cut_of_filter hb hη h1 he
      (fun m α t => exists_filter_window Δ R m l u b w α t hb))
  refine ⟨V,?_⟩
  intro G C x hv he hg
  obtain ⟨h₀,h⟩ := hV C x hv he hg
  exact ⟨h₀,h.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))⟩

theorem unrestricted_triplet_form_bound (Δ R : ℕ) {l u b w ρ : ℝ}
    (hl : 0 < l) (hb : 0 < b) (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x : State G),
      N ≤ G.n → G.Bipartite → Canonical (phys C.K C.K C.W) x →
      ∀ a : AllMode G → ℂ,
      let y := ∑ p, a p • (allBonds G p x)
      dotR y y ≤ ρ * (G.n : ℝ) * ∑ p, ‖a p‖^2 := by
  obtain ⟨N, hN⟩ := unrestricted_triplet_gram_bound Δ R (l := l) (u := u) (w := w) hl hb hρ
  refine ⟨N, ?_⟩
  intro G C x hG hB hcan a
  exact (gram_rayleigh (allBonds G) (all_nonempty G) x a).trans
    (mul_le_mul_of_nonneg_right (hN C x hG hB hcan).2.le (by positivity))

theorem unrestricted_triplet_gram_limit (hl : 0 < l) (hb : 0 < b)
    (G : ℕ → Graph Δ) (C : ∀ n, Couplings (G n) l u b w R)
    (he : ∀ n, (G n).Bipartite) (hG : Tendsto (fun n => (G n).n) atTop atTop) :
    Tendsto (fun n =>
      sSup {y : ℝ | ∃ x : State (G n), Canonical (phys (C n).K (C n).K (C n).W) x ∧
        y = unrestricted x} / ((G n).n : ℝ)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨N, hN⟩ := unrestricted_triplet_gram_bound Δ R (l := l) (u := u) (w := w) hl hb (half_pos hε)
  filter_upwards [hG.eventually (eventually_ge_atTop N)] with n hn
  obtain ⟨x, hx⟩ := canonical_exists_triplet (phys (C n).K (C n).K (C n).W)
  refine normalized_sup_bound (Nat.cast_pos.mpr (G n).pos) hε ⟨_, x, hx, rfl⟩ ?_
  rintro y ⟨z, hz, rfl⟩
  exact (hN (C n) z hn (he n) hz).imp_right (fun h => h.le)

#print axioms unrestricted_triplet_gram_bound
#print axioms unrestricted_triplet_form_bound
#print axioms unrestricted_triplet_gram_limit
end Hubbard.GraphPair.Reflect.Extended.Triplet
