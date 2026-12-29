module
public import NoGo.LocalCost
@[expose] public section

/-! # Weak measurement of any fixed finite tensor

This extends the gain argument of B. Fauseweh, FullDensity.lean, Lemma 3
(CC BY 4.0, see PROVENANCE.md). Both bounds refer to the *same* branch.
Only the dimension of the tensor enters the disturbance prefactor. -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended
open Finset Measurement
variable {Δ r R m : ℕ} {G : Graph Δ} {l u b w : ℝ} {J : Type}

structure Probe (G : Graph Δ) (r : ℕ) (J : Type) where
  D : Site G → Op G
  M : J → Site G → Op G
  dunit : ∀ i, LocalUnit i r (D i)
  munit : ∀ j i, LocalUnit i r (M j i)
  dsymm : ∀ i, Cost.Adj (D i) (D i)
  msymm : ∀ j i, Cost.Adj (M j i) (M j i)

lemma symm_line (A : Site G → Op G) (h : ∀ i, Cost.Adj (A i) (A i)) (m : ℕ)
    (i : Site G) : Cost.Adj (lineOp A m i) (lineOp A m i) := by
  intro x y
  simp only [lineOp,LinearMap.smul_apply,LinearMap.sum_apply,← Complex.ofReal_natCast,
    ← Complex.ofReal_inv,dotR_rmul,dotR_sum]
  exact congrArg _ (sum_congr rfl (fun j _ => h _ x y))

section Energy
variable {x z v₁ v₂ : State G} {p q e : ℝ}

lemma energy_both (C : Couplings G l u b w R) (hb : 0 < b)
    (he : G.Bipartite) (hg : Canonical (phys C.K C.K C.W) x)
    (hu : overlap v₁ v₁ = 1) (hv : overlap v₂ v₂ = 1)
    (hp : 1/4 ≤ p) (hq : 1/4 ≤ q) (hs : p+q = 1)
    (hc : |p*e0 C.K C.W v₁ + q*e0 C.K C.W v₂ - e0 C.K C.W z| ≤ e) :
    deltaE C.K C.W x v₁ ≤ 4*(deltaE C.K C.W x z + e) ∧
    deltaE C.K C.W x v₂ ≤ 4*(deltaE C.K C.W x z + e) := by
  have hh : p*deltaE C.K C.W x v₁ + q*deltaE C.K C.W x v₂ ≤ deltaE C.K C.W x z + e := by
    have h := congrArg (fun r : ℝ => r*e0 C.K C.W x) hs
    unfold deltaE
    linarith only [h,(abs_le.mp hc).2]
  have h₁ := delta_nonneg C hb he hg hu
  have h₂ := delta_nonneg C hb he hg hv
  constructor <;> linarith only [hh,h₁,h₂,mul_le_mul_of_nonneg_right hp h₁,
    mul_le_mul_of_nonneg_right hq h₂]
end Energy

namespace Probe
variable [Fintype J] {a v : ℝ} (P : Probe G r J)

def value (m : ℕ) (i : Site G) (z : State G) : ℝ := dotR z (lineOp P.D m i z)

def score (a : ℝ) (m : ℕ) (i : Site G) (z : State G) : ℝ :=
  Measurement.score a (lineOp P.D m i) (fun j => lineOp (P.M j) m i) z

lemma signal_le_score (ha : 0 ≤ a) (m : ℕ) (i : Site G) (z : State G) :
    P.value m i z ≤ P.score a m i z :=
  le_add_of_nonneg_right (mul_nonneg ha (sum_nonneg (fun _ _ => sq_nonneg _)))

lemma score_le (ha : 0 ≤ a) (hm : 0 < m) (i : Site G) {z : State G} (hz : overlap z z = 1) :
    P.score a m i z ≤ P.value m i z + a * Fintype.card J := by
  have h (j : J) : dotR z (lineOp (P.M j) m i z)^2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _)
      (mean_bound (contract_of_bound (line_bound (P.munit j) hm i)) hz)
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ ha)
  exact (sum_le_sum (s:=univ) (fun j _ => h j)).trans (by simp)

omit [Fintype J] in
lemma value_le (hm : 0 < m) (i : Site G) {z : State G} (hz : overlap z z = 1) :
    P.value m i z ≤ 1 :=
  (le_abs_self _).trans (mean_bound (contract_of_bound (line_bound P.dunit hm i)) hz)

lemma split {q k : ℕ} (ha : 0 ≤ a) (hk : 0 < k) (hq : 0 < q) (i : Site G) (z : State G) :
    ∃ j : Fin q, P.score a (q*k) i z ≤ P.score a k (lineSite i (k*j.val)) z :=
  split_score (line_averages P.D) (fun c => line_averages (P.M c)) ha hk hq i z

/-- The measured state may be any rotated state. No alignment hypothesis
or threshold smaller than one for the score parameter is required. -/
theorem gain (C : Couplings G l u b w R) (hb : 0 < b)
    (ha : 0 < a) (hv : 0 < v) (hm : 0 < m) (hmG : m ≤ G.n)
    (he : G.Bipartite) {x z : State G} (hg : Canonical (phys C.K C.K C.W) x)
    (hz : overlap z z = 1) (i : Site G) {c : J}
    (hvar : v ≤ axisVar (lineOp (P.M c) m i) z) :
    ∃ z' : State G, overlap z' z' = 1 ∧
      deltaE C.K C.W x z' ≤ 4 * (deltaE C.K C.W x z + cost Δ R r u w / m) ∧
      P.score a m i z + a*v^2/4 - (1+2*a*Fintype.card J)*(cost Δ R r u w / m) ≤
        P.score a m i z' := by
  let A (j : J) := lineOp (P.M j) m i
  let D := lineOp P.D m i
  have hd := symm_line _ P.dsymm m i
  have hs (j : J) := symm_line _ (P.msymm j) m i
  have hc (j : J) := contract_of_bound (line_bound (P.munit j) hm i)
  obtain ⟨p,q,y,y',hp,hq,hpq,hy,hy',_,_,hplus,hminus,h⟩ :=
    outcomes (hs c) (hc c) hz (mean_bound (hc c) hz)
  have hp0 : 0 < p := by linarith only [hp]
  have hq0 : 0 < q := by linarith only [hq]
  let δ (j : J) := p*(dotR y (A j y) - dotR z (A j z))^2 +
      q*(dotR y' (A j y') - dotR z (A j z))^2
  have hδ : (axisVar (A c) z)^2 / 4 ≤ ∑ j, δ j :=
    (weighted_variance hp0 hq0 hpq hplus hminus).2.trans
      (single_le_sum (f:=δ) (fun j _ => by unfold δ; positivity) (mem_univ c))
  let e := cost Δ R r u w / m
  have he0 : 0 ≤ e := div_nonneg (cost_nonneg _ _ _ _ _) (by positivity)
  have hJ : e/16 ≤ e := by linarith
  have hD := (abs_le.mp ((h _ e he0 hd
    (local_pair_double R u w _ _ (P.munit c) P.dunit hm hmG i)).trans hJ)).1
  have hspin := sum_le_sum (s:=univ) (fun j _ => gain_square hpq
    (mean_bound (hc j) hz) ((h _ e he0 (hs j)
      (local_pair_double R u w _ _ (P.munit c) (P.munit j) hm hmG i)).trans hJ))
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    sum_add_distrib (f:=fun j => p * dotR y (A j y)^2),← mul_sum (a:=p),← mul_sum (a:=q)] at hspin
  let S := Measurement.score a D A
  change v ≤ axisVar (A c) z at hvar
  have hgain : S z + a*v^2/4 - (1+2*a*Fintype.card J)*e ≤ p*S y + q*S y' := by
    dsimp only [S,Measurement.score,D,A]
    dsimp only [δ,A] at hδ
    linarith only [hD,mul_le_mul_of_nonneg_left hspin ha.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hvar 2) ha.le,
      mul_le_mul_of_nonneg_left hδ ha.le]
  obtain ⟨h₁,h₂⟩ := energy_both C hb he hg hy hy' hp hq hpq (z:=z)
    ((h _ e he0 (phys_symm C.kHerm C.kHerm (psd_of_gap hb.le C.wGap).isHermitian)
      (local_double C _ _ (P.munit c) (P.munit c) hm hmG i)).trans hJ)
  rcases le_total (S y) (S y') with hh|hh
  · refine ⟨y',hy',h₂,hgain.trans ?_⟩
    change _ ≤ S y'
    linarith only [mul_le_mul_of_nonneg_left hh hp0.le,congrArg (fun r : ℝ => r*S y') hpq]
  · refine ⟨y,hy,h₁,hgain.trans ?_⟩
    change _ ≤ S y
    linarith only [mul_le_mul_of_nonneg_left hh hq0.le,congrArg (fun r : ℝ => r*S y) hpq]

end Probe
end Hubbard.GraphPair.Reflect.Extended
