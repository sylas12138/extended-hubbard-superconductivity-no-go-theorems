module
public import NoGo.TripletFilter
@[expose] public section
/-! # Quantitative single-outcome transfer from first commutator estimates -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Matrix Finset SpinBound Measurement
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {Δ : ℕ} {G : Graph Δ}

lemma scaled_bracket_bound (Q A : Op G) {α t : ℝ}
    (ha : 0 < α) (ht : 0 ≤ t) (hq : OpBound Q 1)
    (hc : OpBound (bracket Q A) (8*t / α^2)) :
    OpBound (bracket ((α:ℂ) • Q) (bracket ((α:ℂ) • Q) A)) (16*t) := by
  have h := comm hq hc zero_le_one (by positivity)
  have he : bracket ((α:ℂ) • Q) (bracket ((α:ℂ) • Q) A) =
      (α:ℂ) • (α:ℂ) • bracket Q (bracket Q A) := by
    simp only [bracket,smul_sub,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul]
  rw [he]
  refine ((h.smul _).smul _).mono ?_
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  exact le_of_eq (by field_simp; ring)

/-- Q is a positive time-smoothed measurement outcome. Its mass is p. The
dimensionless amplification α may be chosen before the volume is specified. -/
theorem smoothed_trial (H Q S : Op G) (x : State G) {α g p ε : ℝ}
    (hε : 0 < ε) (ha : 0 < α) (hg1 : g ≤ 1) (hlarge : 32 ≤ α * g * p)
    (hx : overlap x x = 1) (hg : AtBottom H x)
    (hH : ∀ u v, dotR u (H v) = dotR v (H u))
    (hS : ∀ u v, dotR u (S v) = dotR v (S u)) (hs : OpBound S 1)
    (hQ : 0 ≤ LinearMap.toMatrix' Q) (hq : OpBound Q 1)
    (hp : dotR x (Q x) = p)
    (hE : OpBound (bracket Q H) (8*ε/α^2))
    (hC : OpBound (bracket Q S) (8/α^2))
    (hm : g*p/2 - 1/α ≤ dotR (S x) (Q x)) :
    ∃ z : State G, overlap z z = 1 ∧
      dotR z (H z) - dotR x (H x) ≤ ε ∧ g/4 ≤ dotR z (S z) := by
  refine filtered_trial H ((α:ℂ) • Q) S x hε hx hg hH hS hs ?_
    (scaled_bracket_bound Q H ha hε.le hq hE) ?_ ?_
  · rw [map_smul]
    exact smul_nonneg (Complex.nonneg_iff.mpr ⟨ha.le,rfl⟩) hQ
  · simpa using scaled_bracket_bound Q S ha zero_le_one hq (by simpa using hC)
  · rw [LinearMap.smul_apply,dotR_rmul,dotR_rmul,hp]
    have ht := mul_le_mul_of_nonneg_left hm ha.le
    rw [mul_sub,mul_one_div_cancel ha.ne'] at ht
    linarith only [ht,hlarge,hg1]
#print axioms scaled_bracket_bound
#print axioms smoothed_trial
end Hubbard.GraphPair.Reflect.Extended.Triplet
