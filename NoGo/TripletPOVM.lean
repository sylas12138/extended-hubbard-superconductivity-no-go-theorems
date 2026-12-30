module
public import NoGo.TripletPOVMFamily
@[expose] public section
/-! # Joint scores from signed measurements in the commutant -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Matrix Finset SpinBound Measurement
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {Δ : ℕ} {G : Graph Δ} {ι : Type}

variable [DecidableEq ι] [Fintype ι]

def povmProbe (T : ι → Op G) (y : ι → Bool) :=
  (↑((Fintype.card ι : ℝ)⁻¹) : ℂ) • ∑ i, (outcomeSign (y i) : ℂ) • T i

def povmMass (x : State G) (F : (ι → Bool) → Op G) (y : ι → Bool) : ℝ :=
  dotR x (F y x)

def povmVal (x : State G) (T : ι → Op G) (F : (ι → Bool) → Op G)
    (y : ι → Bool) : ℝ := dotR (povmProbe T y x) (F y x)

omit [DecidableEq ι] in
lemma povmVal_eq (x : State G) (T : ι → Op G) (F : (ι → Bool) → Op G)
    (y : ι → Bool) (hf : 0 ≤ LinearMap.toMatrix' (F y)) :
    povmVal x T F y =
      (∑ i, outcomeSign (y i) * dotR x ((F y * T i) x)) / (Fintype.card ι : ℝ) := by
  unfold povmVal povmProbe
  rw [dotR_comm, ← op_dot_move hf, LinearMap.smul_apply, map_smul, dotR_rmul,
      LinearMap.sum_apply, map_sum, dotR_sum, div_eq_mul_inv, mul_comm]
  simp only [LinearMap.smul_apply,map_smul,dotR_rmul,mul_apply_eq_comp]

lemma povm_signed_le (x : State G) (A T : Op G) (a : Bool)
    (hs : ∀ u v, dotR u (T v) = dotR v (T u)) (hb : OpBound T 1)
    (ha : 0 ≤ LinearMap.toMatrix' A) (hc : Commute T A) :
    outcomeSign a * dotR x ((A * T) x) ≤ dotR x (A x) := by
  have hh := op_mul_nonneg ha (signed_shift_nonneg T hs hb (!a))
    ((Commute.one_right A).add_right (hc.symm.smul_right _))
  have h := op_dot_nonneg hh x
  rw [mul_add,mul_one,mul_smul_comm,LinearMap.add_apply,dotR_add,LinearMap.smul_apply,
    dotR_rmul,show outcomeSign (!a) = -outcomeSign a by cases a <;> simp [outcomeSign]] at h
  linarith only [h]

/-- Positive masses, a bounded joint score at every outcome, and the exact
first moment. This formulation also covers an empty family. -/
theorem povm_statistics (x : State G) (H T : ι → Op G) (F : (ι → Bool) → Op G)
    (hx : overlap x x = 1) (hts : ∀ i u v, dotR u (T i v) = dotR v (T i u))
    (htb : ∀ i, OpBound (T i) 1) (htc : ∀ i j, Commute (T i) (H j))
    (hf : ∀ y, 0 ≤ LinearMap.toMatrix' (F y)) (hp : (∑ y, F y) = 1)
    (hm : ∀ i, (∑ y, (outcomeSign (y i) : ℂ) • F y) = H i)
    (hc : ∀ y A, (∀ i, Commute A (H i)) → Commute A (F y)) :
    (∑ y, povmMass x F y) = 1 ∧
    (∀ y, povmVal x T F y ≤ povmMass x F y) ∧
    (∀ y, 0 ≤ povmMass x F y) ∧
    (∑ y, povmVal x T F y) =
      (∑ i, dotR x ((H i * T i) x)) / (Fintype.card ι : ℝ) := by
  refine ⟨?_, ?_, fun y => op_dot_nonneg (hf y) x, ?_⟩
  · unfold povmMass
    rw [← dotR_sum, ← LinearMap.sum_apply, hp, one_apply_eq_self]
    exact congrArg Complex.re hx
  · intro y
    rw [povmVal_eq x T F y (hf y)]
    by_cases hn : Fintype.card ι = 0
    · rw [hn,Nat.cast_zero,div_zero]
      exact op_dot_nonneg (hf y) x
    have hn' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Nat.pos_of_ne_zero hn
    apply (div_le_iff₀ hn').mpr
    rw [mul_comm,povmMass,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ =>
      povm_signed_le x (F y) (T i) (y i) (hts i) (htb i) (hf y) (hc y _ (htc i))
  · simp_rw [fun y => povmVal_eq x T F y (hf y)]
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hm i, Finset.sum_mul, LinearMap.sum_apply, dotR_sum]
    simp only [smul_mul_assoc, LinearMap.smul_apply, dotR_rmul]

#print axioms povm_statistics
end Hubbard.GraphPair.Reflect.Extended.Triplet
