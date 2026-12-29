module

public import NoGo.WardFilter
public import NoGo.WardContact
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

/-!
# Finite-dimensional Gibbs state and the two gradient-current estimates
-/

noncomputable section
namespace Hubbard.Ward.Spectral
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Z (k : ι → ℝ) := ∑ i, Real.exp (k i)
def prob (k : ι → ℝ) (i : ι) := Real.exp (k i) / Z k

omit [DecidableEq ι] in
theorem Z_nonneg (k : ι → ℝ) : 0 ≤ Z k := sum_nonneg fun _ _ => (Real.exp_pos _).le

omit [DecidableEq ι] in
theorem Z_pos [Nonempty ι] (k : ι → ℝ) : 0 < Z k :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

omit [DecidableEq ι] in
theorem prob_nonneg (k : ι → ℝ) (i : ι) : 0 ≤ prob k i :=
  div_nonneg (Real.exp_pos _).le (Z_nonneg k)

def expectation (k : ι → ℝ) : Op ι →ₗ[ℂ] ℂ where
  toFun := fun X => ∑ i, (prob k i:ℂ) * X i i
  map_add' := by simp [mul_add,sum_add_distrib]
  map_smul' := by
    intro a X
    simp only [RingHom.id_apply,smul_eq_mul,Matrix.smul_apply, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

def state (k : ι → ℝ) : Op ι →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ (expectation k) (by
    intro X hX
    apply sum_nonneg
    intro i _
    exact mul_nonneg (Complex.nonneg_iff.mpr ⟨prob_nonneg k i, rfl⟩) hX.posSemidef.diag_nonneg)

omit [DecidableEq ι] in
theorem state_apply (k : ι → ℝ) (X : Op ι) :
    state k X = ∑ i, (prob k i:ℂ) * X i i := rfl

theorem state_one [Nonempty ι] (k : ι → ℝ) : state k 1 = 1 := by
  rw [state_apply]
  simp only [Matrix.one_apply_eq, mul_one,prob,← Complex.ofReal_sum,
    div_eq_mul_inv,← sum_mul]
  change ((Z k * (Z k)⁻¹:ℝ):ℂ) = 1
  rw [mul_inv_cancel₀ (Z_pos _).ne',Complex.ofReal_one]

def duhamel (k : ι → ℝ) (B : Op ι) : ℝ :=
  ∑ i, ∑ j, quotientExp (k i) (k j) / Z k * ‖B i j‖^2

omit [DecidableEq ι] in
theorem duhamel_nonneg (k : ι → ℝ) (B : Op ι) : 0 ≤ duhamel k B :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (div_nonneg (quotient_pos _ _).le (Z_nonneg _)) (sq_nonneg _)

omit [DecidableEq ι] in
theorem left_sq (k : ι → ℝ) (X : Op ι) :
    ‖state k (X * star X)‖ = ∑ i, ∑ j, prob k i * ‖X i j‖^2 := by
  have h : state k (X * star X) = ((∑ i, ∑ j, prob k i * ‖X i j‖^2:ℝ):ℂ) := by
    rw [state_apply]
    simp only [Matrix.mul_apply, Matrix.star_apply,
      Complex.ofReal_sum,Complex.ofReal_mul, sqNormC,Finset.mul_sum]
  rw [h,Complex.norm_real,Real.norm_of_nonneg]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (prob_nonneg _ _) (sq_nonneg _)

omit [DecidableEq ι] in
theorem right_sq (k : ι → ℝ) (X : Op ι) :
    ‖state k (star X * X)‖ = ∑ i, ∑ j, prob k j * ‖X i j‖^2 := by
  have h := left_sq k (star X)
  rw [sum_comm] at h
  simpa only [star_star, Matrix.star_apply,norm_star] using h

omit [DecidableEq ι] in
theorem left_bound (k : ι → ℝ) (B : Op ι) :
    ‖state k (dress k B * star (dress k B))‖ ≤ 2 * duhamel k B := by
  rw [left_sq,duhamel]
  simp only [Finset.mul_sum,dress,Matrix.of_apply,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [prob,← mul_assoc,← mul_assoc, div_mul_eq_mul_div,← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (filter_weight _ _) (Z_nonneg _)) (sq_nonneg _)

omit [DecidableEq ι] in
theorem right_bound (k : ι → ℝ) (B : Op ι) :
    ‖state k (star (dress k B) * dress k B)‖ ≤ 2 * duhamel k B := by
  rw [right_sq,duhamel]
  simp only [Finset.mul_sum,dress,Matrix.of_apply,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [prob,← mul_assoc,← mul_assoc, div_mul_eq_mul_div,← mul_div_assoc,
    filter_symm, quotient_symm]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (filter_weight _ _) (Z_nonneg _)) (sq_nonneg _)

variable {V E : Type} [Fintype E]

theorem dress_sum (k : ι → ℝ) (X : E → Op ι) (a : E → ℂ) :
    W a (fun e => dress k (X e)) = dress k (W a X) := by
  ext i j
  simp only [W, dress, Matrix.sum_apply,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- The zero second variation constrains the current in thermal norm for
a gradient. The estimate is directional, not an operator-norm bound. -/
theorem current_of_second (k : ι → ℝ) (D : Fields V E) (X : E → Op ι)
    (contact : (V → ℂ) → ℝ) (C : ℝ)
    (zero : ∀ f, contact f + duhamel k (W (D.d f) X) = 0)
    (bound : ∀ f, -contact f ≤ C * sqL (D.d f)) :
    Current D (state k) (Real.sqrt (2*C)) (fun e => dress k (X e)) := by
  intro f
  rw [dress_sum]
  have h : 2 * duhamel k (W (D.d f) X) ≤ 2 * C * sqL (D.d f) :=
    by linarith only [zero f,bound f]
  have hl : 0 ≤ sqL (D.d f) := sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.sqrt_mul' _ hl]
  exact ⟨Real.sqrt_le_sqrt ((left_bound _ _).trans h),
    Real.sqrt_le_sqrt ((right_bound _ _).trans h)⟩

#print axioms state_one
#print axioms current_of_second

end Hubbard.Ward.Spectral
