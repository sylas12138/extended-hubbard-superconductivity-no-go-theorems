module

public import NoGo.WardDExp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# QBP filter, exact anticommutator and ordered current norms (§3)

The divided difference is defined on the diagonal. No spectral gap or
choice of a nondegenerate eigenbasis enters this module.
-/

noncomputable section
namespace Hubbard.Ward.Spectral
open NormedSpace Matrix
open scoped Matrix.Norms.L2Operator

theorem quotient_symm (x y : ℝ) : quotientExp x y = quotientExp y x := by
  by_cases h : x = y
  · rw [h]
  rw [quotientExp,quotientExp,ite_eq_right h, ite_eq_right (Ne.symm h),
      ← neg_div_neg_eq,neg_sub,neg_sub]

theorem quotient_pos (x y : ℝ) : 0 < quotientExp x y := by
  wlog h : x ≤ y generalizing x y
  · rw [quotient_symm]
    exact this _ _ (le_of_not_ge h)
  rcases h.eq_or_lt with h'|h'
  · simp [quotientExp,h',Real.exp_pos]
  rw [quotientExp,ite_eq_right h'.ne]
  exact div_pos (sub_pos.mpr (Real.exp_strictMono h')) (sub_pos.mpr h')

theorem exp_trapezoid {s : ℝ} (hs : 0 ≤ s) :
    2 * (Real.exp s - 1) ≤ s * (1 + Real.exp s) := by
  let h : ℝ → ℝ := fun t => (t - 2) * Real.exp t + t + 2
  have hd (t : ℝ) : HasDerivAt h (Real.exp t + (t-2)*Real.exp t + 1) t := by
    simpa [h] using! (((((hasDerivAt_id' t).sub_const 2).mul (Real.hasDerivAt_exp t)).add
      (hasDerivAt_id' t)).add_const 2)
  have hm : Monotone h := by
    refine monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) ?_
    intro t
    rw [(hd t).deriv]
    have hx := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hx
    linarith
  have hh := hm hs
  simp only [h,Real.exp_zero] at hh
  linarith

theorem quotient_upper (x y : ℝ) : 2 * quotientExp x y ≤ Real.exp x + Real.exp y := by
  wlog h : x ≤ y generalizing x y
  · rw [quotient_symm, add_comm]
    exact this _ _ (le_of_not_ge h)
  rcases h.eq_or_lt with h'|h'
  · simp [quotientExp,h',two_mul]
  have hp := mul_le_mul_of_nonneg_right
    (exp_trapezoid (sub_nonneg.mpr h)) (Real.exp_pos x).le
  rw [mul_assoc,mul_assoc,sub_mul,add_mul,← Real.exp_add,sub_add_cancel] at hp
  rw [quotientExp,ite_eq_right h'.ne, ← mul_div_assoc]
  apply (div_le_iff₀ (sub_pos.mpr h')).mpr
  linarith

def filter (x y : ℝ) := 2 * quotientExp x y / (Real.exp x + Real.exp y)

theorem filter_pos (x y : ℝ) : 0 < filter x y :=
  div_pos (mul_pos two_pos (quotient_pos x y)) (add_pos (Real.exp_pos _) (Real.exp_pos _))

theorem filter_le (x y : ℝ) : filter x y ≤ 1 :=
  (div_le_one (by positivity : 0 < Real.exp x + Real.exp y)).mpr (quotient_upper x y)

theorem filter_exact (x y : ℝ) :
    filter x y * (Real.exp x + Real.exp y) = 2 * quotientExp x y :=
  div_mul_cancel₀ _ (by positivity)

theorem filter_symm (x y : ℝ) : filter x y = filter y x := by
  rw [filter,filter,quotient_symm,add_comm]

theorem filter_weight (x y : ℝ) : Real.exp x * filter x y ^ 2 ≤ 2 * quotientExp x y := by
  rw [← filter_exact,mul_comm (Real.exp x)]
  exact mul_le_mul
    (by rw [sq]; exact mul_le_of_le_one_right (filter_pos _ _).le (filter_le _ _))
    (le_add_of_nonneg_right (Real.exp_pos _).le)
    (Real.exp_pos _).le (filter_pos _ _).le

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def dress (k : ι → ℝ) (B : Op ι) : Op ι :=
  Matrix.of fun i j => (filter (k i) (k j):ℂ) * B i j

theorem qbp (k : ι → ℝ) (B : Op ι) :
    (2:ℕ) • fderiv ℝ exp (diag k) B = J (dress k B) (exp (diag k)) := by
  rw [two_smul,J,diag_exp]
  ext i j
  rw [Matrix.add_apply,frechet_exp,Matrix.add_apply,diag,
    diagonal_mul,mul_diagonal,dress,Matrix.of_apply]
  have h := congrArg Complex.ofReal (filter_exact (k i) (k j))
  simp only [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_ofNat] at h
  linear_combination - B i j * h

theorem qbp_trace (k : ι → ℝ) (B O : Op ι) :
    2 * trace (O * fderiv ℝ exp (diag k) B) =
      trace (J (dress k B) O * exp (diag k)) := by
  have hh := qbp k B
  rw [two_smul] at hh
  rw [two_mul, ← trace_add, ← Matrix.mul_add, hh, J, J,
    Matrix.mul_add,Matrix.add_mul,trace_add,trace_add,
    ← Matrix.mul_assoc O (exp (diag k)), trace_mul_comm (O * exp (diag k)),
    Matrix.mul_assoc (dress k B), Matrix.mul_assoc O, add_comm]

#print axioms qbp
#print axioms qbp_trace

end Hubbard.Ward.Spectral
