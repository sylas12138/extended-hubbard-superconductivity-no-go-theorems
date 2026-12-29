module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Analytic.Basic
public import NoGo.WardAlgebra

@[expose] public section

/-!
# Differentiating a matrix exponential without a noncommutative series

Every direction decomposes into a part commuting with the base point
and a tangent to the similarity orbit. The two derivative rules below
therefore give all matrix entries including degeneracies.
-/

noncomputable section
namespace Hubbard.Ward.Spectral
open NormedSpace

section General
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem along (x : A) :
    HasDerivAt (fun t : ℝ => exp (t • x)) x 0 := by
  simpa using hasDerivAt_exp_smul_const x (0:ℝ)

theorem exp_differentiable (x : A) :
    HasFDerivAt exp (fderiv ℝ exp x) x :=
  (exp_analytic (𝕂:=ℝ) x).differentiableAt.hasFDerivAt

theorem along_commute (x y : A) (h : Commute x y) :
    fderiv ℝ exp x y = exp x * y := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have hd : HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const y).const_add x
  have h' : HasDerivAt (fun t : ℝ => exp (x + t • y)) (fderiv ℝ exp x y) 0 := by
    simpa [Function.comp_def] using (exp_differentiable (x + (0:ℝ) • y)).comp_hasDerivAt 0 hd
  have hh : (fun t : ℝ => exp (x + t • y)) = (fun t : ℝ => exp x * exp (t • y)) :=
    funext fun t => exp_add_of_commute (h.smul_right t)
  rw [hh] at h'
  exact h'.unique ((along y).const_mul _)

def rotate (x b : A) (t : ℝ) := exp (t • b) * x * exp (-(t • b))

theorem rotate_deriv (x b : A) :
    HasDerivAt (rotate x b) (b*x - x*b) 0 := by
  have h : HasDerivAt (fun t : ℝ => exp (-(t • b))) (-b) 0 := by
    simpa only [smul_neg] using along (-b)
  simpa [rotate, sub_eq_add_neg] using! (((along b).mul_const x).mul h)

theorem exp_rotate (x b : A) (t : ℝ) :
    exp (rotate x b t) = rotate (exp x) b t := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  let u := exp (t • b)
  let v := exp (-(t • b))
  have h : v * u = 1 := by
    unfold u v
    rw [← exp_add_of_commute (Commute.refl _).neg_left,
      neg_add_cancel,exp_zero]
  have hh : u * v = 1 := by
    unfold u v
    rw [← exp_add_of_commute (Commute.refl _).neg_right,add_neg_cancel,exp_zero]
  have hs : SemiconjBy u x (u*x*v) := by
    change u*x = u*x*v*u
    rw [mul_assoc, h,mul_one]
  have ha := congrArg (fun a => a*v) hs.exp_right.eq
  simp only [mul_assoc _ u v,hh,mul_one] at ha
  exact ha.symm

theorem along_orbit (x b : A) :
    fderiv ℝ exp x (b*x - x*b) = b*exp x - exp x*b := by
  have hh := (exp_differentiable (rotate x b 0)).comp_hasDerivAt 0 (rotate_deriv x b)
  have h0 : rotate x b 0 = x := by simp [rotate]
  rw [h0] at hh
  have he : exp ∘ rotate x b = rotate (exp x) b := funext (exp_rotate x b)
  rw [he] at hh
  exact hh.unique (rotate_deriv (exp x) b)
end General

section Diagonal
open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Op (ι : Type) := Matrix ι ι ℂ

def diag (k : ι → ℝ) : Op ι := diagonal (fun i => (k i:ℂ))
def resonant (k : ι → ℝ) (B : Op ι) : Op ι :=
  Matrix.of fun i j => if k i = k j then B i j else 0
def generator (k : ι → ℝ) (B : Op ι) : Op ι :=
  Matrix.of fun i j => B i j / ((k j:ℂ) - (k i:ℂ))

def quotientExp (x y : ℝ) :=
  if x = y then Real.exp x else (Real.exp y - Real.exp x) / (y - x)

theorem diag_exp (k : ι → ℝ) :
    exp (diag k) = diag (fun i => Real.exp (k i)) := by
  rw [diag,Matrix.exp_diagonal,Pi.exp_def,diag]
  simp only [← Complex.exp_eq_exp_ℂ,Complex.ofReal_exp]

theorem decompose (k : ι → ℝ) (B : Op ι) :
    B = resonant k B + (generator k B * diag k - diag k * generator k B) := by
  ext i j
  simp only [diag,generator,resonant,Matrix.add_apply,Matrix.sub_apply,diagonal_mul,
    mul_diagonal,Matrix.of_apply]
  by_cases h : k i = k j
  · simp [h]
  · rw [ite_eq_right h]
    have hn : (k j : ℂ) - (k i:ℂ) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)
    field_simp
    ring

theorem resonance_commute (k : ι → ℝ) (B : Op ι) :
    Commute (diag k) (resonant k B) := by
  change diag k * resonant k B = resonant k B * diag k
  ext i j
  by_cases h : k i = k j <;>
    simp [diag,resonant,diagonal_mul,mul_diagonal,h,mul_comm]

theorem frechet_exp (k : ι → ℝ) (B : Op ι) (i j : ι) :
    fderiv ℝ exp (diag k) B i j = (quotientExp (k i) (k j):ℂ) * B i j := by
  conv_lhs => rw [decompose k B]
  rw [map_add, along_commute _ _ (resonance_commute _ _), along_orbit,diag_exp]
  simp only [diag,generator,resonant,Matrix.add_apply,Matrix.sub_apply,diagonal_mul,
    mul_diagonal,Matrix.of_apply,quotientExp]
  by_cases h : k i = k j
  · simp [h]
  · rw [ite_eq_right h,ite_eq_right h,Complex.ofReal_div,
      Complex.ofReal_sub,Complex.ofReal_sub]
    have hn : (k j : ℂ) - (k i:ℂ) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)
    field_simp
    ring
end Diagonal

#print axioms frechet_exp

end Hubbard.Ward.Spectral
