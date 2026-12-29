module
public import NoGo.WeakGeometry
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Linear variations by two global symmetries

For real electron hopping use entrywise conjugation and a global
π rotation about z. For complex spin-symmetric hopping use the x and
z rotations only on quaternionic curves. The latter conclusion does
not require stationarity in the orbital-flux direction iI.
-/

noncomputable section
namespace Hubbard.Ward.Geometry
open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ
abbrev Config (E : Type) := E → M₂

def σx : M₂ := !![0,1;1,0]
def σz : M₂ := !![1,0;0,-1]
def ιy : M₂ := !![0,1;-1,0]
def bar (a : M₂) : M₂ := (star a)ᵀ
def Quaternionic (a : M₂) : Prop := a * ιy = ιy * bar a

variable {E : Type} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
def rot (s : M₂) (u : Config E) : Config E := fun e => s * u e * s
def conjL (u : Config E) : Config E := fun e => bar (u e)
def QuaternionicL (u : Config E) := ∀ e, Quaternionic (u e)

theorem x_sq : σx * σx = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σx,Matrix.mul_apply,Fin.sum_univ_two]

theorem z_sq : σz * σz = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σz,Matrix.mul_apply,Fin.sum_univ_two]

theorem bar_apply (a : M₂) (i j : Fin 2) : bar a i j = star (a i j) := by
  simp only [bar,Matrix.transpose_apply,Matrix.star_apply]

theorem bar_mul (a b : M₂) : bar (a*b) = bar a * bar b := by
  rw [bar,star_mul,Matrix.transpose_mul,bar,bar]

theorem bar_exp (a : M₂) : bar (exp a) = exp (bar a) := by
  rw [bar,star_exp,←Matrix.exp_transpose,bar]

theorem bar_smul (r : ℝ) (a : M₂) : bar (r • a) = r • bar a := by
  ext i j
  simp only [bar_apply,Matrix.smul_apply,star_smul,star_trivial]

theorem bar_add (a b : M₂) : bar (a+b) = bar a + bar b := by
  ext i j
  simp only [bar_apply,Matrix.add_apply,star_add]

theorem bar_sub (a b : M₂) : bar (a-b) = bar a - bar b := by
  ext i j
  simp only [bar_apply,Matrix.sub_apply,star_sub]

theorem bar_one : bar 1 = 1 := by simp [bar]

theorem Quaternionic.mul {a b : M₂} (ha : Quaternionic a) (hb : Quaternionic b) :
    Quaternionic (a*b) := by
  unfold Quaternionic at *
  rw [bar_mul,mul_assoc,hb,← mul_assoc,ha,mul_assoc]

theorem Quaternionic.smul {a : M₂} (ha : Quaternionic a) (t : ℝ) :
    Quaternionic (t • a) := by
  unfold Quaternionic at *
  rw [bar_smul,smul_mul_assoc,mul_smul_comm,ha]

theorem Quaternionic.add {a b : M₂} (ha : Quaternionic a) (hb : Quaternionic b) :
    Quaternionic (a+b) := by
  unfold Quaternionic at *
  rw [bar_add,add_mul,mul_add,ha,hb]

theorem Quaternionic.neg {a : M₂} (ha : Quaternionic a) : Quaternionic (-a) := by
  simpa only [neg_one_smul] using ha.smul (-1)

theorem Quaternionic.exp {a : M₂} (ha : Quaternionic a) : Quaternionic (exp a) := by
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  have hs : SemiconjBy ιy (bar a) a := ha.symm
  rw [Quaternionic,bar_exp]
  exact hs.exp_right.eq.symm

theorem Quaternionic.diag {a : M₂} (ha : Quaternionic a) :
    a 0 0 = star (a 1 1) := by
  have h := congrArg (fun m : M₂ => m 0 1) ha
  simpa [ιy,Matrix.mul_apply,Fin.sum_univ_two,bar_apply] using h

theorem rot_path {s : M₂} (hs : s*s = 1) (v : Config E) (t : ℝ) :
    rot s (1 + t • v) = 1 + t • rot s v := by
  funext e
  simp only [rot,Pi.add_apply,Pi.one_apply,Pi.smul_apply,mul_add,add_mul,
    mul_one,mul_smul_comm,smul_mul_assoc,hs]

theorem conj_path (v : Config E) (t : ℝ) : conjL (1 + t • v) = 1 + t • conjL v := by
  funext e
  simp only [conjL,Pi.add_apply,Pi.one_apply,Pi.smul_apply,bar_add,bar_one,bar_smul]

def skewDiag (u : Config E) := (u-star u) + rot σz (u-star u)

theorem conj_skew (u : Config E) : conjL (skewDiag u) = -(skewDiag u) := by
  funext e
  ext i j
  simp only [conjL,skewDiag,rot,bar_apply,Pi.add_apply,Pi.sub_apply,Pi.star_apply,
    Pi.neg_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.star_apply,
    Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [σz]

theorem rot_skew {u : Config E} (hu : QuaternionicL u) :
    rot σx (skewDiag u) = -(skewDiag u) := by
  funext e
  ext i j
  have hd := (hu e).diag
  simp only [skewDiag,rot,Pi.add_apply,Pi.sub_apply,Pi.star_apply,Pi.neg_apply,
    Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.star_apply,
    Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [σx,σz,hd]

variable [Fintype E]
  {W : Config E → F} {p : FormalMultilinearSeries ℝ (Config E) F}

theorem rot_invariant (h : HasFPowerSeriesAt W p 1)
    {s : M₂} (hs : s*s = 1) (hr : ∀ w, W (rot s w) = W w) (v : Config E) :
    differential p (rot s v) = differential p v := by
  apply differential_invariant h
  intro t
  rw [← rot_path hs,hr]

theorem conj_invariant (h : HasFPowerSeriesAt W p 1)
    (hr : ∀ w, W (conjL w) = W w) (v : Config E) :
    differential p (conjL v) = differential p v := by
  apply differential_invariant h
  intro t
  rw [← conj_path,hr]

theorem zero_of_skew (h : HasFPowerSeriesAt W p 1) (hz : ∀ w, W (rot σz w) = W w)
    (u : Config E) (he : differential p (-skewDiag u) = differential p (skewDiag u)) :
    Stationary p u := by
  rw [map_neg,skewDiag,map_add,rot_invariant h z_sq hz] at he
  unfold Stationary
  have hm := congrArg (fun x : F => (1/4:ℝ) • x)
    (sub_eq_zero.mpr he.symm)
  simpa using (show differential p (u-star u) = (1/4:ℝ) •
      ((differential p (u-star u) + differential p (u-star u)) -
        -(differential p (u-star u) + differential p (u-star u))) by module).trans hm

theorem real_stationary (h : HasFPowerSeriesAt W p 1) (hz : ∀ w, W (rot σz w) = W w)
    (hc : ∀ w, W (conjL w) = W w) (u : Config E) : Stationary p u := by
  apply zero_of_skew h hz
  rw [← conj_skew]
  exact conj_invariant h hc _

theorem spin_stationary (h : HasFPowerSeriesAt W p 1) (hz : ∀ w, W (rot σz w) = W w)
    (hx : ∀ w, W (rot σx w) = W w) {u : Config E} (hu : QuaternionicL u) :
    Stationary p u := by
  apply zero_of_skew h hz
  rw [← rot_skew hu]
  exact rot_invariant h x_sq hx _

theorem ray_quaternionic {x : Config E} (hx : QuaternionicL x) (t : ℝ) :
    QuaternionicL (ray x t) := by
  intro e
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  rw [ray,Pi.coe_exp,Pi.smul_apply]
  exact ((hx e).smul t).exp

theorem loop_quaternionic {x y : Config E} (hx : QuaternionicL x) (hy : QuaternionicL y)
    (t : ℝ) : QuaternionicL (loop x y t) := by
  have h : QuaternionicL (y-x) := fun e => by
    rw [Pi.sub_apply,sub_eq_add_neg]; exact (hy e).add (hx e).neg
  have h' : QuaternionicL (-y) := fun e => (hy e).neg
  exact fun e => ((ray_quaternionic hx t e).mul (ray_quaternionic h t e)).mul
    (ray_quaternionic h' t e)

#print axioms real_stationary
#print axioms spin_stationary
#print axioms loop_quaternionic
end Hubbard.Ward.Geometry
