module
public import NoGo.ThermoHessian
public import NoGo.WardPolar

@[expose] public section
noncomputable section
namespace Hubbard.Ward.Spectral
open NormedSpace Matrix Finset Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {E V : Type} [Fintype E]

/-- The complexification of the real bilinear Duhamel Hessian. -/
def innerD (k : ι → ℝ) (A B : Op ι) : ℂ :=
  ∑ i, ∑ j, ((quotientExp (k i) (k j) / Z k : ℝ):ℂ) * (A i j * B j i)

lemma innerD_symm (k : ι → ℝ) (A B : Op ι) : innerD k A B = innerD k B A := by
  unfold innerD
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [quotient_symm (k j) (k i),mul_comm (A j i)]

lemma innerD_star (k : ι → ℝ) (A : Op ι) : innerD k A Aᴴ = (duhamel k A : ℂ) := by
  simp only [innerD,duhamel,Complex.ofReal_sum,Complex.ofReal_mul,
    Matrix.conjTranspose_apply,sqNormC]

lemma innerD_add (k : ι → ℝ) (A B C : Op ι) :
    innerD k (A+B) C = innerD k A C + innerD k B C := by
  simp only [innerD,Matrix.add_apply,add_mul,mul_add,sum_add_distrib]

lemma innerD_scale (k : ι → ℝ) (A B : Op ι) (a : ℂ) :
    innerD k (a • A) B = a * innerD k A B := by
  simp only [innerD,Matrix.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma add_dir (a b : E → ℂ) (X : E → Op ι) : W (a + b) X = W a X + W b X := by
  simp only [W,Pi.add_apply,add_smul,sum_add_distrib]

lemma smul_dir (a : E → ℂ) (X : E → Op ι) (z : ℂ) : W (z • a) X = z • W a X := by
  simp only [W,Pi.smul_apply,smul_eq_mul,mul_smul,smul_sum]

lemma star_dir (a : E → ℂ) {X : E → Op ι} (hx : ∀ e, (X e).IsHermitian) :
    W (star a) X = (W a X)ᴴ := by
  simp only [W,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,Pi.star_apply]
  exact sum_congr rfl fun e _ => by rw [(hx e).eq]

def evalR (k : ι → ℝ) (X T : E → Op ι) (a b : E → ℂ) : ℂ :=
  -((∑ e, (a e * b e) * ((state k (T e)).re:ℂ)) + innerD k (W a X) (W b X))

lemma evalR_symm (k : ι → ℝ) (X T : E → Op ι) (a b : E → ℂ) :
    evalR k X T a b = evalR k X T b a := by
  rw [evalR,evalR,innerD_symm]
  simp only [mul_comm]

lemma evalR_add (k : ι → ℝ) (X T : E → Op ι) (a b c : E → ℂ) :
    evalR k X T (a+b) c = evalR k X T a c + evalR k X T b c := by
  simp only [evalR,add_dir,innerD_add,Pi.add_apply,add_mul,sum_add_distrib]
  ring

lemma evalR_smul (k : ι → ℝ) (X T : E → Op ι) (a b : E → ℂ) (z : ℂ) :
    evalR k X T (z • a) b = z * evalR k X T a b := by
  simp only [evalR,smul_dir,innerD_scale,Pi.smul_apply,smul_eq_mul,
    mul_assoc,mul_sum,mul_neg,mul_add]

def response (k : ι → ℝ) (X T : E → Op ι) : Form E :=
  LinearMap.mk₂ ℂ (evalR k X T)
    (evalR_add k X T)
    (fun z a b => evalR_smul k X T a b z)
    (fun a b c => by rw [evalR_symm,evalR_add,evalR_symm _ _ _ b,evalR_symm _ _ _ c])
    (fun z a b => by rw [evalR_symm,evalR_smul,evalR_symm];rfl)

def contact (k : ι → ℝ) (T : E → Op ι) (a : E → ℂ) : ℝ :=
  ∑ e, ‖a e‖ ^ 2 * (state k (T e)).re

lemma response_diag (k : ι → ℝ) {X : E → Op ι} (T : E → Op ι)
    (hx : ∀ e, (X e).IsHermitian) (a : E → ℂ) :
    response k X T a (star a) = ((-(contact k T a + duhamel k (W a X)):ℝ):ℂ) := by
  change evalR k X T a (star a) = _
  rw [evalR,star_dir a hx,innerD_star]
  simp only [contact,Pi.star_apply,Complex.ofReal_neg,Complex.ofReal_add,Complex.ofReal_sum,
    Complex.ofReal_mul,sqNormC]


lemma response_symm (k : ι → ℝ) (X T : E → Op ι) (a b : E → ℂ) :
    response k X T a b = response k X T b a := evalR_symm k X T a b

lemma contact_le [Nonempty ι] (k : ι → ℝ) {T : E → Op ι} {C : ℝ}
    (ht : ∀ e, ‖T e‖ ≤ C) (a : E → ℂ) : -contact k T a ≤ C * sqL a := by
  rw [contact,← sum_neg_distrib,sqL,mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [mul_comm C,← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
    ((Thermal.contract _ (state_one k) _).trans (ht e)))

lemma response_upper [Nonempty ι] (k : ι → ℝ) {X T : E → Op ι} {C : ℝ}
    (hx : ∀ e, (X e).IsHermitian) (ht : ∀ e, ‖T e‖ ≤ C) (a : E → ℂ) :
    diagR (response k X T) a ≤ C * sqL a := by
  rw [diagR,response_diag k T hx,Complex.ofReal_re]
  linarith only [duhamel_nonneg k (W a X),contact_le k ht a]

/-- Polarization of exact gauge invariance. Complex fields enter by
linearity only after the real identities have been proved. -/
lemma gauge_forms (G : Links V E) (R : Form E) (hs : ∀ a b, R a b = R b a)
    (hg : ∀ (f : V → ℂ) (a : E → ℂ), RealField f → RealField a →
      R (a + G.d f) (a + G.d f) = R a a) :
    ∀ f a, R (G.d f) a = 0 := by
  have realg (f : V → ℂ) (a : E → ℂ) (hf : RealField f) (ha : RealField a) :
      R (G.d f) a = 0 := by
    have hz := hg f 0 hf (star_zero _)
    simp only [zero_add,map_zero,LinearMap.zero_apply] at hz
    have hh := hg f a hf ha
    simp only [map_add, LinearMap.add_apply,hz,hs a (G.d f)] at hh
    linear_combination hh / 2
  have hga (f : V → ℂ) (hf : RealField f) :
      ∀ a, R (G.d f) a = 0 :=
    extend_real (F:=R (G.d f)) (H:=fun _ => 0)
      (by intro u v z; simp [map_add]) (by intro u v z; simp) (fun a ha => realg f a hf ha)
  have add (f g : V → ℂ) (z : ℂ) : G.d (f + z • g) = G.d f + z • G.d g := by
    funext e
    simp only [Links.d,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  intro f a
  refine extend_real (F:=fun g => R (G.d g) a) (H:=fun _ => 0) ?_
    (by intro u v z; simp) (fun g hg' => hga g hg' a) f
  intro u v z
  simp only [add,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]

end Hubbard.Ward.Spectral
