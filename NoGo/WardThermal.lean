module

public import NoGo.WardSchur
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal

@[expose] public section

/-!
# Quantum current endpoint estimates

A normalized positive functional on a unital C⋆ algebra suffices for
these thermal estimates. No operator norm estimate of a summed current
is used at an endpoint. The commutator is the required correction.
-/

noncomputable section
namespace Hubbard.Ward
open scoped ComplexOrder

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

namespace Thermal

variable (τ : A →ₚ[ℂ] ℂ)

def rnorm (x : A) := Real.sqrt ‖τ (star x * x)‖
def lnorm (x : A) := Real.sqrt ‖τ (x * star x)‖

omit [StarOrderedRing A] in
theorem rn0 (x : A) : 0 ≤ rnorm τ x := Real.sqrt_nonneg _
omit [StarOrderedRing A] in
theorem ln0 (x : A) : 0 ≤ lnorm τ x := Real.sqrt_nonneg _

theorem CS (x y : A) : ‖τ (x * y)‖ ≤ lnorm τ x * rnorm τ y := by
  simpa only [star_star,lnorm,rnorm] using PositiveLinearMap.norm_map_star_mul_le τ (star x) y

theorem rn_mul (x y : A) : rnorm τ (x * y) ≤ ‖x‖ * rnorm τ y := by
  have h : star (x*y) * (x*y) ≤ (‖x‖ ^ 2 : ℝ) • (star y * y) := by
    rw [star_mul, ← mul_assoc, mul_assoc _ (star x), sq, ← CStarRing.norm_star_mul_self (x:=x)]
    exact CStarAlgebra.star_left_conjugate_le_norm_smul ..
  have h' := CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (OrderHomClass.mono τ h) (τ.map_nonneg (star_mul_self_nonneg (x*y)))
  rw [← Complex.coe_smul, map_smul, norm_smul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at h'
  unfold rnorm
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (norm_nonneg _),Real.sq_sqrt (norm_nonneg _)]
  exact h'

theorem rn_bound (ht : τ 1 = 1) (x : A) : rnorm τ x ≤ ‖x‖ := by
  simpa [rnorm,ht] using rn_mul τ x 1

theorem ln_bound (ht : τ 1 = 1) (x : A) : lnorm τ x ≤ ‖x‖ := by
  simpa [lnorm,rnorm] using rn_bound τ ht (star x)

theorem contract (ht : τ 1 = 1) (x : A) : ‖τ x‖ ≤ ‖x‖ := by
  apply le_trans _ (rn_bound τ ht x)
  simpa [lnorm,ht] using CS τ 1 x

theorem middle (x O y : A) :
    ‖τ (x * O * y)‖ ≤ lnorm τ x * (‖O‖ * rnorm τ y) := by
  rw [mul_assoc]
  exact (CS τ _ _).trans (mul_le_mul_of_nonneg_left (rn_mul τ O y) (ln0 τ _))

omit [PartialOrder A] [StarOrderedRing A] in
/-- Move each endpoint contact next to the inner current. Only one
of the two current-contact commutators is needed for this orientation. -/
theorem nested_identity (x O y : A) :
    J y (J O x) = (y*O*x + y*O*x) + (x*O*y + x*O*y) +
      (Cmt O x*y - y*Cmt O x) := by
  unfold J Cmt
  noncomm_ring

theorem nested_norm (ht : τ 1 = 1) (x O y : A) :
    ‖τ (J y (J O x))‖ ≤
      (lnorm τ y * (‖O‖ * rnorm τ x) + lnorm τ y * (‖O‖ * rnorm τ x)) +
      (lnorm τ x * (‖O‖ * rnorm τ y) + lnorm τ x * (‖O‖ * rnorm τ y)) +
      (‖Cmt O x‖ * rnorm τ y + lnorm τ y * ‖Cmt O x‖) := by
  rw [nested_identity]
  simp only [map_add,map_sub]
  have h₁ := middle τ y O x
  have h₂ := middle τ x O y
  have h₃ := (CS τ (Cmt O x) y).trans
    (mul_le_mul_of_nonneg_right (ln_bound τ ht _) (rn0 τ _))
  have h₄ := (CS τ y (Cmt O x)).trans
    (mul_le_mul_of_nonneg_left (rn_bound τ ht _) (ln0 τ _))
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add h₁ h₁))
      ((norm_add_le _ _).trans (add_le_add h₂ h₂))))
    ((norm_sub_le _ _).trans (add_le_add h₃ h₄)))

structure Controlled (x : A) (a : ℝ) : Prop where
  left : lnorm τ x ≤ a
  right : rnorm τ x ≤ a

theorem jordan_norm (ht : τ 1 = 1) {x O : A} {a w : ℝ}
    (hx : Controlled τ x a) (ho : ‖O‖ ≤ w) : ‖τ (J O x)‖ ≤ 2 * w * a := by
  have ha := (rn0 τ x).trans hx.right
  have hw := (norm_nonneg O).trans ho
  have h₁ := (CS τ O x).trans
    (mul_le_mul ((ln_bound τ ht O).trans ho) hx.right (rn0 τ x) hw)
  have h₂ := (CS τ x O).trans
    (mul_le_mul hx.left ((rn_bound τ ht O).trans ho) (rn0 τ O) ha)
  rw [J,map_add]
  exact (norm_add_le _ _).trans (by linarith only [h₁,h₂])

theorem nested (ht : τ 1 = 1) {x O y : A} {a b w d : ℝ}
    (hx : Controlled τ x a) (hy : Controlled τ y b)
    (ho : ‖O‖ ≤ w) (hox : ‖Cmt O x‖ ≤ d) :
    ‖τ (J y (J O x))‖ ≤ (4*w*a + 2*d) * b := by
  have ha := (rn0 τ x).trans hx.right
  have hb := (rn0 τ y).trans hy.right
  have hw := (norm_nonneg O).trans ho
  have hd := (norm_nonneg _).trans hox
  have h₁ := mul_le_mul hy.left (mul_le_mul ho hx.right (rn0 τ x) hw)
    (mul_nonneg (norm_nonneg _) (rn0 τ x)) hb
  have h₂ := mul_le_mul hx.left (mul_le_mul ho hy.right (rn0 τ y) hw)
    (mul_nonneg (norm_nonneg _) (rn0 τ y)) ha
  have h₃ := mul_le_mul hox hy.right (rn0 τ y) hd
  have h₄ := mul_le_mul hy.left hox (norm_nonneg _) hb
  exact (nested_norm τ ht x O y).trans (by linarith only [h₁,h₂,h₃,h₄])

#print axioms nested
end Thermal
end Hubbard.Ward
