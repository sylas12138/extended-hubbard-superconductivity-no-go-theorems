module
public import NoGo.TripletOutcomes
@[expose] public section
/-! # Order bounds and a flip identity for the joint measurement -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Matrix Finset SpinBound Measurement
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {Δ : ℕ} {G : Graph Δ} {ι : Type}

def outcomeSign (a : Bool) : ℝ := if a then 1 else -1

lemma outcomeSign_norm (a : Bool) : ‖(outcomeSign a : ℂ)‖ = 1 := by
  cases a <;> simp [outcomeSign]

lemma symm_sign (T : Op G) (hs : ∀ x y, dotR x (T y) = dotR y (T x))
    (a : Bool) : ∀ x y, dotR x (((outcomeSign a : ℂ) • T) y) =
                          dotR y (((outcomeSign a : ℂ) • T) x) := by
  intro x y
  rw [LinearMap.smul_apply,LinearMap.smul_apply,dotR_rmul,dotR_rmul,hs x y]

lemma contract_of_op1 {A : Op G} (h : OpBound A 1) : Contract A := by
  intro x
  rw [← length_sq,← length_sq,sq_le_sq₀ (length_nonneg _) (length_nonneg _)]
  simpa using h x

lemma signed_shift_nonneg (T : Op G) (hs : ∀ x y, dotR x (T y) = dotR y (T x))
    (hb : OpBound T 1) (a : Bool) :
    0 ≤ LinearMap.toMatrix' (1 + (outcomeSign a : ℂ) • T) := by
  rw [map_add,LinearMap.toMatrix'_one]
  apply root_shift _ (symm_sign T hs a)
  apply contract_of_op1
  simpa only [outcomeSign_norm,one_mul] using hb.smul (outcomeSign a : ℂ)

lemma op_mul_nonneg {A B : Op G} (ha : 0 ≤ LinearMap.toMatrix' A)
    (hb : 0 ≤ LinearMap.toMatrix' B) (hc : Commute A B) :
    0 ≤ LinearMap.toMatrix' (A * B) := by
  rw [LinearMap.toMatrix'_mul]
  apply Commute.mul_nonneg ha hb
  show _ * _ = _ * _
  rw [← LinearMap.toMatrix'_mul, ← LinearMap.toMatrix'_mul, hc.eq]

lemma op_dot_nonneg {A : Op G} (ha : 0 ≤ LinearMap.toMatrix' A) (x : State G) :
    0 ≤ dotR x (A x) := by
  have hx := (Matrix.nonneg_iff_posSemidef.mp ha).dotProduct_mulVec_nonneg x
  rw [LinearMap.toMatrix'_mulVec] at hx
  exact (Complex.nonneg_iff.mp hx).1

lemma op_dot_move {A : Op G} (ha : 0 ≤ LinearMap.toMatrix' A) (x y : State G) :
    dotR x (A y) = dotR (A x) y := by
  have hs := (Matrix.nonneg_iff_posSemidef.mp ha).isHermitian
  change (star x ⬝ᵥ A y : ℂ).re = (star (A x) ⬝ᵥ y : ℂ).re
  rw [← LinearMap.toMatrix'_mulVec, ← LinearMap.toMatrix'_mulVec A x,
     Matrix.dotProduct_mulVec, Matrix.star_mulVec, hs.eq]

lemma effect_opbound {A : Op G} (ha : 0 ≤ LinearMap.toMatrix' A)
    (hb : LinearMap.toMatrix' A ≤ 1) : OpBound A 1 := by
  have hp : 0 ≤ LinearMap.toMatrix' (1 - A) := by
    rw [map_sub,LinearMap.toMatrix'_one]
    exact sub_nonneg.mpr hb
  have hq := op_mul_nonneg ha hp ((Commute.one_right A).sub_right (Commute.refl A))
  apply SpinBound.unit
  intro x
  have h1 := op_dot_nonneg hp x
  have h2 := op_dot_nonneg hq x
  rw [LinearMap.sub_apply,one_apply_eq_self,dr_sub] at h1
  rw [mul_apply_eq_comp, op_dot_move ha, LinearMap.sub_apply, one_apply_eq_self,dr_sub,
    dotR_comm (A x) x] at h2
  linarith only [h1,h2]


variable [DecidableEq ι]

def flipSign (i : ι) (y : ι → Bool) : ι → Bool :=
  fun j => if j = i then !(y j) else y j

lemma flipSign_invol (i : ι) : Function.Involutive (flipSign i) := by
  intro y
  funext j
  by_cases h : j = i <;> simp [flipSign,h]

lemma flipSign_neg (i : ι) (y : ι → Bool) :
    (outcomeSign (flipSign i y i) : ℂ) = -(outcomeSign (y i) : ℂ) := by
  simp only [flipSign,ite_true]
  cases y i <;> simp [outcomeSign]

variable [Fintype ι]

lemma flipSign_sum (i : ι) (A : (ι → Bool) → Op G)
    (ha : ∀ y, A (flipSign i y) = A y) :
    (∑ y, (outcomeSign (y i) : ℂ) • A y) = 0 := by
  let T := ∑ y, (outcomeSign (y i) : ℂ) • A y
  have h : -T = T := by
    unfold T
    rw [← Finset.sum_neg_distrib]
    apply Fintype.sum_bijective (flipSign i) (flipSign_invol i).bijective
    intro y
    rw [flipSign_neg,ha]
    exact (_root_.neg_smul (outcomeSign (y i) : ℂ) (A y)).symm
  change T = 0
  apply LinearMap.ext
  intro x
  funext j
  have := congrArg (fun Q : Op G => Q x j) h
  exact neg_eq_self.mp this

end Hubbard.GraphPair.Reflect.Extended.Triplet
