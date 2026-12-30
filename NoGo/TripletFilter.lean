/-
The positive_root construction adapts measure_root in NoGo/Original/Window.lean,
adapted from Benedikt Fauseweh, FullDensity.lean (CC BY 4.0).
https://doi.org/10.5281/zenodo.25394137
https://creativecommons.org/licenses/by/4.0/
Change here: positive inputs may have arbitrary size. The shift is retained.
-/
module
public import NoGo.TripletDirected
@[expose] public section
/-! # Amplified positive effects give normalized low-energy trial vectors.
The norm of X need not be bounded by one. The released root commutator estimate
only needs the lower bound on K and the identity 4 K² = 2 I + X. -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Matrix Finset SpinBound Measurement
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {Δ R : ℕ} {G : Graph Δ} {l u b w : ℝ}

lemma positive_root (X : Op G) (h : 0 ≤ LinearMap.toMatrix' X) :
    ∃ K : Op G, (∀ x y, dotR x (K y) = dotR y (K x)) ∧
      (∀ x, dotR x x / 2 ≤ dotR x (K x)) ∧
      ∀ x, K (K x) = (2:ℂ)⁻¹ • x + (4:ℂ)⁻¹ • X x := by
  let A := 1 + (1 + LinearMap.toMatrix' X)
  have ha : 1 ≤ A := le_add_of_nonneg_right (add_nonneg zero_le_one h)
  let D := CFC.sqrt A
  have hr : 1 ≤ D := by
    simpa only [CFC.sqrt_one] using CFC.sqrt_le_sqrt 1 A ha
  have hh : D.IsHermitian := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have hs : D * D = A := CFC.sqrt_mul_sqrt_self A (zero_le_one.trans ha)
  have h2 : (2:ℂ)⁻¹ = ((2:ℝ)⁻¹ : ℝ) := by norm_num
  refine ⟨(2:ℂ)⁻¹ • D.mulVecLin, ?_, ?_, ?_⟩
  · intro x y
    have he := hh.star_dotProduct_mulVec_comm x y
    change star (overlap x (D *ᵥ y)) = overlap y (D *ᵥ x) at he
    simp only [LinearMap.smul_apply, mulVecLin_apply, h2, dotR_rmul]
    rw [dotR, dotR, ← he, Complex.star_def, Complex.conj_re]
  · intro x
    have hb := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp hr).dotProduct_mulVec_nonneg x)).1
    rw [sub_mulVec, one_mulVec] at hb
    change 0 ≤ dotR x (D *ᵥ x - x) at hb
    rw [dr_sub] at hb
    rw [LinearMap.smul_apply, mulVecLin_apply, h2, dotR_rmul]
    linarith only [hb]
  · intro x
    simp only [LinearMap.smul_apply, mulVecLin_apply, mulVec_smul, mulVec_mulVec, hs,
      A, add_mulVec, one_mulVec, LinearMap.toMatrix'_mulVec, smul_add, smul_smul]
    rw [← add_assoc, ← add_smul]
    norm_num

/-- Amplify a filtered outcome until its mean signal dominates a fixed additive
error. This is independent of the total Fock dimension and the support of X. -/
theorem filtered_trial (H X S : Op G) (x : State G) {σ ε : ℝ} (hε : 0 < ε)
    (hx : overlap x x = 1) (hg : AtBottom H x)
    (hH : ∀ u v, dotR u (H v) = dotR v (H u))
    (hS : ∀ u v, dotR u (S v) = dotR v (S u)) (hs : OpBound S 1)
    (hX : 0 ≤ LinearMap.toMatrix' X)
    (hE : OpBound (bracket X (bracket X H)) (16*ε))
    (hC : OpBound (bracket X (bracket X S)) 16)
    (hm : 4 + σ * (2 + dotR x (X x)) ≤ dotR (S x) (X x)) :
    ∃ z : State G, overlap z z = 1 ∧
      dotR z (H z) - dotR x (H x) ≤ ε ∧ σ ≤ dotR z (S z) := by
  obtain ⟨K,hk,hpos,hsq⟩ := positive_root X hX
  have h0 : 0 ≤ dotR x (X x) := by
    have ht := (Complex.nonneg_iff.mp (hX.posSemidef.dotProduct_mulVec_nonneg x)).1
    rw [LinearMap.toMatrix'_mulVec] at ht
    exact ht
  have hnorm := root_identity hx hk hsq
  have hmass : (1:ℝ)/2 ≤ dotR (K x) (K x) := by linarith only [hnorm,h0]
  have hp : 0 < dotR (K x) (K x) := by linarith only [hmass]
  refine ⟨unitState (K x),unit_overlap hp,?_,?_⟩
  · have he := (abs_le.mp (mean_of_opBound
      (root_bound (by positivity) hk hpos hsq hH hE) x hx)).1
    rw [root_trial hk hsq hH hp] at he
    have heig : dotR (H x) (X x) = dotR x (H x) * dotR x (X x) := by
      calc
        _ = dotR ((dotR x (H x) : ℂ) • x) (X x) := by rw [← hg.equation hH hx]
        _ = _ := dr_left _ _ _
    rw [heig] at he
    apply le_of_mul_le_mul_left _ hp
    linarith only [he,congrArg (fun a => a * dotR x (H x)) hnorm,
      mul_le_mul_of_nonneg_right hmass hε.le]
  · have he := (abs_le.mp (mean_of_opBound
      (root_bound (by norm_num) hk hpos hsq hS hC) x hx)).2
    rw [root_trial hk hsq hS hp] at he
    have ht := (abs_le.mp (mean_of_opBound hs x hx)).1
    apply le_of_mul_le_mul_left _ hp
    linarith only [he,hm,ht,congrArg (fun a => a*σ) hnorm]

#print axioms positive_root
#print axioms filtered_trial
end Hubbard.GraphPair.Reflect.Extended.Triplet
