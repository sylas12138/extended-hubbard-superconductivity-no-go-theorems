module
public import NoGo.TripletTransfer
@[expose] public section
/-! # Completing the remote partners even when the rectangle has deficient rank -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Matrix Finset SpinBound Measurement
open scoped ComplexOrder
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma col_dot (A : Matrix κ ι ℂ) (i : ι) :
    ((Aᴴ * A) i i).re = ∑ j, ‖A j i‖ ^ 2 := by
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.re_sum, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

omit [DecidableEq κ] in
lemma trace_iso {α : Type} [Fintype α] (A B : Matrix α ι ℂ) (P : Matrix κ ι ℂ) (hP : Pᴴ * P = 1) :
    ((A * Pᴴ)ᴴ * (B * Pᴴ)).trace = (Aᴴ * B).trace := by
  rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,trace_mul_cycle,
      ← Matrix.mul_assoc,hP,Matrix.one_mul]

lemma polar_square (A : Matrix ι ι ℂ)
    (hA : ∀ z : ι → ℂ, ∑ j, ‖(A *ᵥ z) j‖^2 ≤ ∑ j, ‖z j‖^2) :
    ∃ Q : Matrix ι ι ℂ, Qᴴ * Q = 1 ∧ (Aᴴ * A).trace.re ≤ (Qᴴ * A).trace.re := by
  obtain ⟨U,V,s,hU,hV,hs,h⟩ := matrix_svd A
  let D := diagonal (fun i => (s i : ℂ))
  have hc : A * V = U * D := by
    rw [h, Matrix.mul_assoc, hV, Matrix.mul_one]
  have hcol (i : ι) : ∑ j, ‖(U * D) j i‖ ^ 2 ≤ 1 := by
    have hh := hA (fun j => V j i)
    change ∑ j, ‖(A * V) j i‖ ^ 2 ≤ ∑ j, ‖V j i‖ ^ 2 at hh
    simpa only [hc, ← col_dot V i, hV, one_apply_eq, Complex.one_re] using hh
  have hsq (i : ι) : (((U * D)ᴴ * (U * D)) i i).re = (s i)^2 := by
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Dᴴ, hU, Matrix.mul_one,
      mul_diagonal, conjTranspose_apply]
    simp [D,pow_two]
  have h1 (i : ι) : (s i)^2 ≤ s i := by
    have hh := hcol i
    rw [← col_dot,hsq] at hh
    nlinarith [hs i]
  refine ⟨U * Vᴴ,?_,?_⟩
  · rw [conjTranspose_mul,conjTranspose_conjTranspose, ← Matrix.mul_assoc,Matrix.mul_assoc V,
      hU, Matrix.mul_one,mul_eq_one_comm.mpr hV]
  change A = U * D * Vᴴ at h
  rw [h,trace_iso _ _ _ hV,trace_iso _ _ _ hV,← Matrix.mul_assoc Uᴴ,hU,Matrix.one_mul,
      Matrix.trace_diagonal,Matrix.trace,Complex.re_sum,Complex.re_sum]
  exact sum_le_sum fun i _ => by rw [diag_apply,hsq,Complex.ofReal_re]; exact h1 i

/-- The real part of the pairing with an orthonormal family controls the
Hilbert–Schmidt mass. There is no hypothesis about a lower singular value. -/
theorem polar_rect (A : Matrix κ ι ℂ) (hcard : Fintype.card ι ≤ Fintype.card κ)
    (hA : ∀ z : ι → ℂ, ∑ j, ‖(A *ᵥ z) j‖^2 ≤ ∑ j, ‖z j‖^2) :
    ∃ Q : Matrix κ ι ℂ, Qᴴ * Q = 1 ∧
      (∑ i, ∑ j, ‖A j i‖^2) ≤ (∑ i, ∑ j, star (Q j i) * A j i).re := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let P : Matrix κ ι ℂ := Matrix.of (fun j i => if e i = j then 1 else 0)
  have hP : Pᴴ * P = 1 := by
    ext i j
    simp [P, Matrix.mul_apply,Matrix.one_apply,eq_comm]
  have hB (z : κ → ℂ) :
      ∑ j, ‖((A * Pᴴ) *ᵥ z) j‖ ^ 2 ≤ ∑ j, ‖z j‖ ^ 2 := by
    rw [← mulVec_mulVec]
    apply (hA _).trans
    have hproj (i : ι) : (Pᴴ *ᵥ z) i = z (e i) := by
      simp [P, mulVec,dotProduct]
    simp only [hproj]
    rw [← sum_image (f := fun j => ‖z j‖^2) e.injective.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
  obtain ⟨W,hW,h⟩ := polar_square _ hB
  refine ⟨W*P,?_,?_⟩
  · rw [conjTranspose_mul, ← Matrix.mul_assoc,Matrix.mul_assoc Pᴴ,hW,Matrix.mul_one,hP]
  rw [trace_iso _ _ _ hP,← Matrix.mul_assoc,trace_mul_cycle,← conjTranspose_mul] at h
  simp only [← col_dot]
  simpa only [Matrix.trace, diag_apply, Complex.re_sum, Matrix.mul_apply,
    conjTranspose_apply] using h
#print axioms polar_square
#print axioms polar_rect
end Hubbard.GraphPair.Reflect.Extended.Triplet
