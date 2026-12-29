module

public import NoGo.Partition

@[expose] public section
noncomputable section

namespace Hubbard.GraphPair.Reflect
open Matrix SpinBasis Finset
open scoped MatrixOrder ComplexOrder

variable {Δ : ℕ} {L : Graph Δ}

open Filter
open scoped Topology

lemma fock_exp_symm {A : State L →L[ℂ] State L}
    (hs : ∀ x y, dotR x (A y) = dotR y (A x)) (x y : State L) :
    dotR x (NormedSpace.exp A y) = dotR y (NormedSpace.exp A x) := by
  let F (n : ℕ) := (1 : State L →L[ℂ] State L) + (n:ℝ)⁻¹ • A
  have h1 (n : ℕ) (u v : State L) : dotR u (F n v) = dotR (F n u) v := by
    change dotR u (v + (n:ℝ)⁻¹ • A v) = dotR (u + (n:ℝ)⁻¹ • A u) v
    rw [dotR_comm _ v, dotR_add, dotR_add, real_as_complex,real_as_complex,
      dotR_rmul,dotR_rmul,hs u v,dotR_comm u v]
  have h2 (n k : ℕ) (u v : State L) : dotR u ((F n ^ k) v) = dotR ((F n ^ k) u) v := by
    induction k generalizing u v with
    | zero => simp
    | succ k ih =>
      conv_lhs => rw [pow_succ', mul_apply_eq_comp, h1, ih]
      rw [pow_succ, mul_apply_eq_comp]
  have he : Tendsto (fun n => F n ^ n) atTop (𝓝 (NormedSpace.exp A)) := by
    simpa only [F,smul_zero,add_zero] using Hubbard.Euler.quadratic A 0
  have hc (u v : State L) :
      Continuous (fun G : State L →L[ℂ] State L => dotR u (G v)) :=
    Complex.continuous_re.comp
      (continuous_overlap_map continuous_const (continuous_id.clm_apply continuous_const))
  refine tendsto_nhds_unique ((hc x y).tendsto _ |>.comp he) ?_
  refine ((hc y x).tendsto _ |>.comp he).congr ?_
  intro n
  simp only [Function.comp_apply,h2 n n y x,dotR_comm _ x]

lemma thermal_symm (β : ℝ) {H : Op L} (hs : ∀ x y, dotR x (H y) = dotR y (H x))
    (x y : State L) : dotR x (thermal β H y) = dotR y (thermal β H x) := by
  apply fock_exp_symm
  intro v w
  change dotR v ((-β) • H w) = dotR w ((-β) • H v)
  rw [real_as_complex,real_as_complex,dotR_rmul,dotR_rmul,hs v w]

theorem thermal_pos (β : ℝ) {H : Op L} (hs : ∀ x y, dotR x (H y) = dotR y (H x))
    (x : State L) (hx : x ≠ 0) : 0 < dotR x (thermal β H x) := by
  let +nondep : NormedAlgebra ℚ (State L →L[ℂ] State L) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  let A := (-(β/2)) • LinearMap.toContinuousLinearMap H
  have he : thermal β H = thermal (β/2) H * thermal (β/2) H := by
    change NormedSpace.exp _ = NormedSpace.exp A * NormedSpace.exp A
    rw [← NormedSpace.exp_add_of_commute (Commute.refl A)]
    unfold A
    apply congrArg NormedSpace.exp
    apply ContinuousLinearMap.ext
    intro v
    change (-β) • H v = (-(β/2)) • H v + (-(β/2)) • H v
    rw [← add_smul,← neg_add,add_halves]
  have hn : thermal (β/2) H x ≠ 0 := by
    intro h
    have hi : NormedSpace.exp (-A) * thermal (β/2) H = 1 := by
      rw [show thermal (β/2) H = NormedSpace.exp A from rfl,
        ← NormedSpace.exp_add_of_commute (Commute.refl A).neg_left, neg_add_cancel,
        NormedSpace.exp_zero]
    exact hx (by
      have hh := congrArg (fun f : State L →L[ℂ] State L => f x) hi
      simpa [mul_apply_eq_comp,h] using hh.symm)
  rw [he,mul_apply_eq_comp,thermal_symm _ hs x]
  exact dotR_pos hn

lemma ket_diagonal (H : State L →L[ℂ] State L) (S : Finset (Mode L)) :
    (H (basisKet S) S).re = dotR (basisKet S) (H (basisKet S)) := by
  rw [dotR,overlap]
  simp [basisKet]

theorem thermalZ_pos (half : Bool) (β : ℝ) {H : Op L}
    (hs : ∀ x y, dotR x (H y) = dotR y (H x)) : 0 < thermalZ half β H := by
  have hp (S : Finset (Mode L)) : 0 < (thermal β H (basisKet S) S).re := by
    rw [ket_diagonal]
    exact thermal_pos β hs _ (fun h => by simpa [basisKet] using congrFun h S)
  rw [thermalZ,Complex.re_sum]
  apply sum_pos'
  · intro S _
    split
    · exact (hp S).le
    · exact le_rfl
  · let S := config (∅ : SpinSet L) ∅
    exact ⟨S,mem_univ S,by rw [ite_eq_left (Or.inr (SpinBasis.diag_card (∅ : SpinSet L)))]; exact hp S⟩

end Hubbard.GraphPair.Reflect
