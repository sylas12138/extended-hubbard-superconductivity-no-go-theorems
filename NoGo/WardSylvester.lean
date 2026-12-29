module

public import NoGo.WardCalculus

@[expose] public section

/-!
# Smooth QBP field by the invertible Sylvester equation

The QBP field is constructed for any smooth family of Hermitian matrices.
No smooth choice of eigenvectors is needed and crossings are permitted.
-/

noncomputable section
namespace Hubbard.Ward.TraceJet

open scoped ContDiff Matrix.Norms.L2Operator
open Spectral Matrix NormedSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def syl : Op ι →L[ℝ] Op ι →L[ℝ] Op ι :=
  (ContinuousLinearMap.mul ℝ (Op ι)).flip + ContinuousLinearMap.mul ℝ (Op ι)

theorem syl_apply (A B : Op ι) : syl A B = J B A := rfl

theorem inj_diag (k : ι → ℝ) :
    Function.Injective (syl (exp (diag k))) := by
  intro A B h
  rw [syl_apply,syl_apply,J,J,diag_exp] at h
  ext i j
  have hx := congrArg (fun M : Op ι => M i j) h
  simp only [Matrix.add_apply,Spectral.diag,Matrix.diagonal_mul,Matrix.mul_diagonal] at hx
  have hn : (((Real.exp (k i):ℂ) + (Real.exp (k j):ℂ))) ≠ 0 := by
    rw [← Complex.ofReal_add]
    exact_mod_cast (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  apply mul_left_cancel₀ hn
  linear_combination hx

theorem inj_hermitian {A : Op ι} (hA : A.IsHermitian) :
    Function.Injective (syl (exp A)) := by
  let +nondep : NormedAlgebra ℚ (Op ι) := NormedAlgebra.restrictScalars ℚ ℝ (Op ι)
  let e := Unitary.conjStarAlgAut ℂ (Op ι) hA.eigenvectorUnitary
  have hdiag : A = e (diag hA.eigenvalues) := hA.spectral_theorem
  have he : Continuous e.symm := e.symm.toAlgEquiv.toLinearEquiv.continuous_of_finiteDimensional
  intro B C h
  apply e.symm.injective
  apply inj_diag hA.eigenvalues
  have hx := congrArg e.symm h
  simp only [syl_apply,J,map_add,map_mul,map_exp _ he,hdiag,e.symm_apply_apply] at hx ⊢
  exact hx

theorem syl_inv {A : Op ι} (hA : A.IsHermitian) : (syl (exp A)).IsInvertible := by
  let M := (syl (exp A)).toLinearMap
  have hM : Function.Injective M := inj_hermitian hA
  exact ⟨(LinearEquiv.ofBijective M ⟨hM,LinearMap.injective_iff_surjective.mp hM⟩).toContinuousLinearEquiv,rfl⟩

def rho (H : X → Op ι) : X → Op ι := exp ∘ H

def phi (H : X → Op ι) (u x : X) : Op ι :=
  (syl (rho H x)).inverse (δ u (rho H) x + δ u (rho H) x)

variable {H : X → Op ι}

theorem law (hH : ∀ x, (H x).IsHermitian) (u : X) : Law u (phi H u) (rho H) := by
  intro x
  exact ((syl_inv (hH x)).self_apply_inverse _).symm

theorem smooth_rho (hd : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (rho H) := by
  rw [contDiff_iff_contDiffAt]
  exact fun x => (exp_analytic (𝕂:=ℝ) (H x)).contDiffAt.comp x hd.contDiffAt

theorem smooth_phi (hd : ContDiff ℝ ∞ H) (hH : ∀ x, (H x).IsHermitian) (u : X) :
    ContDiff ℝ ∞ (phi H u) := by
  have hρ := smooth_rho hd
  have hs : ContDiff ℝ ∞ (syl (ι:=ι)) := ContinuousLinearMap.contDiff _
  have h : ContDiff ℝ ∞ (fun x => (syl (rho H x)).inverse) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (syl_inv (hH x)).contDiffAt_map_inverse.comp x (hs.comp hρ).contDiffAt
  exact h.clm_apply ((smooth hρ u).add (smooth hρ u))

theorem phi_diag (hd : ContDiff ℝ ∞ H) (hH : ∀ x, (H x).IsHermitian)
    {k : ι → ℝ} {x : X} (h : H x = Spectral.diag k) (u : X) :
    phi H u x = dress k (δ u H x) := by
  apply (syl_inv (hH x)).injective
  have ha : δ u (rho H) x = fderiv ℝ exp (H x) (δ u H x) := by
    rw [δ,rho,((exp_differentiable (H x)).comp x
      (hd.differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl
  change syl (rho H x) _ = syl (rho H x) _
  rw [syl_apply,syl_apply,← law hH u x,ha,rho,Function.comp_apply,h,← two_smul ℕ,qbp]

theorem normalized (k : ι → ℝ) (A : Op ι) :
    state k A = trace (A * exp (Spectral.diag k)) / (Z k : ℂ) := by
  rw [state_apply,diag_exp,trace,Finset.sum_div]
  simp only [Spectral.diag,diag_apply,mul_diagonal,prob,Complex.ofReal_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

def taps (H : X → Op ι) (u v w t x : X) := samples (phi H u) (phi H v) (phi H w) (phi H t) v w t x

def partition (H : X → Op ι) (x : X) : ℂ := trace (rho H x)

theorem smooth_partition (hd : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (partition H) :=
  (tr (ι:=ι)).contDiff.comp (smooth_rho hd)

theorem fourth_gibbs (hd : ContDiff ℝ ∞ H) (hH : ∀ x, (H x).IsHermitian)
    {k : ι → ℝ} {x : X} (h : H x = Spectral.diag k) (u v w t : X) :
    8 * fourth (partition H) u v w t x / (Z k : ℂ) = state k (taps H u v w t x).raw := by
  unfold partition
  rw [normalized, fourth_trace (smooth_rho hd) (smooth_phi hd hH _)
    (smooth_phi hd hH _) (smooth_phi hd hH _) (law hH u) (law hH v) (law hH w) (law hH t)]
  simp only [taps,rho,Function.comp_apply,h]

#print axioms phi_diag
#print axioms fourth_gibbs

end Hubbard.Ward.TraceJet
