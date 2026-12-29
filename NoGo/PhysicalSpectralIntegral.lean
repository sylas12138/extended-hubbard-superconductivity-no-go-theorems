module
public import NoGo.PhysicalSpectralBridge
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
@[expose] public section
noncomputable section
namespace Hubbard.Ward.Compressibility.Physical
open Hubbard.Ward Hubbard.Ward.Spectral Hubbard.Density Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Op ι} (hA : A.IsHermitian)

/-- The fixed spectral-basis conjugation is a continuous complex-linear map. -/
def pullCLM : Op ι →L[ℂ] Op ι :=
  ({toFun := pull hA, map_add' := map_add (pull hA), map_smul' := map_smul (pull hA)} :
    Op ι →ₗ[ℂ] Op ι).toContinuousLinearMap

theorem pull_integral (f : ℝ → Op ι) (hf : Integrable f) :
    pull hA (∫ s : ℝ, f s) = ∫ s : ℝ, pull hA (f s) := by
  change pullCLM hA (∫ s : ℝ, f s) = ∫ s : ℝ, pullCLM hA (f s)
  exact ((pullCLM hA).integral_comp_comm hf).symm

/-- Conjugation passes exactly through a physical real-time kernel, without any
    approximation or assumption on the spectral weight. -/
theorem pull_kernel_heis (κ : ℝ → ℂ) (H X : Op ι)
    (hf : Integrable (fun s : ℝ => κ s • Hubbard.Ward.Locality.heis H s X)) :
    pull hA (∫ s : ℝ, κ s • Hubbard.Ward.Locality.heis H s X) =
      ∫ s : ℝ, κ s • Hubbard.Ward.Locality.heis (pull hA H) s (pull hA X) := by
  rw [pull_integral hA _ hf]
  simp only [map_smul,pull_heis]

theorem pull_boltzmann_kernel (κ : ℝ → ℂ) (X : Op ι)
    (hf : Integrable (fun s : ℝ => κ s • Hubbard.Ward.Locality.heis (-A) s X)) :
    pull hA (∫ s : ℝ, κ s • Hubbard.Ward.Locality.heis (-A) s X) =
      ∫ s : ℝ, κ s • Hubbard.Ward.Locality.heis
        (-(Hubbard.Ward.Spectral.diag hA.eigenvalues)) s (pull hA X) := by
  rw [pull_kernel_heis hA κ (-A) X hf,map_neg,pull_diag]

theorem pull_anticommutator_norm [Nonempty ι] (X Y : Op ι) :
    ‖pull hA X*pull hA Y + pull hA Y*pull hA X‖ = ‖X*Y+Y*X‖ := by
  simpa only [map_add,map_mul] using pull_norm hA (X*Y+Y*X)

#print axioms pull_integral
#print axioms pull_boltzmann_kernel
#print axioms pull_anticommutator_norm
end Hubbard.Ward.Compressibility.Physical
