module
public import NoGo.GaussianFilter
public import NoGo.FilteredRowBound
public import NoGo.PhysicalSpectralIntegral

@[expose] public section
noncomputable section
namespace Hubbard.Ward.Compressibility.Physical
open Hubbard.Ward.Spectral Hubbard.Ward.Locality Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
local notation "Op" => Hubbard.Ward.Spectral.Op
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {A : Op ι} (hA : A.IsHermitian)

theorem pull_timeFilt_neg (X : Op ι) :
    pull hA (timeFilt (-A) X) = filt hA.eigenvalues (pull hA X) := by
  unfold timeFilt
  rw [pull_boltzmann_kernel hA kernel X (timeFilt_integrable hA.neg X)]
  exact timeFilt_eq_filt _ _

theorem pull_timeFilt_pos (X : Op ι) :
    pull hA (timeFilt A X) = filt (fun i => -hA.eigenvalues i) (pull hA X) := by
  unfold timeFilt
  rw [pull_kernel_heis hA kernel A X (timeFilt_integrable hA X),pull_diag]
  have hdiag : Hubbard.Ward.Spectral.diag hA.eigenvalues =
      -Hubbard.Ward.Spectral.diag (fun i => -hA.eigenvalues i) := by
    ext i j
    by_cases h : i = j
    · subst j; simp [Hubbard.Ward.Spectral.diag]
    · simp [Hubbard.Ward.Spectral.diag,h]
  rw [hdiag]
  exact timeFilt_eq_filt _ _

theorem pull_timeFilt_adjoint (X : Op ι) :
    pull hA (timeFilt A (star X)) = star (filt hA.eigenvalues (pull hA X)) := by
  rw [pull_timeFilt_pos,star_filt_neg,map_star]

theorem pull_filt_norm_bound (X : Op ι) :
    ‖filt hA.eigenvalues (pull hA X)‖ ≤ (∫ t : ℝ, ‖kernel t‖)*‖X‖ := by
  rw [← pull_timeFilt_neg hA,pull_norm hA]
  exact timeFilt_norm_le hA.neg X

/-- Exact basis transport of the physical LR envelope for two Gaussian
filters, with an independent adjoint of the first endpoint. -/
theorem pull_filt_pair_bound (X Y : Op ι) (s : Bool) {C v : ℝ}
    (h : ∀ t u : ℝ, ‖Acmt
      (heis (if s then A else -A) t (if s then star X else X))
      (heis (-A) u Y)‖ ≤ C*Real.exp (v*|t|)*Real.exp (v*|u|)) :
    ‖anti (if s then star (filt hA.eigenvalues (pull hA X))
      else filt hA.eigenvalues (pull hA X)) (filt hA.eigenvalues (pull hA Y))‖ ≤
      C*(kernelMoment v)^2 := by
  cases s
  · simp only [Bool.false_eq_true,ite_false] at h ⊢
    rw [← pull_timeFilt_neg hA X,← pull_timeFilt_neg hA Y,anti,pull_anticommutator_norm hA]
    exact timeFilt_pair_bound hA.neg hA.neg X Y h
  · simp only [ite_true] at h ⊢
    rw [← pull_timeFilt_adjoint hA X,← pull_timeFilt_neg hA Y,anti,pull_anticommutator_norm hA]
    exact timeFilt_pair_bound hA hA.neg (star X) Y h

#print axioms pull_filt_norm_bound
#print axioms pull_filt_pair_bound

end Hubbard.Ward.Compressibility.Physical

