module
public import NoGo.DensityPhysicalWard

@[expose] public section
noncomputable section
namespace Hubbard.Density
open Hubbard.Ward Hubbard.Ward.Weak Set Filter Topology
open scoped Matrix.Norms.L2Operator

/-- The actual finite-volume Peierls logarithmic charge-curvature bound,
uniform on every positive compact temperature interval. No BKT
criterion, pressure limit or compressibility assumption is used. -/
theorem actual_uniform_logBound {t U J : ℝ} (hJ : 0<J) (ht : |t|≤J)
    {T₀ Tmax : ℝ} (hT₀ : 0<T₀) (hT : T₀≤Tmax) :
    ∃ K≥0, ∀ (k n : ℕ) (T : ℝ), T∈Icc T₀ Tmax → ∀ μ t' : ℝ,
      |μ|≤J → |t'|≤J →
      LogBound K (cut (evenSize k) n (gammaBreak J μ t'))
        (2*microscopicCurvature t U (evenSize k) n T μ t') :=
  compact_logBound hJ (physicalMicroscopicWardBound hJ ht) hT₀ hT

/-- The physical curvature appearing in the bound is indeed the
derivative of the original Peierls partition, not a proxy. -/
theorem actual_curvature_phys {t U J : ℝ} (hJ : 0<J) (ht : |t|≤J)
    (k n : ℕ) {T : ℝ} (hT : 0<T) (μ t' : ℝ) :
    Curvature (free (1/T) (Z_phys (L:=evenSize k) (1/T) t t' U μ (peierls (evenSize k) n)))
      ((physicalMicroscopicWardBound (U:=U) hJ ht).curvature (evenSize k) n T μ t') :=
  microscopicCurvature_phys t U k n hT μ t'

#print axioms actual_uniform_logBound
#print axioms actual_curvature_phys
end Hubbard.Density
