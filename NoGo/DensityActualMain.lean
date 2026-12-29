module
public import NoGo.DensityPhysicalWard
public import NoGo.DensityPhysicalResponse
public import NoGo.ActualCompressibility

@[expose] public section
noncomputable section
namespace Hubbard.Density
open Filter Set Topology Hubbard.Ward Hubbard.Ward.Weak

/-- The complete actual fixed-average-density positive-temperature
response bound: no assumed compressibility, microscopic Ward,
infinite-volume KMS or pressure-limit setup. -/
theorem actual_mean_density_stiffness_lt
    {t U J : ℝ} (hJ : 0<J) (htJ : |t|≤J)
    {T₀ Tmax B : ℝ} (hT₀ : 0<T₀) (hT : T₀≤Tmax) (hB : 0<B) :
    ∃ δ₀>0, ∃ t'₀>0, δ₀≤1 ∧
      ∃ B'<B, ∀ T∈Icc T₀ Tmax, ∀ δ t', |δ|<δ₀ → |t'|≤t'₀ →
        stiffnessDensity (physicalMicroscopicWardBound (U:=U) hJ htJ) T δ t'≤(B':EReal) :=
  mean_density_stiffness_lt_finite hJ
    (Hubbard.Ward.Compressibility.Physical.actual_uniformQuadraticConvexity t U)
    (physicalMicroscopicWardBound hJ htJ) hT₀ hT hB

/-- The full #108 conventional BKT transition-temperature limit for
the concrete Hubbard Hamiltonian at grand-canonical mean density.
No unproved physical bound is an input. -/
theorem actual_mean_density_tBKT_tendsto_zero
    {t U J m Dmax : ℝ} (ht : 0<t) (hJ : 0<J) (htJ : |t|≤J)
    (hm : 0<m) (hD : 0<Dmax) :
    Tendsto (fun p : ℝ×ℝ=>hubbardTBKT (physicalMicroscopicWardBound (U:=U) hJ htJ) m Dmax p.1 p.2)
      (𝓝 ((0:ℝ),(0:ℝ))) (𝓝 0) :=
  actual_mean_density_tBKT_tendsto_zero_of_variance ht hJ htJ hm hD
    (Hubbard.Ward.Compressibility.Physical.actual_uniformChargeVariance t U)

theorem actual_charge2e_tBKT_tendsto_zero
    {t U J Dmax : ℝ} (ht : 0<t) (hJ : 0<J) (htJ : |t|≤J) (hD : 0<Dmax) :
    Tendsto (fun p : ℝ×ℝ=>hubbardTBKT (physicalMicroscopicWardBound (U:=U) hJ htJ) 2 Dmax p.1 p.2)
      (𝓝 ((0:ℝ),(0:ℝ))) (𝓝 0) :=
  actual_mean_density_tBKT_tendsto_zero ht hJ htJ (by norm_num) hD

theorem actual_charge4e_tBKT_tendsto_zero
    {t U J Dmax : ℝ} (ht : 0<t) (hJ : 0<J) (htJ : |t|≤J) (hD : 0<Dmax) :
    Tendsto (fun p : ℝ×ℝ=>hubbardTBKT (physicalMicroscopicWardBound (U:=U) hJ htJ) 4 Dmax p.1 p.2)
      (𝓝 ((0:ℝ),(0:ℝ))) (𝓝 0) :=
  actual_mean_density_tBKT_tendsto_zero ht hJ htJ (by norm_num) hD

#print axioms actual_mean_density_stiffness_lt
#print axioms actual_mean_density_tBKT_tendsto_zero
#print axioms actual_charge2e_tBKT_tendsto_zero
#print axioms actual_charge4e_tBKT_tendsto_zero
end Hubbard.Density
