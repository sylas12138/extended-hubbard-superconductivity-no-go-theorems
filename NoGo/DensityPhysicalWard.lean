module
public import NoGo.DensityWardBridge
public import NoGo.DensityFiniteMain
public import NoGo.DensityVarianceConvex
public import NoGo.WeakTaylorContact

@[expose] public section
noncomputable section
namespace Hubbard.Density
open Hubbard.Ward Hubbard.Ward.Weak Filter Set Topology
open scoped Matrix.Norms.L2Operator

/-- True finite microscopic Ward contact estimate, with constants uniform
throughout each positive compact temperature interval. -/
theorem uniformMicroscopicContacts_of_hopping {t U J : ℝ} (hJ : 0<J) (ht : |t|≤J) :
    UniformMicroscopicContacts t U J := by
  intro T₀ Tmax hT₀ hT
  let βmax : ℝ := 1/T₀
  have hβM : 0≤βmax := by positivity
  have hbase := weakTaylor_contacts_schur (L:=evenSize 0) (β:=βmax) (βmax:=βmax)
    (t:=t) (t':=0) (U_int:=U) (μ:=0) (γ:=0) (J:=J)
    hβM le_rfl le_rfl (by norm_num) ht (by simp) (by simp)
  refine ⟨weakTaylorSchurConst βmax J U,hbase.1.nonneg,?_⟩
  intro k T hTm μ t' hμ ht'
  have hTpos : 0<T := hT₀.trans_le hTm.1
  have hβ : 0≤1/T := by positivity
  have hβle : 1/T≤βmax := one_div_le_one_div_of_le hT₀ hTm.1
  have hg0 := gammaBreak_nonneg hJ μ t'
  have hg1 : gammaBreak J μ t'≤1 := gammaBreak_le_of_bounds hJ (by norm_num)
    (by simpa using hμ) (by simpa using ht')
  have hg4 := gammaBreak_four hJ μ t'
  have h := weakTaylor_contacts_schur (L:=evenSize k) (β:=1/T) (βmax:=βmax)
    (t:=t) (t':=t') (U_int:=U) (μ:=μ) (γ:=gammaBreak J μ t') (J:=J)
    hβ hβle hg0 hg1 ht (by rw [hg4]; exact le_max_right _ _)
    (by rw [hg4]; exact le_max_left _ _)
  exact ⟨weakTaylorWeight (evenSize k) βmax J U,h⟩

/-- Actual Peierls curvature with no assumed microscopic Ward input. -/
def physicalMicroscopicWardBound {t U J : ℝ} (hJ : 0<J) (ht : |t|≤J) :
    MicroscopicWardBound t U J :=
  microscopicWardBound_of_contacts t U J hJ ht (uniformMicroscopicContacts_of_hopping hJ ht)

theorem physicalMicroscopicWardBound_curvature {t U J : ℝ}
    (hJ : 0<J) (ht : |t|≤J) (L : ℕ) [NeZero L] (n : ℕ) (T μ t' : ℝ) :
    (physicalMicroscopicWardBound (U:=U) hJ ht).curvature L n T μ t' =
      microscopicCurvature t U L n T μ t' := rfl

/-- Actual fixed-chemical-potential conventional BKT exclusion in an
open neighborhood of the half-filled, no-diagonal-hopping model. -/
theorem actual_open_neighborhood_excludes_bkt
    {t U J m Dmax T₀ : ℝ} (hJ : 0<J) (ht : |t|≤J)
    (hm : 0<m) (hD : 0<Dmax) (hT₀ : 0<T₀) :
    ∃ ε₀>0, ε₀≤1 ∧ ∀ T≥T₀, ∀ μ t' : ℝ, max |μ| |t'|/J≤ε₀ →
      ¬ ConventionalBKT m Dmax T
        (stiffnessGC (physicalMicroscopicWardBound (U:=U) hJ ht) T μ t') :=
  open_neighborhood_excludes_bkt hJ hm hD hT₀ (physicalMicroscopicWardBound hJ ht)

/-- The fixed-density-average conclusion now has just one remaining
microscopic hypothesis: the actual finite extensive Gibbs charge
variance lower bound, not an undefined Ward or infinite KMS field. -/
theorem actual_mean_density_tBKT_tendsto_zero_of_variance
    {t U J m Dmax : ℝ} (ht : 0<t) (hJ : 0<J) (htJ : |t|≤J)
    (hm : 0<m) (hD : 0<Dmax) (HV : UniformChargeVariance t U) :
    Tendsto (fun p : ℝ×ℝ=>hubbardTBKT (physicalMicroscopicWardBound (U:=U) hJ htJ) m Dmax p.1 p.2)
      (𝓝 ((0:ℝ),(0:ℝ))) (𝓝 0) :=
  mean_density_tBKT_tendsto_zero_finite ht hJ hm hD
    (uniformQuadraticConvexity_of_chargeVariance HV) (physicalMicroscopicWardBound hJ htJ)

#print axioms uniformMicroscopicContacts_of_hopping
#print axioms physicalMicroscopicWardBound
#print axioms physicalMicroscopicWardBound_curvature
#print axioms actual_open_neighborhood_excludes_bkt
#print axioms actual_mean_density_tBKT_tendsto_zero_of_variance
end Hubbard.Density
