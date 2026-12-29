module

public import NoGo.DensityMain
public import NoGo.WeakJoinBound

@[expose] public section

noncomputable section
namespace Hubbard.Density
open Hubbard.Ward Hubbard.Ward.Weak Hubbard.Ward.Torus Hubbard.Ward.Geometry
open Set
open scoped Matrix.Norms.L2Operator

/-- The curvature is the actual finite-volume Peierls response, not
an independent function that could be chosen arbitrarily. -/
def microscopicCurvature (t U : ℝ) (L : ℕ) [NeZero L]
    (n : ℕ) (T μ t' : ℝ) : ℝ :=
  4 * Hubbard.Ward.diagR (chargeR (L := L) (1 / T) t t' U μ)
    (fun e => (peierls L n e : ℂ)) / (1 / T)

theorem microscopicCurvature_phys (t U : ℝ) (k n : ℕ)
    {T : ℝ} (hT : 0 < T) (μ t' : ℝ) :
    Curvature (free (1/T) (Z_phys (L := evenSize k) (1/T) t t' U μ (peierls (evenSize k) n)))
      (microscopicCurvature t U (evenSize k) n T μ t') :=
  phys_curvature (evenSize_even k) (by unfold evenSize; omega)
    (div_pos one_pos hT) t t' U μ _

theorem gammaBreak_four {J : ℝ} (hJ : 0 < J) (μ t' : ℝ) :
    J * gammaBreak J μ t' ^ 4 = max |μ| |t'| := by
  unfold gammaBreak epsBreak
  rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg
    ((abs_nonneg μ).trans (le_max_left _ _)) hJ.le)]
  norm_num
  field_simp

/-- Uniform thermodynamic constants can dominate finite-volume constants. -/
def volume_mono {L n : ℕ} [NeZero L] {β γ C D C' D' a : ℝ}
    (V : Volume β γ C D L n a) (hC : C≤C') (hD : D≤D') :
    Volume β γ C' D' L n a where
  R := V.R
  response := ⟨V.response.posC.trans hC, fun v =>
    (V.response.upper v).trans (mul_le_mul_of_nonneg_right hC (by unfold sqL; positivity)),
    V.response.gaugeL, V.response.gaugeR⟩
  physical := V.physical
  fourth := fun h =>
    (neg_le_neg (mul_le_mul_of_nonneg_right hD (hs_nonneg _))).trans (V.fourth h)

/-- This is precisely the remaining real-contact estimate, isolated
from the otherwise fully explicit physical curvature and volume bridge. -/
def UniformMicroscopicContacts (t U J : ℝ) : Prop :=
  ∀ T₀ Tmax : ℝ, 0<T₀ → T₀≤Tmax →
    ∃ M≥0, ∀ k T, T ∈ Icc T₀ Tmax → ∀ μ t', |μ|≤J → |t'|≤J →
      ∃ w : Label (evenSize k)→Label (evenSize k)→ℝ,
        Schur w M ∧ (weakKernels (evenSize k) (1/T) t t' U μ
          (gammaBreak J μ t')).Contacts w

def microscopicWardBound_of_contacts (t U J : ℝ) (hJ : 0<J) (ht : |t|≤J)
    (hc : UniformMicroscopicContacts t U J) : MicroscopicWardBound t U J where
  curvature := microscopicCurvature t U
  compact_volume := by
    intro T₀ Tmax hT₀ hTm
    obtain ⟨M,hM,hw⟩ := hc T₀ Tmax hT₀ hTm
    refine ⟨weakRespConst (1/T₀) J, weakRespConst_nonneg (by positivity) hJ.le,
      weakFourthConst M (1/T₀) J, weakFourthConst_nonneg hM, ?_⟩
    intro k n T hT μ t' hμ ht'
    have hTpos : 0<T := hT₀.trans_le hT.1
    have hβ : 0<1/T := by positivity
    have hβle : 1/T≤1/T₀ := one_div_le_one_div_of_le hT₀ hT.1
    have hg0 := gammaBreak_nonneg hJ μ t'
    have hg1 : gammaBreak J μ t'≤1 := gammaBreak_le_of_bounds hJ (by norm_num)
      (by simpa using hμ) (by simpa using ht')
    have hg4 := gammaBreak_four hJ μ t'
    obtain ⟨w,hs,hloc⟩ := hw k T hT μ t' hμ ht'
    have V := microscopic_volume (L := evenSize k) (n := n) (evenSize_even k)
      (by unfold evenSize; omega) hβ hg0 hg1 ht
      (by rw [hg4]; exact le_max_right _ _) (by rw [hg4]; exact le_max_left _ _)
      (microscopicCurvature_phys t U k n hTpos μ t') hs hloc
    have hC : weakRespConst (1/T) J ≤ weakRespConst (1/T₀) J := by
      unfold weakRespConst; gcongr
    have hK : weakCurConst (1/T) J ≤ weakCurConst (1/T₀) J := by
      unfold weakCurConst; gcongr
    have hD : weakFourthConst M (1/T) J ≤ weakFourthConst M (1/T₀) J := by
      unfold weakFourthConst Kernels.contactCost nestedCost
      have := weakCurConst_nonneg (1/T) J
      gcongr
    exact ⟨volume_mono V hC hD⟩

#print axioms microscopicCurvature_phys
#print axioms gammaBreak_four
#print axioms volume_mono
#print axioms microscopicWardBound_of_contacts
end Hubbard.Density
