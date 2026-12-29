module
public import NoGo.WeakTaylorContact
@[expose] public section
noncomputable section
namespace Hubbard.Ward.Weak
open Hubbard.Ward Spectral Torus Geometry Matrix
open scoped Matrix.Norms.L2Operator

variable {L : ℕ} [NeZero L]

/-- The actual finite-volume free-energy curvature at the transverse Peierls
probe, including the hopping on every diagonal link. -/
def actualWeakCurv (β t t' U_int μ : ℝ) (n : ℕ) : ℝ :=
  4 * diagR (chargeR (L:=L) β t t' U_int μ)
    (fun e => (peierls L n e : ℂ)) / β

theorem actualWeakCurv_phys (he : Even L) (hL : 2 ≤ L) {β : ℝ} (hβ : 0 < β)
    (t t' U_int μ : ℝ) (n : ℕ) :
    Curvature (free β (Z_phys (L:=L) β t t' U_int μ (peierls L n)))
      (actualWeakCurv (L:=L) β t t' U_int μ n) :=
  phys_curvature he hL hβ t t' U_int μ (peierls L n)

/-- Eq. (1) of PR #108 for the actual microscopic Hamiltonian. No curvature,
contact, summability, or auxiliary-family hypotheses remain. The constant's
Schur factor is uniform under β ≤ βmax and all allowed μ, t′, γ. -/
theorem actual_weak_microscopic_finite_charge (he : Even L) (hL : 2 ≤ L)
    {β βmax t t' U_int μ γ J : ℝ} (n : ℕ)
    (hβ : 0 < β) (hβmax : β ≤ βmax) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hcut : cut L n γ ≤ 1)
    (ht : |t| ≤ J) (ht' : |t'| ≤ J * γ^4) (hμ : |μ| ≤ J * γ^4) :
    actualWeakCurv (L:=L) β t t' U_int μ n ≤
      weakChargeConst (weakTaylorSchurConst βmax J U_int) β J /
        (1 + Real.log (1 / cut L n γ)) := by
  obtain ⟨hw, hloc⟩ := weakTaylor_contacts_schur (L:=L) (U_int:=U_int)
    hβ.le hβmax hγ0 hγ1 ht ht' hμ
  exact microscopic_finite_charge he hL hβ hγ0 hγ1 hcut ht ht' hμ
    (actualWeakCurv_phys he hL hβ t t' U_int μ n) hw hloc

/-- Same exact microscopic finite-volume inequality written with the paper's
weak-breaking strength ε, allowing the zero-breaking endpoint γ=0. -/
theorem actual_weak_microscopic_charge_eps (he : Even L) (hL : 2 ≤ L)
    {β βmax t t' U_int μ ε J : ℝ} (n : ℕ)
    (hβ : 0 < β) (hβmax : β ≤ βmax) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hcut : cut L n (ε ^ (1/4 : ℝ)) ≤ 1)
    (ht : |t| ≤ J) (ht' : |t'| ≤ J * ε) (hμ : |μ| ≤ J * ε) :
    actualWeakCurv (L:=L) β t t' U_int μ n ≤
      weakChargeConst (weakTaylorSchurConst βmax J U_int) β J /
        (1 + Real.log (1 / cut L n (ε ^ (1/4 : ℝ)))) := by
  let γ := ε ^ (1/4 : ℝ)
  have hγ0 : 0 ≤ γ := Real.rpow_nonneg hε0 _
  have hγ1 : γ ≤ 1 := Real.rpow_le_one hε0 hε1 (by norm_num)
  have hγ4 : γ^4 = ε := by
    dsimp only [γ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε0]
    norm_num
  rw [← hγ4] at ht' hμ
  exact actual_weak_microscopic_finite_charge he hL n hβ hβmax hγ0 hγ1 hcut ht ht' hμ

#print axioms actualWeakCurv_phys
#print axioms actual_weak_microscopic_finite_charge
#print axioms actual_weak_microscopic_charge_eps
end Hubbard.Ward.Weak
