module

public import NoGo.WeakJoinSource
public import NoGo.WeakBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Microscopic finite-volume charge stiffness bound for the square Hubbard model (§1–§5)

This module assembles the concrete CAR Fock algebra (`WeakJoinCAR`), exact Nambu
transformation and auxiliary orientation (`WeakJoinNambu`), physical charge response
and Peierls curvature (`WeakJoinResponse`), rescaled source and gradient currents
(`WeakJoinSource`), C∞ fourth-derivative/QBP bridge (`WeakJoinBridge`), real-to-complex
Ward identity (`WeakWard`), QBP remainder (`WardRemainder`), and exact two-band Fourier
synthesis (`WeakBound`).

The ONLY remaining conditional hypothesis is the uniform QBP connected-kernel
localization `(hw : Schur w M) (hloc : (weakKernels L β t t' U_int μ γ).Contacts w)`
from §3 Eq. (7) (Lieb–Robinson + real-time QBP truncation). All microscopic model
identities, exact auxiliary orientation gauge equivalences, symmetries, charge gauge
invariance, uniform diamagnetic response, uniform gradient currents, and exact Peierls
curvature identification (including diagonal `t'` links) are proved unconditionally.
-/

noncomputable section
namespace Hubbard.Ward.Weak

open Matrix Finset Filter Topology NormedSpace Spectral TraceJet Geometry Bridge Torus
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- Uniform diamagnetic response constant `C = 2 β J`, independent of `L, ε, γ, n`. -/
def weakRespConst (β J : ℝ) : ℝ := 2 * β * J

/-- Uniform thermal gradient-current constant `K = √(72 β J)`, independent of `L, ε, γ, n`. -/
def weakCurConst (β J : ℝ) : ℝ := Real.sqrt (72 * β * J)

/-- Fourth-order remainder constant `D = contactCost M √(72 β J)`. -/
def weakFourthConst (M β J : ℝ) : ℝ := Kernels.contactCost M (weakCurConst β J)

/-- Overall microscopic stiffness bound constant `C(β, J, M)` in Eq. (1). -/
def weakChargeConst (M β J : ℝ) : ℝ :=
  chargeConst β (weakRespConst β J) (weakFourthConst M β J)

theorem weakRespConst_nonneg {β J : ℝ} (hβ : 0 ≤ β) (hJ : 0 ≤ J) :
    0 ≤ weakRespConst β J := by
  unfold weakRespConst; positivity

theorem weakCurConst_nonneg (β J : ℝ) : 0 ≤ weakCurConst β J :=
  Real.sqrt_nonneg _

theorem weakFourthConst_nonneg {M β J : ℝ} (hM : 0 ≤ M) :
    0 ≤ weakFourthConst M β J :=
  Kernels.cost_nonneg hM (weakCurConst_nonneg β J)

theorem weakChargeConst_nonneg {M β J : ℝ} (hβ : 0 < β) (hJ : 0 ≤ J) (hM : 0 ≤ M) :
    0 ≤ weakChargeConst M β J :=
  chargeConst_nn hβ (weakRespConst_nonneg hβ.le hJ) (weakFourthConst_nonneg hM)

/-- Coordinate-basis QBP derivative kernels of the rescaled Hubbard source family `K_diag`. -/
abbrev weakKernels (L : ℕ) [NeZero L] (β t t' U_int μ γ : ℝ) :
    Kernels (Label L) (Op (FockL L)) :=
  qbpKernels (K_diag (L := L) β t t' U_int μ γ)

/-- Fourth-order family lower bound `Weak.Fourth` derived directly from the microscopic
Hubbard Hamiltonian, conditional only on uniform QBP kernel localization `Contacts w`
with Schur weight `w`. -/
theorem microscopic_fourth {L : ℕ} [NeZero L] {I : Type} [Fintype I]
    {β t t' U_int μ γ J M : ℝ} {w : Label L → Label L → ℝ}
    (hβ : 0 ≤ β) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ht : |t| ≤ J) (ht' : |t'| ≤ J * γ ^ 4) (hμ : |μ| ≤ J * γ ^ 4)
    (hw : Schur w M)
    (hloc : (weakKernels L β t t' U_int μ γ).Contacts w)
    (f : I → Cell L → ℂ) :
    Fourth (chargeR (L := L) β t t' U_int μ) γ (weakFourthConst M β J) f := by
  have hγ_or : γ ≠ 0 ∨ (t' = 0 ∧ μ = 0) := by
    by_cases hγz : γ = 0
    · right
      subst hγz
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at ht' hμ
      exact ⟨abs_nonpos_iff.mp ht', abs_nonpos_iff.mp hμ⟩
    · exact Or.inl hγz
  exact bridge_fourth
    (G := square L) (D := Weak.fields L γ)
    (R := chargeR (L := L) β t t' U_int μ)
    (W_link := W_link (L := L) β t t' U_int μ)
    (K := K_diag (L := L) β t t' U_int μ γ)
    (K_diag_smooth β t t' U_int μ γ)
    (K_diag_herm β t t' U_int μ γ)
    (K_diag_zero β t t' U_int μ γ)
    (W_link_symmetries β t t' U_int μ)
    (W_link_secondTaylor β t t' U_int μ)
    (chargeR_symm β t t' U_int μ)
    (partition_K_diag_even β t t' U_int μ γ)
    (fun _ _ hf hg s => partition_K_diag_plane_any β t t' U_int μ γ hγ_or hf hg s)
    (fun _ hf s => partition_K_diag_axisA_any β t t' U_int μ γ hγ_or hf s)
    (fun _ hg s => partition_K_diag_axisB_any β t t' U_int μ γ hγ_or hg s)
    hw (weakCurConst_nonneg β J) hloc
    (qbpKernels_currents hβ hγ0 hγ1 ht ht' hμ)
    f

/-- Construction of `Weak.Volume` for the actual microscopic 2D square-lattice Hubbard model
with real NN `t`, real diagonal `t'`, arbitrary finite onsite `U_int`, real centered `μ`,
and full physical Peierls phase `peierls L n` on all links (valid for all `γ ∈ [0, 1]`,
including the exact symmetric point `γ = 0, t' = 0, μ = 0`). -/
def microscopic_volume {L n : ℕ} [NeZero L]
    (he : Even L) (hL : 2 ≤ L)
    {β t t' U_int μ γ J M a : ℝ} {w : Label L → Label L → ℝ}
    (hβ : 0 < β) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ht : |t| ≤ J) (ht' : |t'| ≤ J * γ ^ 4) (hμ : |μ| ≤ J * γ ^ 4)
    (ha : Curvature (free β (Z_phys (L := L) β t t' U_int μ (peierls L n))) a)
    (hw : Schur w M)
    (hloc : (weakKernels L β t t' U_int μ γ).Contacts w) :
    Volume β γ (weakRespConst β J) (weakFourthConst M β J) L n a where
  R := chargeR (L := L) β t t' U_int μ
  response := by
    have hJ : 0 ≤ J := (abs_nonneg t).trans ht
    have hγ4 : γ ^ 4 ≤ 1 := by
      have h2 : γ ^ 2 ≤ 1 := by nlinarith
      have h4 : γ ^ 4 = (γ ^ 2) ^ 2 := by ring
      rw [h4]; nlinarith
    exact chargeR_response hβ.le hJ ht (ht'.trans (by nlinarith))
  physical := phys_probe_eq he hL hβ t t' U_int μ n ha
  fourth := fun _ => microscopic_fourth hβ.le hγ0 hγ1 ht ht' hμ hw hloc (testAt L n γ)

/-- Main finite-volume charge stiffness bound (Eq. (1)) parameterized by `γ ∈ [0, 1]`
with `|t'|, |μ| ≤ J γ^4`, conditional only on the QBP kernel localization `(hw, hloc)`. -/
theorem microscopic_finite_charge {L n : ℕ} [NeZero L]
    (he : Even L) (hL : 2 ≤ L)
    {β t t' U_int μ γ J M a : ℝ} {w : Label L → Label L → ℝ}
    (hβ : 0 < β) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hcut : cut L n γ ≤ 1)
    (ht : |t| ≤ J) (ht' : |t'| ≤ J * γ ^ 4) (hμ : |μ| ≤ J * γ ^ 4)
    (ha : Curvature (free β (Z_phys (L := L) β t t' U_int μ (peierls L n))) a)
    (hw : Schur w M)
    (hloc : (weakKernels L β t t' U_int μ γ).Contacts w) :
    a ≤ weakChargeConst M β J / (1 + Real.log (1 / cut L n γ)) :=
  finite_charge hβ (weakFourthConst_nonneg hw.nonneg) hγ0 hcut
    (microscopic_volume he hL hβ hγ0 hγ1 ht ht' hμ ha hw hloc)

/-- Main finite-volume charge stiffness bound (Eq. (1)) stated directly in terms of the
symmetry-breaking strength `ε ∈ [0, 1]` with `γ = ε^(1/4)`, `|t| ≤ J`, `|t'| ≤ J ε`, `|μ| ≤ J ε`. -/
theorem microscopic_charge_eps {L n : ℕ} [NeZero L]
    (he : Even L) (hL : 2 ≤ L)
    {β t t' U_int μ ε J M a : ℝ} {w : Label L → Label L → ℝ}
    (hβ : 0 < β) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hcut : cut L n (ε ^ (1 / 4 : ℝ)) ≤ 1)
    (ht : |t| ≤ J) (ht' : |t'| ≤ J * ε) (hμ : |μ| ≤ J * ε)
    (ha : Curvature (free β (Z_phys (L := L) β t t' U_int μ (peierls L n))) a)
    (hw : Schur w M)
    (hloc : (weakKernels L β t t' U_int μ (ε ^ (1 / 4 : ℝ))).Contacts w) :
    a ≤ weakChargeConst M β J / (1 + Real.log (1 / cut L n (ε ^ (1 / 4 : ℝ)))) := by
  let γ := ε ^ (1 / 4 : ℝ)
  have hγ0 : 0 ≤ γ := Real.rpow_nonneg hε0 _
  have hγ1 : γ ≤ 1 := Real.rpow_le_one hε0 hε1 (by norm_num)
  have hγ4 : γ ^ 4 = ε := by
    dsimp only [γ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε0]
    norm_num
  rw [← hγ4] at ht' hμ
  exact microscopic_finite_charge he hL hβ hγ0 hγ1 hcut ht ht' hμ ha hw hloc

/-- `LogBound` formulation for downstream thermodynamic / BKT / mean-density limits (§6). -/
theorem microscopic_charge_log {L n : ℕ} [NeZero L]
    (he : Even L) (hL : 2 ≤ L)
    {β t t' U_int μ γ J M a : ℝ} {w : Label L → Label L → ℝ}
    (hβ : 0 < β) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ht : |t| ≤ J) (ht' : |t'| ≤ J * γ ^ 4) (hμ : |μ| ≤ J * γ ^ 4)
    (ha : Curvature (free β (Z_phys (L := L) β t t' U_int μ (peierls L n))) a)
    (hw : Schur w M)
    (hloc : (weakKernels L β t t' U_int μ γ).Contacts w) :
    LogBound (weakChargeConst M β J) (cut L n γ) a :=
  charge_log hβ (weakFourthConst_nonneg hw.nonneg) hγ0
    (microscopic_volume he hL hβ hγ0 hγ1 ht ht' hμ ha hw hloc)

#print axioms microscopic_fourth
#print axioms microscopic_volume
#print axioms microscopic_finite_charge
#print axioms microscopic_charge_eps
#print axioms microscopic_charge_log

end Hubbard.Ward.Weak
