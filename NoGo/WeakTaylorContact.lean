module
public import NoGo.WeakGroupedReal
public import NoGo.WeakLocalHamUniform
public import NoGo.WeakTaylorCoefficients
public import NoGo.KernelTaylorBasis
public import NoGo.KernelPrecomp
public import NoGo.LocalityKernelPullback
public import NoGo.WeakJoinLocalSupport
public import NoGo.WeakGroupedGeometry

@[expose] public section
noncomputable section
namespace Hubbard.Ward.Weak

open Matrix Finset Spectral TraceJet Locality Geometry Torus Bridge
open scoped ContDiff Matrix.Norms.L2Operator

variable {L : ℕ} [NeZero L]

/-- Replacing each real local source by its holomorphic fourth-degree Taylor
polynomial preserves the actual four-jet, and the coefficient algebra is the
same physical local even algebra (including its common energy-basis transport).
No uniform complex growth of the original γ-dependent rotations is assumed. -/
def weakTaylorFamily (β t t' U_int μ γ : ℝ) :
    LocalGaugeFamily (torusGraph L)
      (nambuLocalAlgebra (L:=L) β t t' U_int μ) (Cell L) 10 :=
  taylor4Family (weakLocalHam (L:=L) β t t' U_int μ) realGroupSupp id
    realGroupSupp_self (taylor4Coefficients (realGroupedDelta β t t' U_int μ γ))
    (taylor4Coefficients_local _ (fun z =>
      (nambuLocalAlgebra β t t' U_int μ).alg (realGroupSupp z))
      (fun z => (realGroupedDelta_analytic β t t' U_int μ γ z).of_le le_top)
      (realGroupedDelta_mem β t t' U_int μ γ))
    (taylor4Coefficients_hermitian _
      (fun z => (realGroupedDelta_analytic β t t' U_int μ γ z).of_le le_top)
      (realGroupedDelta_herm β t t' U_int μ γ))

/-- The actual ordered basis Taylor polynomial has the identical real four-jet
on every anchor cell. -/
theorem weakTaylorFamily_realJet (β t t' U_int μ γ : ℝ) (z : Cell L) :
    JetEq 4 (fun u : Fin 10 → ℝ =>
      (weakTaylorFamily β t t' U_int μ γ).Δ z (ofRealVec u))
      (realGroupedDelta β t t' U_int μ γ z) 0 := by
  exact basisTaylor4_complexPoly_realJet
    (realGroupedDelta_analytic β t t' U_int μ γ z).contDiffAt
    (realGroupedDelta_zero β t t' U_int μ γ z)

/-- Exact assembly of local four-jets into the original augmented real
source space, including the common zero-field Boltzmann operator. -/
theorem weakTaylorFamily_globalJet (β t t' U_int μ γ : ℝ) :
    JetEq 4 ((weakTaylorFamily (L:=L) β t t' U_int μ γ).H ∘
      (groupParamLinear (L:=L)).toContinuousLinearMap)
      (K_diag (L:=L) β t t' U_int μ γ) 0 := by
  let F := weakTaylorFamily (L:=L) β t t' U_int μ γ
  let G := (groupParamLinear (L:=L)).toContinuousLinearMap
  let E (z : Cell L) : Src (Label L) →L[ℝ] (Fin 10 → ℝ) :=
    (ContinuousLinearMap.proj z).comp G
  let f (z : Cell L) (u : Fin 10 → ℝ) := F.Δ z (ofRealVec u)
  let g := realGroupedDelta (L:=L) β t t' U_int μ γ
  have hf (z : Cell L) : ContDiff ℝ ∞ (f z) :=
    ((F.Δ_holo z).restrict_scalars ℝ).comp LocalGaugeFamily.ofRealVec_contDiff
  have hg (z : Cell L) : ContDiff ℝ ∞ (g z) :=
    (realGroupedDelta_analytic β t t' U_int μ γ z).of_le le_top
  have hjet (z : Cell L) : JetEq 4 (f z ∘ E z) (g z ∘ E z) 0 := by
    apply JetEq.precompCLM (E z) _ (hf z) (hg z)
    rw [map_zero]
    exact weakTaylorFamily_realJet β t t' U_int μ γ z
  have hs : JetEq 4 (fun x => ∑ z : Cell L, (f z ∘ E z) x)
      (fun x => ∑ z : Cell L, (g z ∘ E z) x) 0 :=
    JetEq.sum univ (fun z _ => hjet z)
      (fun z _ => (hf z).comp (E z).contDiff)
      (fun z _ => (hg z).comp (E z).contDiff)
  let c : Src (Label L) → Spectral.Op (FockL L) :=
    fun _ => K_diag (L:=L) β t t' U_int μ γ 0
  have hc : JetEq 4 c c 0 := fun _ _ => rfl
  have h := hc.add hs contDiff_const contDiff_const
    (ContDiff.sum fun z _ => (hf z).comp (E z).contDiff)
    (ContDiff.sum fun z _ => (hg z).comp (E z).contDiff)
  have hF : F.H ∘ G = c + (fun x => ∑ z : Cell L, (f z ∘ E z) x) := by
    funext x
    change F.base.HFull + (∑ z : Cell L, F.Δ z (ofRealVec (G x z))) =
      K_diag (L:=L) β t t' U_int μ γ 0 + (∑ z : Cell L, F.Δ z (ofRealVec (G x z)))
    congr 1
    change (weakLocalHam (L:=L) β t t' U_int μ).HFull = _
    rw [weakLocalHam_full, K_diag_zero]
  have hK : K_diag (L:=L) β t t' U_int μ γ =
      c + (fun x => ∑ z : Cell L, (g z ∘ E z) x) := by
    funext x
    exact K_diag_grouped_real β t t' U_int μ γ x
  change JetEq 4 (F.H ∘ G) (K_diag β t t' U_int μ γ) 0
  rw [hF,hK]
  exact h

/-- Exact equality of all physical connected-kernel coordinates after the
four-jet replacement and the linear anchor regrouping. -/
theorem weakKernels_eq_taylor (β t t' U_int μ γ : ℝ) :
    weakKernels L β t t' U_int μ γ =
      kernelsOf (weakTaylorFamily (L:=L) β t t' U_int μ γ).H
        (fun a : Label L => edgeDir a.1 (groupedBasis false a))
        (fun a : Label L => edgeDir a.1 (groupedBasis true a))
        (fun a : Label L => edgeDir a.1 (groupedBasis false a))
        (fun a : Label L => edgeDir a.1 (groupedBasis true a)) 0 := by
  let F := weakTaylorFamily (L:=L) β t t' U_int μ γ
  let G := (groupParamLinear (L:=L)).toContinuousLinearMap
  let d₁ := axisBasis (L:=L) false
  let d₂ := axisBasis (L:=L) true
  have h₁ := kernelsOf_jet_congr (weakTaylorFamily_globalJet (L:=L) β t t' U_int μ γ)
    (F.H_smooth.comp G.contDiff) (K_diag_smooth β t t' U_int μ γ)
    (fun x => F.H_herm (G x)) (K_diag_herm β t t' U_int μ γ) d₁ d₂ d₁ d₂
  have h₂ := kernelsOf_precompCLM G F.H_smooth F.H_herm d₁ d₂ d₁ d₂ 0
  rw [h₂] at h₁
  have hd₁ : G ∘ d₁ = fun a : Label L => edgeDir a.1 (groupedBasis false a) :=
    funext (groupParamLinear_axisBasis false)
  have hd₂ : G ∘ d₂ = fun a : Label L => edgeDir a.1 (groupedBasis true a) :=
    funext (groupParamLinear_axisBasis true)
  rw [hd₁,hd₂,map_zero] at h₁
  exact h₁.symm

#print axioms weakTaylorFamily
#print axioms weakTaylorFamily_realJet
#print axioms weakTaylorFamily_globalJet
#print axioms weakKernels_eq_taylor


/-! Uniform actual weak-source contact constants. The coefficient bound is
chosen using βmax, so these are independent of volume, wave number, γ, μ,
and t′ inside the allowed weak-breaking strip. -/
def weakTaylorJ0 (βmax J U_int : ℝ) : ℝ :=
  360*βmax*(12*J+8*|U_int|)

def weakTaylorB (βmax J : ℝ) : ℝ := 20*βmax*J

def weakTaylorL (βmax J : ℝ) : ℝ := taylor4L 10 (weakTaylorB βmax J)

def weakTaylorAmp (βmax J U_int : ℝ) : ℝ :=
  LocalGaugeFamily.contactAmp 4 5 2 10 (weakTaylorJ0 βmax J U_int) 4
    (weakTaylorL βmax J)

def weakTaylorRate (βmax J U_int : ℝ) : ℝ :=
  LocalGaugeFamily.contactRate 4 5 (weakTaylorJ0 βmax J U_int)
    (weakTaylorL βmax J)

def weakTaylorWeight (L : ℕ) (βmax J U_int : ℝ) : Label L → Label L → ℝ :=
  labelExpWeight L (weakTaylorAmp βmax J U_int) (2 * weakTaylorRate βmax J U_int)

def weakTaylorSchurConst (βmax J U_int : ℝ) : ℝ :=
  augTorusSchurConst (weakTaylorAmp βmax J U_int) (2 * weakTaylorRate βmax J U_int)

/-- Complete microscopic locality family, including volume-independent
real-jet coefficient bounds and the finite support geometry. -/
theorem weakTaylorFamily_uniform {β βmax t t' U_int μ γ J : ℝ}
    (hβ : 0 ≤ β) (hβmax : β ≤ βmax) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ht : |t| ≤ J) (ht' : |t'| ≤ J*γ^4) (hμ : |μ| ≤ J*γ^4) :
    (weakTaylorFamily (L:=L) β t t' U_int μ γ).UniformBound 4 5 2 1
      (weakTaylorJ0 βmax J U_int) 4 (weakTaylorL βmax J) := by
  have hJ : 0 ≤ J := (abs_nonneg t).trans ht
  have hβM : 0 ≤ βmax := hβ.trans hβmax
  have hγ4 : J*γ^4 ≤ J := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (pow_le_one₀ hγ0 hγ1) hJ
  have hB : 0 ≤ weakTaylorB βmax J := by unfold weakTaylorB; positivity
  have hcoef : ∀ e n a,
      ‖taylor4Coefficients (realGroupedDelta (L:=L) β t t' U_int μ γ) e n a‖ ≤
        weakTaylorB βmax J := by
    apply taylor4Coefficients_bound _ hB
    intro e n a
    have hn : 1 ≤ n.val+1 := by omega
    have hn4 : n.val+1 ≤ 4 := by omega
    exact (realGroupedDelta_basis_bound hβ hγ0 hγ1 ht ht' hμ e hn hn4 a).trans (by
      unfold weakTaylorB
      gcongr)
  refine ⟨weakLocalHam_uniform hβ hβmax ht (ht'.trans hγ4) (hμ.trans hγ4),
    torusGraph_polyGrowth L, realGroupSupp_diam, realGroupSupp_card,
    realGroupSupp_deg, taylor4L_pos 10 hB, ?_⟩
  intro e z r hr hr1 hz
  exact taylor4Δ_bound _ e hB (hcoef e) z hr hr1 hz

/-- Actual augmented-label QBP contact and volume-uniform Schur bound.
This is the last microscopic input of the finite-temperature weak-η theorem,
proved from the actual real microscopic source, not assumed as a contract. -/
theorem weakTaylor_contacts_schur {β βmax t t' U_int μ γ J : ℝ}
    (hβ : 0 ≤ β) (hβmax : β ≤ βmax) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ht : |t| ≤ J) (ht' : |t'| ≤ J*γ^4) (hμ : |μ| ≤ J*γ^4) :
    Schur (weakTaylorWeight L βmax J U_int) (weakTaylorSchurConst βmax J U_int) ∧
      (weakKernels L β t t' U_int μ γ).Contacts (weakTaylorWeight L βmax J U_int) := by
  have hJ : 0 ≤ J := (abs_nonneg t).trans ht
  have hβM : 0 ≤ βmax := hβ.trans hβmax
  have hJ0 : 0 ≤ weakTaylorJ0 βmax J U_int := by unfold weakTaylorJ0; positivity
  have hB : 0 ≤ weakTaylorB βmax J := by unfold weakTaylorB; positivity
  have hRate : 0 < weakTaylorRate βmax J U_int :=
    LocalGaugeFamily.contactRate_pos hJ0 (taylor4L_pos 10 hB)
  have hAmp : 0 ≤ weakTaylorAmp βmax J U_int := by
    unfold weakTaylorAmp
    linarith [LocalGaugeFamily.contactAmp_ge_one 4 5 2 10
      (weakTaylorJ0 βmax J U_int) 4 (weakTaylorL βmax J)]
  refine ⟨augTorus_expWeight_schur L hAmp (by positivity), ?_⟩
  let F := weakTaylorFamily (L:=L) β t t' U_int μ γ
  have hF := weakTaylorFamily_uniform (L:=L) (U_int:=U_int) hβ hβmax hγ0 hγ1 ht ht' hμ
  have hc := F.kernels_contacts_pullback hF (fun a : Label L => a.1)
    (groupedBasis_unit false) (groupedBasis_unit true)
    (groupedBasis_unit false) (groupedBasis_unit true)
  have hw : (fun a b : Label L => F.contactWeight 4 5 2 10
      (weakTaylorJ0 βmax J U_int) 4 (weakTaylorL βmax J) a.1 b.1) =
      weakTaylorWeight L βmax J U_int := by
    funext a b
    unfold LocalGaugeFamily.contactWeight edgeWeight weakTaylorWeight
    rw [labelWeight_eq]
    rfl
  rw [hw] at hc
  rw [weakKernels_eq_taylor]
  exact hc

#print axioms weakTaylorFamily_uniform
#print axioms weakTaylor_contacts_schur

end Hubbard.Ward.Weak
