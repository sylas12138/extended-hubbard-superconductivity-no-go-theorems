module

public import NoGo.WardBridgeLie
public import NoGo.WeakWard

@[expose] public section

/-!
# Full analytic-algebraic Ward bridge: `WeakWard`, `FourthLower`, and `Torus.Volume`

Connects a physical smooth/analytic Hermitian link-Hamiltonian model
(`GaugeModel`) directly to:
1. `WeakWard.Symmetries`, `SecondTaylor`, `MixedTaylor`, `diagonal_ward`, `ward_pair`.
2. `Links.Response` and `Kernels.Currents` (without pre-diagonalization of `H 1`).
3. `Kernels.Conjugate` and `WardRemainder.Kernels.lower` / `FourthLower`
   given only the §3 locality contract (`LocalityContract`: `Schur w M` + `Contacts w`).
4. `Torus.finite_response`, `Torus.finite_spin`, and (given §7 `ChargeContract`)
   `Torus.Volume`, `Torus.finite_charge`, `Torus.charge_single`, `Torus.charge_iterated`.

Also exports the abstract coupled-family bridge for arbitrary `Fields V E'`
and helper lemmas for edge-sum Hamiltonians (`H U = H₀ + ∑ e, h e (U e)`).
-/

noncomputable section
namespace Hubbard.Ward

open scoped ContDiff Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Spectral TraceJet Geometry Matrix NormedSpace Finset Filter Topology

section UnitaryNorm
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem unitary_norm_le_one (U : unitary (Op ι)) : ‖(U : Op ι)‖ ≤ 1 := by
  have hone : ‖(1 : Op ι)‖ ≤ 1 := by
    by_cases h : Nonempty ι
    · rw [norm_one]
    · have : IsEmpty ι := not_nonempty_iff.mp h
      rw [Subsingleton.elim (1 : Op ι) 0, norm_zero]
      exact zero_le_one
  have h1 : ‖(U : Op ι)‖ * ‖(U : Op ι)‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, U.property.1]
    exact hone
  nlinarith [norm_nonneg (U : Op ι)]

theorem norm_adjointBy_symm_le (U : unitary (Op ι)) (M : Op ι) :
    ‖(adjointBy U).symm M‖ ≤ ‖M‖ := by
  have he : (adjointBy U).symm M = star (U : Op ι) * M * (U : Op ι) := by
    have h1 : adjointBy U (star (U : Op ι) * M * (U : Op ι)) = M := by
      simp only [adjointBy, Unitary.conjStarAlgAut_apply, mul_assoc]
      rw [← mul_assoc (U : Op ι), U.property.2, one_mul, mul_one]
    exact (StarAlgEquiv.symm_apply_eq _).mpr h1.symm
  rw [he]
  have hU := unitary_norm_le_one U
  have hUs : ‖star (U : Op ι)‖ ≤ 1 := by rwa [norm_star]
  calc
    ‖star (U : Op ι) * M * (U : Op ι)‖
        ≤ ‖star (U : Op ι) * M‖ * ‖(U : Op ι)‖ := norm_mul_le _ _
    _ ≤ (‖star (U : Op ι)‖ * ‖M‖) * ‖(U : Op ι)‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * ‖M‖) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hUs (norm_nonneg _)) hU
          (norm_nonneg _) (by positivity)
    _ = ‖M‖ := by ring

theorem norm_adjointBy_le (U : unitary (Op ι)) (M : Op ι) :
    ‖adjointBy U M‖ ≤ ‖M‖ := by
  rw [adjointBy, Unitary.conjStarAlgAut_apply]
  have hU := unitary_norm_le_one U
  have hUs : ‖star (U : Op ι)‖ ≤ 1 := by rwa [norm_star]
  calc
    ‖(U : Op ι) * M * star (U : Op ι)‖
        ≤ ‖(U : Op ι) * M‖ * ‖star (U : Op ι)‖ := norm_mul_le _ _
    _ ≤ (‖(U : Op ι)‖ * ‖M‖) * ‖star (U : Op ι)‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * ‖M‖) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hU (norm_nonneg _)) hUs
          (norm_nonneg _) (by positivity)
    _ = ‖M‖ := by ring

theorem norm_adjointBy_symm (U : unitary (Op ι)) (M : Op ι) :
    ‖(adjointBy U).symm M‖ = ‖M‖ := by
  apply le_antisymm (norm_adjointBy_symm_le U M)
  have h := norm_adjointBy_le U ((adjointBy U).symm M)
  rwa [StarAlgEquiv.apply_symm_apply] at h

/-- Transfer `Kernels.Contacts w` from a smooth Hermitian family `H` in the
physical basis to its fixed unitary pullback `basisPullback U H`. -/
theorem contacts_basisPullback {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type} [Fintype E]
    (U : unitary (Op ι)) {H : X → Op ι} (hd : ContDiff ℝ ∞ H)
    (hH : ∀ y, (H y).IsHermitian) (d₁ d₂ d₃ d₄ : E → X) (x : X)
    {w : E → E → ℝ} (hc : (kernelsOf H d₁ d₂ d₃ d₄ x).Contacts w) :
    (kernelsOf (basisPullback U H) d₁ d₂ d₃ d₄ x).Contacts w := by
  have hphi (z : X) : phi (basisPullback U H) z = fun y => (adjointBy U).symm (phi H z y) :=
    funext (phi_basisPullback U hd hH z)
  have hd1 (z₁ z₂ : X) :
      δ z₂ (phi (basisPullback U H) z₁) = fun y => (adjointBy U).symm (δ z₂ (phi H z₁) y) := by
    funext y; rw [hphi z₁, delta_basisPullback U (smooth_phi hd hH z₁)]
  have hd2 (z₁ z₂ z₃ : X) :
      δ z₃ (δ z₂ (phi (basisPullback U H) z₁)) =
        fun y => (adjointBy U).symm (δ z₃ (δ z₂ (phi H z₁)) y) := by
    funext y; rw [hd1 z₁ z₂, delta_basisPullback U (smooth (smooth_phi hd hH z₁) z₂)]
  have hd3 (z₁ z₂ z₃ z₄ : X) :
      δ z₄ (δ z₃ (δ z₂ (phi (basisPullback U H) z₁))) x =
        (adjointBy U).symm (δ z₄ (δ z₃ (δ z₂ (phi H z₁))) x) := by
    rw [hd2 z₁ z₂ z₃, delta_basisPullback U (smooth (smooth (smooth_phi hd hH z₁) z₂) z₃)]
  have hcmt (A B : Op ι) :
      Cmt ((adjointBy U).symm A) ((adjointBy U).symm B) = (adjointBy U).symm (Cmt A B) := by
    simp only [Cmt, map_sub, map_mul]
  refine
    { all := fun a b c d => by
        dsimp only [kernelsOf]; rw [hd3, norm_adjointBy_symm]; exact hc.all a b c d
      allC := fun c d a b => by
        dsimp only [kernelsOf]; rw [hd1, hphi, hphi, hcmt, hcmt, norm_adjointBy_symm]
        exact hc.allC c d a b
      t₁₂₃ := fun a b c => by
        dsimp only [kernelsOf]; rw [hd2, norm_adjointBy_symm]; exact hc.t₁₂₃ a b c
      t₁₂₄ := fun a b c => by
        dsimp only [kernelsOf]; rw [hd2, norm_adjointBy_symm]; exact hc.t₁₂₄ a b c
      t₁₃₄ := fun a b c => by
        dsimp only [kernelsOf]; rw [hd2, norm_adjointBy_symm]; exact hc.t₁₃₄ a b c
      t₂₃₄ := fun a b c => by
        dsimp only [kernelsOf]; rw [hd2, norm_adjointBy_symm]; exact hc.t₂₃₄ a b c
      t₁₃₄c := fun c d a => by
        dsimp only [kernelsOf]; rw [hphi, hphi, hphi, hcmt, hcmt, norm_adjointBy_symm]
        exact hc.t₁₃₄c c d a
      t₂₃₄c := fun c d b => by
        dsimp only [kernelsOf]; rw [hphi, hphi, hphi, hcmt, hcmt, norm_adjointBy_symm]
        exact hc.t₂₃₄c c d b
      p₁₃ := fun a b => by
        dsimp only [kernelsOf]; rw [hd1, norm_adjointBy_symm]; exact hc.p₁₃ a b
      p₁₄ := fun a b => by
        dsimp only [kernelsOf]; rw [hd1, norm_adjointBy_symm]; exact hc.p₁₄ a b
      p₂₃ := fun a b => by
        dsimp only [kernelsOf]; rw [hd1, norm_adjointBy_symm]; exact hc.p₂₃ a b
      p₂₄ := fun a b => by
        dsimp only [kernelsOf]; rw [hd1, norm_adjointBy_symm]; exact hc.p₂₄ a b
      p₁₃c := fun a c => by
        dsimp only [kernelsOf]; rw [hphi, hphi, hcmt, norm_adjointBy_symm]; exact hc.p₁₃c a c
      p₁₄c := fun a d => by
        dsimp only [kernelsOf]; rw [hphi, hphi, hcmt, norm_adjointBy_symm]; exact hc.p₁₄c a d
      p₂₃c := fun b c => by
        dsimp only [kernelsOf]; rw [hphi, hphi, hcmt, norm_adjointBy_symm]; exact hc.p₂₃c b c
      p₂₄c := fun b d => by
        dsimp only [kernelsOf]; rw [hphi, hphi, hcmt, norm_adjointBy_symm]; exact hc.p₂₄c b d
      e₁₃ := fun a b l => by
        dsimp only [kernelsOf]; rw [hd1, hphi, hcmt, norm_adjointBy_symm]; exact hc.e₁₃ a b l
      e₁₄ := fun a b l => by
        dsimp only [kernelsOf]; rw [hd1, hphi, hcmt, norm_adjointBy_symm]; exact hc.e₁₄ a b l
      e₂₃ := fun a b l => by
        dsimp only [kernelsOf]; rw [hd1, hphi, hcmt, norm_adjointBy_symm]; exact hc.e₂₃ a b l
      e₂₄ := fun a b l => by
        dsimp only [kernelsOf]; rw [hd1, hphi, hcmt, norm_adjointBy_symm]; exact hc.e₂₄ a b l }

end UnitaryNorm

section EdgeSumHelper
variable {E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]

/-- Any edge-local Hamiltonian `H U = H₀ + ∑ e, h e (U e)` automatically has
vanishing cross-edge second derivatives in `Lie E`. -/
theorem edgeSum_cross_zero (H₀ : Op ι) (h : E → M₂ → Op ι)
    (hs : ∀ e, ContDiff ℝ ∞ (h e))
    (dir : E → Lie E) (hsupp : ∀ e e', e' ≠ e → dir e e' = 0)
    {e₁ e₂ : E} (hne : e₁ ≠ e₂) :
    δ (dir e₂) (δ (dir e₁) (fun θ : Lie E => H₀ + ∑ e, h e (linkExp θ e))) 0 = 0 := by
  have hcomp (e : E) : ContDiff ℝ ∞ (fun θ : Lie E => h e (linkExp θ e)) :=
    (hs e).comp ((contDiff_pi.mp (contDiff_linkExp (E := E))) e)
  have hzero_term (e : E) (d : E → Lie E) (hds : ∀ a b, b ≠ a → d a b = 0)
      {a : E} (hnea : e ≠ a) :
      δ (d a) (fun θ : Lie E => h e (linkExp θ e)) = 0 := by
    funext θ
    have hconst : (fun t : ℝ => h e (linkExp (θ + t • d a) e)) = fun _ => h e (linkExp θ e) := by
      funext t
      simp only [linkExp, Pi.add_apply, Pi.smul_apply, hds a e hnea, smul_zero, add_zero]
    have hd1 : HasDerivAt (fun t : ℝ => h e (linkExp (θ + t • d a) e))
        (δ (d a) (fun θ' => h e (linkExp θ' e)) θ) 0 := by
      have hl : HasDerivAt (fun t : ℝ => θ + t • d a) (d a) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (d a)).const_add θ
      simpa [δ] using! ((hcomp e).differentiable (by simp) (θ + (0 : ℝ) • d a)).hasFDerivAt.comp_hasDerivAt 0 hl
    have hd0 : HasDerivAt (fun _ : ℝ => h e (linkExp θ e)) 0 0 := hasDerivAt_const 0 _
    rw [hconst] at hd1
    exact hd1.unique hd0
  have h1 : δ (dir e₁) (fun θ : Lie E => H₀ + ∑ e, h e (linkExp θ e)) =
      δ (dir e₁) (fun θ : Lie E => h e₁ (linkExp θ e₁)) := by
    funext θ
    change δ (dir e₁) ((fun _ => H₀) + fun θ => ∑ e, h e (linkExp θ e)) θ = _
    rw [delta_add (dir e₁) contDiff_const (smooth_finset_sum univ fun e _ => hcomp e),
      Pi.add_apply, delta_const, Pi.zero_apply, zero_add,
      delta_sum_fun univ (dir e₁) (fun e _ => hcomp e) θ,
      Finset.sum_eq_single e₁
        (fun e _ hne' => congrFun (hzero_term e dir hsupp hne') θ)
        (fun h => absurd (mem_univ e₁) h)]
  rw [h1]
  have hconst2 :
      (fun t : ℝ => δ (dir e₁) (fun θ => h e₁ (linkExp θ e₁)) (0 + t • dir e₂)) =
        fun _ => δ (dir e₁) (fun θ => h e₁ (linkExp θ e₁)) 0 := by
    funext t
    have hshift : ∀ s : ℝ, h e₁ (linkExp ((0 + t • dir e₂) + s • dir e₁) e₁) =
        h e₁ (linkExp (0 + s • dir e₁) e₁) := by
      intro s
      simp only [linkExp, Pi.add_apply, Pi.smul_apply, hsupp e₂ e₁ hne, smul_zero, add_zero]
    have hda (θ : Lie E) : HasDerivAt (fun s : ℝ => h e₁ (linkExp (θ + s • dir e₁) e₁))
        (δ (dir e₁) (fun θ' => h e₁ (linkExp θ' e₁)) θ) 0 := by
      have hl : HasDerivAt (fun s : ℝ => θ + s • dir e₁) (dir e₁) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (dir e₁)).const_add θ
      simpa [δ] using! ((hcomp e₁).differentiable (by simp) (θ + (0 : ℝ) • dir e₁)).hasFDerivAt.comp_hasDerivAt 0 hl
    have hd_l := hda (0 + t • dir e₂)
    have hd_r := hda 0
    rw [funext hshift] at hd_l
    exact hd_l.unique hd_r
  have hd2 : HasDerivAt
      (fun t : ℝ => δ (dir e₁) (fun θ => h e₁ (linkExp θ e₁)) (0 + t • dir e₂))
      (δ (dir e₂) (δ (dir e₁) (fun θ => h e₁ (linkExp θ e₁))) 0) 0 := by
    have hl : HasDerivAt (fun t : ℝ => (0 : Lie E) + t • dir e₂) (dir e₂) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (dir e₂)).const_add (0 : Lie E)
    simpa [δ] using! ((TraceJet.smooth (hcomp e₁) (dir e₁)).differentiable (by simp)
      ((0 : Lie E) + (0 : ℝ) • dir e₂)).hasFDerivAt.comp_hasDerivAt 0 hl
  have hd0 : HasDerivAt (fun _ : ℝ => δ (dir e₁) (fun θ => h e₁ (linkExp θ e₁)) 0) 0 0 :=
    hasDerivAt_const 0 _
  rw [hconst2] at hd2
  exact hd2.unique hd0

omit [Fintype E] in
theorem dirX_supp {e e' : E} (hne : e' ≠ e) : dirX e e' = 0 := by
  funext i; simp [dirX, hne]

omit [Fintype E] in
theorem dirY_supp {e e' : E} (hne : e' ≠ e) : dirY e e' = 0 := by
  funext i; simp [dirY, hne]

omit [Fintype E] in
theorem dirZ_supp {e e' : E} (hne : e' ≠ e) : dirZ e e' = 0 := by
  funext i; simp [dirZ, hne]

theorem edgeSum_localX (H₀ : Op ι) (h : E → M₂ → Op ι) (hs : ∀ e, ContDiff ℝ ∞ (h e))
    {e₁ e₂ : E} (hne : e₁ ≠ e₂) :
    δ (dirX e₂) (δ (dirX e₁) (fun θ : Lie E => H₀ + ∑ e, h e (linkExp θ e))) 0 = 0 :=
  edgeSum_cross_zero H₀ h hs dirX (fun _ _ => dirX_supp) hne

theorem edgeSum_localY (H₀ : Op ι) (h : E → M₂ → Op ι) (hs : ∀ e, ContDiff ℝ ∞ (h e))
    {e₁ e₂ : E} (hne : e₁ ≠ e₂) :
    δ (dirY e₂) (δ (dirY e₁) (fun θ : Lie E => H₀ + ∑ e, h e (linkExp θ e))) 0 = 0 :=
  edgeSum_cross_zero H₀ h hs dirY (fun _ _ => dirY_supp) hne

theorem edgeSum_localZ (H₀ : Op ι) (h : E → M₂ → Op ι) (hs : ∀ e, ContDiff ℝ ∞ (h e))
    {e₁ e₂ : E} (hne : e₁ ≠ e₂) :
    δ (dirZ e₂) (δ (dirZ e₁) (fun θ : Lie E => H₀ + ∑ e, h e (linkExp θ e))) 0 = 0 :=
  edgeSum_cross_zero H₀ h hs dirZ (fun _ _ => dirZ_supp) hne

end EdgeSumHelper

section AbstractCoupledBridge

/-- General coupled-family fourth-order bound directly from `WeakWard` inputs,
at an arbitrary Hermitian base point `H x` and for any `Fields V E'`
(covering both `Links.fields` in PR 104 and augmented fields in PR 108). -/
theorem coupled_lower_of_weakWard {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {V E E' I ι : Type} [Fintype E] [Fintype E'] [Fintype I]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {G : Links V E} {D : Fields V E'} {R : Form E} {W : Config E → ℂ}
    {H : X → Op ι} (hd : ContDiff ℝ ∞ H) (hH : ∀ y, (H y).IsHermitian)
    (x : X) (d₁ d₂ : E' → X)
    {w : E' → E' → ℝ} {M K : ℝ}
    (hsym : Geometry.Symmetries W)
    (h2 : Geometry.SecondTaylor W R)
    (h4 : Geometry.MixedTaylor G W
      (fieldFour D (gibbsState (hH x)).toLinearMap (kernelsOf H d₁ d₂ d₁ d₂ x)))
    (hr : ∀ a b, R a b = R b a)
    (hw : Schur w M) (hk : 0 ≤ K)
    (hcon : (kernelsOf H d₁ d₂ d₁ d₂ x).Contacts w)
    (hcur : (kernelsOf H d₁ d₂ d₁ d₂ x).Currents D (gibbsState (hH x)) K)
    (f : I → V → ℂ) :
    -(Kernels.contactCost M K * hs (fun i => D.d (f i))) ≤
      ∑ i, ∑ j, G.paired R (f i) (star (f i)) (star (f j)) (f j) := by
  have hward : G.DiagonalWard R
      (fieldFour D (gibbsState (hH x)).toLinearMap (kernelsOf H d₁ d₂ d₁ d₂ x)) :=
    Geometry.diagonal_ward hsym h2 h4 hr
      (fieldFour_swap13_herm D hd hH x d₁ d₂)
      (fieldFour_swap24_herm D hd hH x d₁ d₂)
  exact coupled_lower hw (gibbsState_one (hH x)) hk hcon
    (kernelsOf_conjugate hd hH d₁ d₂ x) hcur hward f

end AbstractCoupledBridge

section GaugeModelSection
variable {V E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Exact analytic, symmetry, and local second-variation inputs from the Fock /
Hamiltonian layer (PR 104 §2). No locality (§3), Ward identity (§4–5),
response bound, current bound, or reflection (§7) is assumed here. -/
structure GaugeModel (G : Links V E) where
  H : Config E → Op ι
  C : ℝ
  posC : 0 ≤ C
  analytic : AnalyticAt ℝ H 1
  smooth : ContDiff ℝ ∞ (fun θ : Lie E => H (linkExp θ))
  herm : ∀ θ : Lie E, (H (linkExp θ)).IsHermitian
  symZ : ∀ U, trace (NormedSpace.exp (H (rot σz U))) = trace (NormedSpace.exp (H U))
  symOther :
    (∀ U, trace (NormedSpace.exp (H (rot σx U))) = trace (NormedSpace.exp (H U))) ∨
    (∀ U, trace (NormedSpace.exp (H (conjL U))) = trace (NormedSpace.exp (H U)))
  gauge : ∀ (F : V → Fin 3 → ℝ) (U : Config E),
    trace (NormedSpace.exp (H (gaugeExp G F U))) = trace (NormedSpace.exp (H U))
  localX : ∀ e₁ e₂, e₁ ≠ e₂ → δ (dirX e₂) (δ (dirX e₁) (fun θ => H (linkExp θ))) 0 = 0
  localY : ∀ e₁ e₂, e₁ ≠ e₂ → δ (dirY e₂) (δ (dirY e₁) (fun θ => H (linkExp θ))) 0 = 0
  localZ : ∀ e₁ e₂, e₁ ≠ e₂ → δ (dirZ e₂) (δ (dirZ e₁) (fun θ => H (linkExp θ))) 0 = 0
  boundX : ∀ e, ‖δ (dirX e) (δ (dirX e) (fun θ => H (linkExp θ))) 0‖ ≤ C
  boundY : ∀ e, ‖δ (dirY e) (δ (dirY e) (fun θ => H (linkExp θ))) 0‖ ≤ C
  boundZ : ∀ e, ‖δ (dirZ e) (δ (dirZ e) (fun θ => H (linkExp θ))) 0‖ ≤ C

namespace GaugeModel
variable {G : Links V E} (m : GaugeModel (ι := ι) G)

def Hlie : Lie E → Op ι := fun θ => m.H (linkExp θ)

omit [Nonempty ι] in
theorem herm1 : (m.H 1).IsHermitian := by
  simpa only [linkExp_zero] using m.herm 0

def eigU : unitary (Op ι) := m.herm1.eigenvectorUnitary

def eigK : ι → ℝ := m.herm1.eigenvalues

def Hdiag : Lie E → Op ι := basisPullback m.eigU m.Hlie

omit [Nonempty ι] in
theorem smooth_diag : ContDiff ℝ ∞ m.Hdiag :=
  smooth_basisPullback m.eigU m.smooth

omit [Nonempty ι] in
theorem herm_diag : ∀ θ, (m.Hdiag θ).IsHermitian :=
  isHermitian_basisPullback m.eigU m.herm

omit [Nonempty ι] in
theorem diag_zero : m.Hdiag 0 = Spectral.diag m.eigK := by
  have h0 : m.Hlie 0 = m.H 1 := by simp [Hlie, linkExp_zero]
  have hsp : m.Hlie 0 = adjointBy m.eigU (Spectral.diag m.eigK) := by
    rw [h0]; exact m.herm1.spectral_theorem
  exact (StarAlgEquiv.symm_apply_eq _).mpr hsp

omit [Nonempty ι] in
theorem partition_diag : partition m.Hdiag = partition m.Hlie :=
  partition_basisPullback m.eigU m.Hlie

/-- Normalized partition function ratio `W(U) = Tr(exp H(U)) / Tr(exp H(1))`. -/
def W (U : Config E) : ℂ :=
  trace (NormedSpace.exp (m.H U)) / (Z m.eigK : ℂ)

theorem W_one : m.W 1 = 1 := by
  rw [W, trace_exp_hermitian m.herm1]
  have hz : (Z m.eigK : ℂ) ≠ 0 := by exact_mod_cast (Z_pos m.eigK).ne'
  exact div_self hz

omit [Nonempty ι] in
theorem W_linkExp (θ : Lie E) : m.W (linkExp θ) = partition m.Hlie θ / (Z m.eigK : ℂ) := rfl

theorem W_linkExp_diag (θ : Lie E) : m.W (linkExp θ) = partition m.Hdiag θ / (Z m.eigK : ℂ) := by
  rw [W_linkExp, partition_diag]

/-- Physical-basis QBP kernels at `θ = 0` along `(dirX, dirY, dirX, dirY)`. -/
def ker : Kernels E (Op ι) := kernelsOf m.Hlie dirX dirY dirX dirY 0

/-- Eigenbasis QBP kernels at `θ = 0` along `(dirX, dirY, dirX, dirY)`. -/
def kerDiag : Kernels E (Op ι) := kernelsOf m.Hdiag dirX dirY dirX dirY 0

/-- Second-variation bilinear form `R : Form E` along `az`. -/
def R : Form E :=
  Spectral.response m.eigK
    (fun e => δ (dirZ e) m.Hdiag 0)
    (fun e => δ (dirZ e) (δ (dirZ e) m.Hdiag) 0)

/-- Complex 4-linear fourth-variation form `T : Four V` on vertex fields. -/
def T : Four V :=
  fieldFour G.fields (state m.eigK).toLinearMap m.kerDiag

/-- Spin partition function along the `az`-ray `t ↦ zPath h t`. -/
def Zs (h : E → ℂ) (t : ℝ) : ℝ :=
  Spectral.part (fun s => m.Hlie (s • linRe dirZ h)) t

theorem Zs_pos (h : E → ℂ) (t : ℝ) : 0 < m.Zs h t :=
  Spectral.part_pos (m.herm _)

theorem Zs_eq_diag (h : E → ℂ) (t : ℝ) :
    m.Zs h t = Spectral.part (fun s => m.Hdiag (s • linRe dirZ h)) t := by
  unfold Zs Spectral.part
  have h1 := congrFun m.partition_diag (t • linRe dirZ h)
  simp only [partition, rho, Function.comp_apply] at h1
  rw [h1]

omit [Nonempty ι] in
theorem local_diag (dir : E → Lie E)
    (hloc : ∀ e₁ e₂, e₁ ≠ e₂ → δ (dir e₂) (δ (dir e₁) m.Hlie) 0 = 0)
    {e₁ e₂ : E} (hne : e₁ ≠ e₂) :
    δ (dir e₂) (δ (dir e₁) m.Hdiag) 0 = 0 := by
  have hd1 : δ (dir e₁) m.Hdiag = fun θ => (adjointBy m.eigU).symm (δ (dir e₁) m.Hlie θ) :=
    funext fun θ => delta_basisPullback m.eigU (F := m.Hlie) m.smooth (dir e₁) θ
  rw [hd1, delta_basisPullback m.eigU (TraceJet.smooth (F := m.Hlie) m.smooth (dir e₁)),
    hloc e₁ e₂ hne, map_zero]

omit [Nonempty ι] in
theorem bound_diag (dir : E → Lie E)
    (hb : ∀ e, ‖δ (dir e) (δ (dir e) m.Hlie) 0‖ ≤ m.C) (e : E) :
    ‖δ (dir e) (δ (dir e) m.Hdiag) 0‖ ≤ m.C := by
  have hd1 : δ (dir e) m.Hdiag = fun θ => (adjointBy m.eigU).symm (δ (dir e) m.Hlie θ) :=
    funext fun θ => delta_basisPullback m.eigU (F := m.Hlie) m.smooth (dir e) θ
  rw [hd1, delta_basisPullback m.eigU (TraceJet.smooth (F := m.Hlie) m.smooth (dir e)),
    norm_adjointBy_symm]
  exact hb e

omit [Nonempty ι] in
theorem symmetries : Geometry.Symmetries m.W where
  analytic := by
    have he : AnalyticAt ℝ (fun U => NormedSpace.exp (m.H U)) 1 :=
      (exp_analytic (𝕂 := ℝ) (m.H 1)).comp m.analytic
    have ht : AnalyticAt ℝ (fun U => trace (NormedSpace.exp (m.H U))) 1 :=
      ((tr (ι := ι)).analyticAt _).comp he
    have hdiv : AnalyticAt ℝ (fun U => trace (NormedSpace.exp (m.H U)) * (Z m.eigK : ℂ)⁻¹) 1 :=
      ht.mul analyticAt_const
    have hW : m.W = fun U => trace (NormedSpace.exp (m.H U)) * (Z m.eigK : ℂ)⁻¹ :=
      funext fun U => div_eq_mul_inv _ _
    rw [hW]
    exact hdiv
  z := fun U => by simp only [W, m.symZ]
  other := by
    rcases m.symOther with h | h
    · exact Or.inl fun U => by simp only [W, h]
    · exact Or.inr fun U => by simp only [W, h]

theorem zPath_even (h : E → ℂ) (t : ℝ) :
    m.W (zPath h (-t)) = m.W (zPath h t) := by
  rcases m.symmetries.other with hsym | hsym
  · unfold zPath; rw [← rot_σx_ray_z, hsym]
  · unfold zPath; rw [← conjL_ray_z, hsym]

private theorem delta_div_const {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G' : X → ℂ} (hG' : ContDiff ℝ ∞ G') (u : X) (c : ℂ) :
    δ u (fun θ => G' θ / c) = fun θ => δ u G' θ / c := by
  funext θ
  let hmul := ContinuousLinearMap.mul ℝ ℂ
  have hc : HasFDerivAt (fun z : ℂ => z / c) (hmul.flip (c⁻¹)) (G' θ) := by
    have h1 : (fun z : ℂ => z / c) = fun z => hmul.flip (c⁻¹) z := by
      funext z; simp [hmul, div_eq_mul_inv, mul_comm]
    rw [h1]
    exact (hmul.flip (c⁻¹)).hasFDerivAt
  have hcomp := hc.comp θ (hG'.differentiable (by simp) θ).hasFDerivAt
  change fderiv ℝ ((fun z : ℂ => z / c) ∘ G') θ u = _
  rw [hcomp.fderiv]
  simp [hmul, div_eq_mul_inv, δ, mul_comm]

theorem secondTaylor : Geometry.SecondTaylor m.W m.R := by
  intro h hh
  let F : Lie E → ℂ := fun θ => partition m.Hdiag θ / (Z m.eigK : ℂ)
  have hF : ContDiff ℝ ∞ F := (smooth_partition m.smooth_diag).div_const _
  have heven : ∀ t : ℝ, F ((-t) • linRe dirZ h) = F (t • linRe dirZ h) := by
    intro t
    simp only [F, ← m.W_linkExp_diag, linkExp_ray_z]
    exact m.zPath_even h t
  have hlim := second_taylor_along hF (linRe dirZ h) heven
  have h2 : δ (linRe dirZ h) (δ (linRe dirZ h) F) 0 = -m.R h h := by
    rw [show F = fun θ => partition m.Hdiag θ / (Z m.eigK : ℂ) from rfl,
      delta_div_const (smooth_partition m.smooth_diag) (linRe dirZ h),
      delta_div_const (TraceJet.smooth (smooth_partition m.smooth_diag) _) (linRe dirZ h)]
    have hs := second_partition_response m.smooth_diag m.herm_diag m.diag_zero dirZ
      (fun e₁ e₂ hne => m.local_diag dirZ m.localZ hne)
      (fun e => (h e).re) (fun e => (h e).re)
    rw [ofReal_re hh] at hs
    exact hs
  rw [h2] at hlim
  refine hlim.congr' (Eventually.of_forall fun t => ?_)
  simp only [diffRay, F, ← m.W_linkExp_diag, linkExp_ray_z, linkExp_zero, zPath]

theorem mixedTaylor : Geometry.MixedTaylor G m.W m.T := by
  intro f g hf hg
  let F : Lie E → ℂ := fun θ => partition m.Hdiag θ / (Z m.eigK : ℂ)
  have hF : ContDiff ℝ ∞ F := (smooth_partition m.smooth_diag).div_const _
  let u := linRe dirX (G.d f)
  let v := linRe dirY (G.d g)
  have hu : ∀ t : ℝ, F (t • u) = F 0 := by
    intro t
    simp only [F, ← m.W_linkExp_diag, u, pureX_eq_gaugeExp, linkExp_zero, W, m.gauge]
  have hv : ∀ t : ℝ, F (t • v) = F 0 := by
    intro t
    simp only [F, ← m.W_linkExp_diag, v, pureY_eq_gaugeExp, linkExp_zero, W, m.gauge]
  have heven : ∀ t : ℝ, F ((-t) • (u + v)) = F (t • (u + v)) ∧
      F ((-t) • (u - v)) = F (t • (u - v)) := by
    intro t
    constructor
    · simp only [F, ← m.W_linkExp_diag]
      rw [← rot_σz_linkExp_xy, m.symmetries.z]
    · simp only [F, ← m.W_linkExp_diag]
      rw [← rot_σz_linkExp_xy_sub, m.symmetries.z]
  have hlim := mixed_taylor_along hF u v hu hv heven
  have h4 : fourth F u v u v 0 = m.T f g f g := by
    have hF4 : fourth F u v u v 0 = fourth (partition m.Hdiag) u v u v 0 / (Z m.eigK : ℂ) := by
      simp only [fourth, F,
        delta_div_const (smooth_partition m.smooth_diag) u,
        delta_div_const (TraceJet.smooth (smooth_partition m.smooth_diag) u) v,
        delta_div_const (TraceJet.smooth (TraceJet.smooth (smooth_partition m.smooth_diag) u) v) u,
        delta_div_const
          (TraceJet.smooth (TraceJet.smooth (TraceJet.smooth (smooth_partition m.smooth_diag) u) v) u) v]
    have hdf : RealField (G.d f) := by unfold RealField at hf ⊢; rw [← G.d_star, hf]
    have hdg : RealField (G.d g) := by unfold RealField at hg ⊢; rw [← G.d_star, hg]
    rw [hF4]
    exact (edgeFour_real m.smooth_diag m.herm_diag m.diag_zero dirX dirY dirX dirY
      hdf hdg hdf hdg).symm
  rw [h4] at hlim
  refine hlim.congr' (Eventually.of_forall fun t => ?_)
  have hp1 : m.W (planePath G f g t) = F (t • (u + v)) := by
    rw [planePath, loop_eq_gaugeExp]
    simp only [W, m.gauge]
    exact m.W_linkExp_diag (t • (u + v))
  have hp2 : m.W (planePath G f (-g) t) = F (t • (u - v)) := by
    rw [planePath, loop_eq_gaugeExp]
    simp only [W, m.gauge]
    have hdg : G.d (-g) = -G.d g := by funext e; simp [Links.d]; ring
    have heq : linRe dirX (G.d f) + linRe dirY (G.d (-g)) = u - v := by
      funext e i
      simp only [u, v, Pi.add_apply, Pi.sub_apply, linRe, lin_dirX_apply, lin_dirY_apply,
        hdg, Pi.neg_apply, Complex.neg_re]
      fin_cases i <;> simp
    rw [heq]
    exact m.W_linkExp_diag (t • (u - v))
  have h0 : m.W 1 = F 0 := by rw [← linkExp_zero, m.W_linkExp_diag]
  simp only [diffPlane, hp1, hp2, h0]

omit [Nonempty ι] in
theorem R_symm (a b : E → ℂ) : m.R a b = m.R b a :=
  response_symm m.eigK _ _ a b

/-- Complete `DiagonalWard` identity on complex test fields, via `WeakWard.diagonal_ward`. -/
theorem diagonalWard : G.DiagonalWard m.R m.T :=
  Geometry.diagonal_ward m.symmetries m.secondTaylor m.mixedTaylor
    m.R_symm
    (fieldFour_swap13 G.fields m.smooth_diag m.herm_diag m.diag_zero dirX dirY)
    (fieldFour_swap24 G.fields m.smooth_diag m.herm_diag m.diag_zero dirX dirY)

/-- Automatic `G.Response m.R m.C` from gauge invariance and diagonal 2nd-derivative bound. -/
theorem response : G.Response m.R m.C where
  posC := m.posC
  upper := fun h =>
    response_upper m.eigK
      (fun e => isHermitian_delta m.smooth_diag m.herm_diag (dirZ e) 0)
      (m.bound_diag dirZ m.boundZ) h
  gaugeL := by
    refine gauge_forms G m.R m.R_symm ?_
    intro f a hf ha
    have hda : RealField (a + G.d f) := by
      have hdf : RealField (G.d f) := by unfold RealField at hf ⊢; rw [← G.d_star, hf]
      exact ha.plus hdf
    have h1 := m.secondTaylor (a + G.d f) hda
    have h2 := m.secondTaylor a ha
    have hshift : diffRay m.W (a + G.d f) = diffRay m.W a := by
      funext t
      simp only [diffRay, zPath, ray_z_shift_eq_gaugeExp, W, m.gauge]
    rw [hshift] at h1
    have heq := tendsto_nhds_unique h1 h2
    linear_combination -2 * heq
  gaugeR := fun f h => by
    rw [m.R_symm]
    refine gauge_forms G m.R m.R_symm ?_ f h
    intro f' a hf ha
    have hda : RealField (a + G.d f') := by
      have hdf : RealField (G.d f') := by unfold RealField at hf ⊢; rw [← G.d_star, hf]
      exact ha.plus hdf
    have h1 := m.secondTaylor (a + G.d f') hda
    have h2 := m.secondTaylor a ha
    have hshift : diffRay m.W (a + G.d f') = diffRay m.W a := by
      funext t
      simp only [diffRay, zPath, ray_z_shift_eq_gaugeExp, W, m.gauge]
    rw [hshift] at h1
    have heq := tendsto_nhds_unique h1 h2
    linear_combination -2 * heq

/-- Automatic `Kernels.Conjugate` for the eigenbasis QBP kernels. -/
theorem conjugate_diag : m.kerDiag.Conjugate :=
  kernelsOf_conjugate m.smooth_diag m.herm_diag dirX dirY 0

/-- Automatic `Kernels.Currents` for the eigenbasis QBP kernels with constant `√(2 C)`. -/
theorem currents_diag :
    m.kerDiag.Currents G.fields (state m.eigK) (Real.sqrt (2 * m.C)) := by
  have hx : Current G.fields (state m.eigK) (Real.sqrt (2 * m.C))
      (fun e => phi m.Hdiag (dirX e) 0) := by
    refine current_of_gauge G m.smooth_diag m.herm_diag m.diag_zero dirX
      (fun e₁ e₂ hne => m.local_diag dirX m.localX hne)
      (m.bound_diag dirX m.boundX) ?_
    intro f _
    have hconst : ∀ t : ℝ, partition m.Hdiag (t • linRe dirX (G.d f)) = partition m.Hdiag 0 := by
      intro t
      rw [m.partition_diag]
      change trace (NormedSpace.exp (m.H (linkExp (t • linRe dirX (G.d f))))) =
        trace (NormedSpace.exp (m.H (linkExp 0)))
      rw [pureX_eq_gaugeExp, linkExp_zero, m.gauge]
    exact (const_line_derivs (smooth_partition m.smooth_diag) hconst).2.1
  have hy : Current G.fields (state m.eigK) (Real.sqrt (2 * m.C))
      (fun e => phi m.Hdiag (dirY e) 0) := by
    refine current_of_gauge G m.smooth_diag m.herm_diag m.diag_zero dirY
      (fun e₁ e₂ hne => m.local_diag dirY m.localY hne)
      (m.bound_diag dirY m.boundY) ?_
    intro f _
    have hconst : ∀ t : ℝ, partition m.Hdiag (t • linRe dirY (G.d f)) = partition m.Hdiag 0 := by
      intro t
      rw [m.partition_diag]
      change trace (NormedSpace.exp (m.H (linkExp (t • linRe dirY (G.d f))))) =
        trace (NormedSpace.exp (m.H (linkExp 0)))
      rw [pureY_eq_gaugeExp, linkExp_zero, m.gauge]
    exact (const_line_derivs (smooth_partition m.smooth_diag) hconst).2.1
  exact ⟨hx, hy, hx, hy⟩

/-- Exact spin free-energy curvature along any real link probe `h`:
`Curvature (free β (m.Zs h)) (diagR m.R h / β)` (hence `β * spin = diagR m.R h`). -/
theorem spinCurvature (β : ℝ) {h : E → ℂ} (hh : RealField h) :
    Curvature (free β (m.Zs h)) (diagR m.R h / β) := by
  let u := linRe dirZ h
  let A : ℝ → Op ι := fun s => m.Hdiag (s • u)
  let B : ℝ → Op ι := fun s => δ u m.Hdiag (s • u)
  let T0 : Op ι := δ u (δ u m.Hdiag) 0
  have hA (s : ℝ) : HasDerivAt A (B s) s := by
    have hl : HasDerivAt (fun t : ℝ => t • u) u s := by
      simpa using (hasDerivAt_id' s).smul_const u
    exact (m.smooth_diag.differentiable (by simp) (s • u)).hasFDerivAt.comp_hasDerivAt s hl
  have hB : HasDerivAt B T0 0 := by
    have hl : HasDerivAt (fun t : ℝ => t • u) u 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const u
    simpa [T0, zero_smul] using!
      ((TraceJet.smooth m.smooth_diag u).differentiable (by simp) ((0 : ℝ) • u)).hasFDerivAt.comp_hasDerivAt 0 hl
  have hcurv := Spectral.part_curvature β (fun s => m.herm_diag (s • u)) hA hB
  have hZs : m.Zs h = Spectral.part A := funext (m.Zs_eq_diag h)
  rw [hZs]
  have hA0 : A 0 = Spectral.diag m.eigK := by simp [A, m.diag_zero]
  have hpart0 : Spectral.part A 0 = Z m.eigK := by
    rw [Spectral.part, hA0, trace_diag, Complex.ofReal_re]
  have hB0_tr : trace (B 0 * NormedSpace.exp (A 0)) = 0 := by
    have h1 : trace (B 0 * NormedSpace.exp (A 0)) = δ u (partition m.Hdiag) 0 := by
      have hdp := delta_partition_eq m.smooth_diag m.herm_diag u 0
      simpa [A, B, rho, Function.comp_apply] using hdp.symm
    rw [h1]
    have heven : ∀ t : ℝ, partition m.Hdiag ((-t) • u) = partition m.Hdiag (t • u) := by
      intro t
      rw [m.partition_diag]
      have hw := m.zPath_even h t
      rw [W, W] at hw
      have hz : (Z m.eigK : ℂ) ≠ 0 := by exact_mod_cast (Z_pos m.eigK).ne'
      have htr := (div_left_inj₀ hz).mp hw
      simpa [partition, rho, Hlie, zPath, ← linkExp_ray_z] using htr
    have hd0 := even_deriv_zero (smooth_line (smooth_partition m.smooth_diag) u) heven
    have hdl := congrFun (deriv_line (smooth_partition m.smooth_diag) u) 0
    simpa [zero_smul] using hdl.symm.trans hd0
  have hsec : (trace (T0 * NormedSpace.exp (A 0) +
      B 0 * fderiv ℝ NormedSpace.exp (A 0) (B 0))).re / Z m.eigK = -diagR m.R h := by
    have hsp := second_partition_response m.smooth_diag m.herm_diag m.diag_zero dirZ
      (fun e₁ e₂ hne => m.local_diag dirZ m.localZ hne)
      (fun e => (h e).re) (fun e => (h e).re)
    rw [ofReal_re hh] at hsp
    have hsd := second_partition_diag m.smooth_diag m.herm_diag m.diag_zero u u
    have hB0 : B 0 = δ u m.Hdiag 0 := by simp [B]
    have htr : trace (T0 * NormedSpace.exp (A 0) +
        B 0 * fderiv ℝ NormedSpace.exp (A 0) (B 0)) / (Z m.eigK : ℂ) =
        state m.eigK T0 + innerD m.eigK (B 0) (B 0) := by
      rw [hA0, trace_add, add_div, normalized, trace_mul_dexp_diag]
    have hcomb : trace (T0 * NormedSpace.exp (A 0) +
        B 0 * fderiv ℝ NormedSpace.exp (A 0) (B 0)) / (Z m.eigK : ℂ) = -m.R h h := by
      rw [htr, hB0, show T0 = δ u (δ u m.Hdiag) 0 from rfl, ← hsd]
      exact hsp
    have hre := congrArg Complex.re hcomb
    rw [Complex.div_ofReal_re, Complex.neg_re] at hre
    rw [hre, diagR, hh]
  have hZpos : Z m.eigK ≠ 0 := (Z_pos m.eigK).ne'
  have hval :
      -(((trace (T0 * NormedSpace.exp (A 0) + B 0 * fderiv ℝ NormedSpace.exp (A 0) (B 0))).re *
          Spectral.part A 0 -
        (trace (B 0 * NormedSpace.exp (A 0))).re * (trace (B 0 * NormedSpace.exp (A 0))).re) /
        (Spectral.part A 0) ^ 2) / β = diagR m.R h / β := by
    rw [hpart0, hB0_tr, Complex.zero_re, mul_zero, sub_zero]
    have heq : (trace (T0 * NormedSpace.exp (A 0) +
        B 0 * fderiv ℝ NormedSpace.exp (A 0) (B 0))).re * Z m.eigK / (Z m.eigK) ^ 2 =
        (trace (T0 * NormedSpace.exp (A 0) +
        B 0 * fderiv ℝ NormedSpace.exp (A 0) (B 0))).re / Z m.eigK := by
      field_simp
    rw [heq, hsec, neg_neg]
  rwa [hval] at hcurv

end GaugeModel

/-- Exact remaining §3 locality input: a Schur-bounded edge weight `w`
dominating all 16 connected QBP contact kernels of `m.ker` in the physical basis. -/
structure LocalityContract {G : Links V E} (m : GaugeModel (ι := ι) G) where
  w : E → E → ℝ
  M : ℝ
  schur : Schur w M
  contacts : m.ker.Contacts w

/-- Full fourth-order lower bound `FourthLower` from `GaugeModel` + `LocalityContract`. -/
theorem GaugeModel.fourthLower {G : Links V E} (m : GaugeModel (ι := ι) G)
    (loc : LocalityContract m) {I : Type} [Fintype I] (f : I → V → ℂ) :
    FourthLower G m.R (Kernels.contactCost loc.M (Real.sqrt (2 * m.C))) f :=
  fourthLower_of_diagonalWard loc.schur (state_one m.eigK) (Real.sqrt_nonneg _)
    (contacts_basisPullback m.eigU m.smooth m.herm dirX dirY dirX dirY 0 loc.contacts)
    m.conjugate_diag m.currents_diag m.diagonalWard f

/-- Monotonicity of `GaugeModel` in the uniform second-derivative bound `C`. -/
def GaugeModel.withBound {G : Links V E} (m : GaugeModel (ι := ι) G) {C' : ℝ}
    (hC : m.C ≤ C') : GaugeModel (ι := ι) G where
  H := m.H
  C := C'
  posC := m.posC.trans hC
  analytic := m.analytic
  smooth := m.smooth
  herm := m.herm
  symZ := m.symZ
  symOther := m.symOther
  gauge := m.gauge
  localX := m.localX
  localY := m.localY
  localZ := m.localZ
  boundX := fun e => (m.boundX e).trans hC
  boundY := fun e => (m.boundY e).trans hC
  boundZ := fun e => (m.boundZ e).trans hC

/-- Monotonicity of `LocalityContract` in the uniform Schur bound `M`. -/
def LocalityContract.withBound {G : Links V E} {m : GaugeModel (ι := ι) G}
    (loc : LocalityContract m) {M' : ℝ} (hM : loc.M ≤ M') : LocalityContract m where
  w := loc.w
  M := M'
  schur :=
    { nonneg := loc.schur.nonneg.trans hM
      pos := loc.schur.pos
      row := fun x => (loc.schur.row x).trans hM
      col := fun y => (loc.schur.col y).trans hM }
  contacts := loc.contacts

end GaugeModelSection

section TorusBridge
variable {L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem probe_real (n : ℕ) : RealField (Torus.probe L n) := by
  unfold RealField
  funext ⟨z, b⟩
  cases b
  · rw [Pi.star_apply, (Torus.probe_eq n z).1]
    simp only [Complex.star_def, Complex.conj_ofReal]
  · rw [Pi.star_apply, (Torus.probe_eq n z).2]
    simp

/-- Finite-volume logarithmic spin response bound on the `L × L` torus
directly from `GaugeModel` + `LocalityContract`. -/
theorem GaugeModel.finite_response (m : GaugeModel (ι := ι) (Torus.G L))
    (loc : LocalityContract m) (n : ℕ) :
    LogBound (17 * Torus.budget m.C (Kernels.contactCost loc.M (Real.sqrt (2 * m.C))) / 64)
      (finiteCut L n) (diagR m.R (Torus.probe L n)) :=
  Torus.finite_response m.response
    (Kernels.cost_nonneg loc.schur.nonneg (Real.sqrt_nonneg _)) n
    (fun _ => m.fourthLower loc _)

/-- Finite-volume logarithmic spin free-energy curvature bound on the `L × L` torus. -/
theorem GaugeModel.finite_spin (m : GaugeModel (ι := ι) (Torus.G L))
    (loc : LocalityContract m) {β : ℝ} (hb : 0 < β) (n : ℕ) :
    LogBound (Torus.spinConst β m.C (Kernels.contactCost loc.M (Real.sqrt (2 * m.C))))
      (finiteCut L n) (diagR m.R (Torus.probe L n) / β) :=
  Torus.finite_spin m.response
    (Kernels.cost_nonneg loc.schur.nonneg (Real.sqrt_nonneg _)) n
    (fun _ => m.fourthLower loc _) hb (mul_div_cancel₀ _ hb.ne')

/-- Exact remaining §7 reflection/charge comparison input for `Torus.Volume`. -/
structure ChargeContract (m : GaugeModel (ι := ι) (Torus.G L))
    (β : ℝ) (n : ℕ) (r : ℝ) where
  Zc : ℝ → ℝ
  chargePos : ∀ t, 0 < Zc t
  zero : Zc 0 = m.Zs (Torus.probe L n) 0
  reflected : ∀ t, m.Zs (Torus.probe L n) (-2 * t) ^ 2 ≤ Zc t * Zc (-t)
  chargeCurv : Curvature (free β Zc) r

/-- Construct `Torus.Volume` directly from `GaugeModel` + `LocalityContract` + `ChargeContract`. -/
def GaugeModel.volume (m : GaugeModel (ι := ι) (Torus.G L))
    (loc : LocalityContract m) {β r : ℝ} (hb : 0 < β) {n : ℕ}
    (chg : ChargeContract m β n r) :
    Torus.Volume β m.C (Kernels.contactCost loc.M (Real.sqrt (2 * m.C))) L n r where
  response := m.R
  spin := diagR m.R (Torus.probe L n) / β
  Zc := chg.Zc
  Zs := m.Zs (Torus.probe L n)
  chargePos := chg.chargePos
  spinPos := m.Zs_pos (Torus.probe L n)
  zero := chg.zero
  reflected := chg.reflected
  chargeCurv := chg.chargeCurv
  spinCurv := m.spinCurvature β (probe_real (L := L) n)
  second := m.response
  spinEq := mul_div_cancel₀ _ hb.ne'
  fourth := fun _ => m.fourthLower loc _

/-- Finite-volume logarithmic charge stiffness upper bound on the `L × L` torus. -/
theorem GaugeModel.finite_charge (m : GaugeModel (ι := ι) (Torus.G L))
    (loc : LocalityContract m) {β r : ℝ} (hb : 0 < β) {n : ℕ}
    (chg : ChargeContract m β n r) :
    LogBound (4 * Torus.spinConst β m.C (Kernels.contactCost loc.M (Real.sqrt (2 * m.C))))
      (finiteCut L n) r :=
  Torus.finite_charge hb (Kernels.cost_nonneg loc.schur.nonneg (Real.sqrt_nonneg _))
    (m.volume loc hb chg)

/-- Single-limit thermodynamic charge stiffness upper bound (`limsup ≤ 0`)
for any sequence of torus models with volume-uniform constants `C, M`. -/
theorem charge_single_of_models {α : Type*} {l : Filter α} [l.NeBot]
    {β C M : ℝ} (hb : 0 < β) (hC : 0 ≤ C) (hM : 0 ≤ M)
    {size mode : α → ℕ} [∀ i, NeZero (size i)] {a : α → ℝ}
    (hL : Tendsto size l atTop)
    (hn : Tendsto (fun i => (mode i : ℝ) / size i) l (𝓝 0))
    (h : ∀ᶠ i in l, ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nonempty ι)
      (m : GaugeModel (ι := ι) (Torus.G (size i)))
      (loc : LocalityContract m),
      m.C ≤ C ∧ loc.M ≤ M ∧ Nonempty (ChargeContract m β (mode i) (a i))) :
    limsup (fun i => (a i : EReal)) l ≤ 0 := by
  refine Torus.charge_single hb hC
    (Kernels.cost_nonneg hM (Real.sqrt_nonneg (2 * C))) hL hn ?_
  refine h.mono fun i hi => ?_
  rcases hi with ⟨ι, _, _, _, m, loc, hmC, hlocM, ⟨chg⟩⟩
  let m' : GaugeModel (ι := ι) (Torus.G (size i)) := m.withBound hmC
  let loc' : LocalityContract m' :=
    { w := loc.w
      M := M
      schur :=
        { nonneg := loc.schur.nonneg.trans hlocM
          pos := loc.schur.pos
          row := fun x => (loc.schur.row x).trans hlocM
          col := fun y => (loc.schur.col y).trans hlocM }
      contacts := loc.contacts }
  let chg' : ChargeContract m' β (mode i) (a i) :=
    { Zc := chg.Zc
      chargePos := chg.chargePos
      zero := chg.zero
      reflected := chg.reflected
      chargeCurv := chg.chargeCurv }
  exact ⟨m'.volume loc' hb chg'⟩

/-- Iterated thermodynamic limsup (`L → ∞` at fixed `q`, then `q → 0`)
for any family of torus models with volume-uniform constants `C, M`. -/
theorem charge_iterated_of_models {α κ : Type*} {l : Filter α} [l.NeBot]
    {m_f : Filter κ} [m_f.NeBot]
    {β C M : ℝ} (hb : 0 < β) (hC : 0 ≤ C) (hM : 0 ≤ M)
    {size mode : α → κ → ℕ} [∀ i k, NeZero (size i k)] {a : α → κ → ℝ}
    {q : α → ℝ} (hq : Tendsto q l (𝓝 0))
    (hq0 : ∀ᶠ i in l, 0 ≤ q i)
    (hL : ∀ᶠ i in l, Tendsto (size i) m_f atTop)
    (hn : ∀ᶠ i in l, Tendsto (fun k => (mode i k : ℝ) / size i k) m_f (𝓝 (q i)))
    (h : ∀ᶠ i in l, ∀ᶠ k in m_f,
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nonempty ι)
        (m : GaugeModel (ι := ι) (Torus.G (size i k)))
        (loc : LocalityContract m),
        m.C ≤ C ∧ loc.M ≤ M ∧ Nonempty (ChargeContract m β (mode i k) (a i k))) :
    limsup (fun i => limsup (fun k => (a i k : EReal)) m_f) l ≤ 0 := by
  refine Torus.charge_iterated hb hC
    (Kernels.cost_nonneg hM (Real.sqrt_nonneg (2 * C))) hq hq0 hL hn ?_
  refine h.mono fun i hi => hi.mono fun k hk => ?_
  rcases hk with ⟨ι, _, _, _, m, loc, hmC, hlocM, ⟨chg⟩⟩
  let m' : GaugeModel (ι := ι) (Torus.G (size i k)) := m.withBound hmC
  let loc' : LocalityContract m' :=
    { w := loc.w
      M := M
      schur :=
        { nonneg := loc.schur.nonneg.trans hlocM
          pos := loc.schur.pos
          row := fun x => (loc.schur.row x).trans hlocM
          col := fun y => (loc.schur.col y).trans hlocM }
      contacts := loc.contacts }
  let chg' : ChargeContract m' β (mode i k) (a i k) :=
    { Zc := chg.Zc
      chargePos := chg.chargePos
      zero := chg.zero
      reflected := chg.reflected
      chargeCurv := chg.chargeCurv }
  exact ⟨m'.volume loc' hb chg'⟩

end TorusBridge

#print axioms edgeSum_cross_zero
#print axioms coupled_lower_of_weakWard
#print axioms GaugeModel.diagonalWard
#print axioms GaugeModel.response
#print axioms GaugeModel.currents_diag
#print axioms GaugeModel.spinCurvature
#print axioms GaugeModel.fourthLower
#print axioms GaugeModel.finite_spin
#print axioms GaugeModel.finite_charge
#print axioms charge_single_of_models
#print axioms charge_iterated_of_models

end Hubbard.Ward
