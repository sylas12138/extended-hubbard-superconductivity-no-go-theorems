module
public import NoGo.WardBridgeJet
@[expose] public section
/-! Finite Taylor-jet invariance of the physical QBP kernels. -/
noncomputable section
set_option maxHeartbeats 150000
namespace Hubbard.Ward.TraceJet
open scoped ContDiff Matrix.Norms.L2Operator
open Spectral Matrix NormedSpace

section Generic
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def JetEq (n : ℕ) (F G : X → Y) (x : X) : Prop :=
  ∀ k ≤ n, iteratedFDeriv ℝ k F x = iteratedFDeriv ℝ k G x

theorem JetEq.value {n : ℕ} {F G : X → Y} {x : X} (h : JetEq n F G x) :
    F x = G x := by
  have he := congrArg (fun M : X [×0]→L[ℝ] Y => M (fun _ => 0)) (h 0 (Nat.zero_le n))
  simpa only [iteratedFDeriv_zero_apply] using he

theorem JetEq.mono {n m : ℕ} {F G : X → Y} {x : X}
    (h : JetEq n F G x) (hm : m ≤ n) : JetEq m F G x :=
  fun k hk => h k (hk.trans hm)

theorem JetEq.comp {n : ℕ} {F G : X → Y} {x : X} {g : Y → Z}
    (h : JetEq n F G x) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hg : ContDiffAt ℝ ∞ g (F x)) : JetEq n (g ∘ F) (g ∘ G) x := by
  intro k hk
  have hg' : ContDiffAt ℝ ∞ g (G x) := h.value ▸ hg
  rw [iteratedFDeriv_comp hg hF.contDiffAt (by simp),
      iteratedFDeriv_comp hg' hG.contDiffAt (by simp), h.value]
  unfold FormalMultilinearSeries.taylorComp
  apply Finset.sum_congr rfl
  intro c hc
  unfold FormalMultilinearSeries.compAlongOrderedFinpartition
  congr 1
  funext m
  exact h (c.partSize m) ((c.partSize_le m).trans hk)

theorem JetEq.prod {n : ℕ} {F G : X → Y} {P Q : X → Z} {x : X}
    (h : JetEq n F G x) (hp : JetEq n P Q x)
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) :
    JetEq n (fun y => (F y, P y)) (fun y => (G y, Q y)) x := by
  intro k hk
  rw [iteratedFDeriv_prodMk hF.contDiffAt hP.contDiffAt (by simp),
    iteratedFDeriv_prodMk hG.contDiffAt hQ.contDiffAt (by simp), h k hk, hp k hk]

theorem JetEq.deriv {n : ℕ} {F G : X → Y} {x : X}
    (h : JetEq (n+1) F G x) : JetEq n (fderiv ℝ F) (fderiv ℝ G) x := by
  intro k hk
  have he := h (k+1) (Nat.succ_le_succ hk)
  rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right,
    Function.comp_apply, Function.comp_apply] at he
  exact (continuousMultilinearCurryRightEquiv' ℝ k X Y).symm.injective he

theorem JetEq.delta {n : ℕ} {F G : X → Y} {x : X}
    (h : JetEq (n+1) F G x) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (u : X) :
    JetEq n (δ u F) (δ u G) x := by
  have ha : ContDiff ℝ ∞ (ContinuousLinearMap.apply ℝ Y u) := ContinuousLinearMap.contDiff _
  exact h.deriv.comp (hF.fderiv_right (m := ∞) (by simp))
    (hG.fderiv_right (m := ∞) (by simp)) ha.contDiffAt
end Generic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ι E : Type} [Fintype ι] [DecidableEq ι] [Fintype E]

def phiEval (p : Op ι × Op ι) : Op ι :=
  (syl p.1).inverse (p.2 + p.2)

theorem phiEval_smoothAt {p : Op ι × Op ι} (hs : (syl p.1).IsInvertible) :
    ContDiffAt ℝ ∞ phiEval p := by
  have hs₀ : ContDiff ℝ ∞ (syl (ι := ι)) := ContinuousLinearMap.contDiff _
  have hs' : ContDiff ℝ ∞ (fun q : Op ι × Op ι => syl q.1) := hs₀.comp contDiff_fst
  have hi : ContDiffAt ℝ ∞ (fun q : Op ι × Op ι => (syl q.1).inverse) p := by
    exact hs.contDiffAt_map_inverse.comp p hs'.contDiffAt
  exact hi.clm_apply (contDiff_snd.add contDiff_snd).contDiffAt

theorem JetEq.phi {n : ℕ} {H₁ H₂ : X → Op ι} {x : X}
    (h : JetEq (n+1) H₁ H₂ x) (h₁ : ContDiff ℝ ∞ H₁) (h₂ : ContDiff ℝ ∞ H₂)
    (hh : (H₁ x).IsHermitian) (u : X) :
    JetEq n (phi H₁ u) (phi H₂ u) x := by
  have hr : JetEq (n+1) (rho H₁) (rho H₂) x :=
    h.comp h₁ h₂ (exp_analytic (𝕂 := ℝ) (H₁ x)).contDiffAt
  have hd := hr.delta (smooth_rho h₁) (smooth_rho h₂) u
  have hp := (hr.mono (Nat.le_succ n)).prod hd
    (smooth_rho h₁) (smooth_rho h₂) (smooth (smooth_rho h₁) u) (smooth (smooth_rho h₂) u)
  exact hp.comp ((smooth_rho h₁).prodMk (smooth (smooth_rho h₁) u))
    ((smooth_rho h₂).prodMk (smooth (smooth_rho h₂) u))
    (phiEval_smoothAt (syl_inv hh))

/-- Equal real Hamiltonian four-jets imply exactly equal physical kernels. -/
theorem kernelsOf_jet_congr {H₁ H₂ : X → Op ι} {x : X}
    (h : JetEq 4 H₁ H₂ x) (h₁ : ContDiff ℝ ∞ H₁) (h₂ : ContDiff ℝ ∞ H₂)
    (hh₁ : ∀ y, (H₁ y).IsHermitian) (hh₂ : ∀ y, (H₂ y).IsHermitian)
    (d₁ d₂ d₃ d₄ : E → X) :
    kernelsOf H₁ d₁ d₂ d₃ d₄ x = kernelsOf H₂ d₁ d₂ d₃ d₄ x := by
  have p (u : X) : JetEq 3 (phi H₁ u) (phi H₂ u) x := h.phi h₁ h₂ (hh₁ x) u
  have pd (u v : X) : JetEq 2 (δ v (phi H₁ u)) (δ v (phi H₂ u)) x :=
    (p u).delta (smooth_phi h₁ hh₁ u) (smooth_phi h₂ hh₂ u) v
  have pdd (u v w : X) : JetEq 1 (δ w (δ v (phi H₁ u))) (δ w (δ v (phi H₂ u))) x :=
    (pd u v).delta (smooth (smooth_phi h₁ hh₁ u) v) (smooth (smooth_phi h₂ hh₂ u) v) w
  have pddd (u v w t : X) : JetEq 0 (δ t (δ w (δ v (phi H₁ u)))) (δ t (δ w (δ v (phi H₂ u)))) x :=
    (pdd u v w).delta (smooth (smooth (smooth_phi h₁ hh₁ u) v) w)
      (smooth (smooth (smooth_phi h₂ hh₂ u) v) w) t
  have h0 (u : X) : phi H₁ u x = phi H₂ u x := (p u).value
  have h1 (u v : X) : δ v (phi H₁ u) x = δ v (phi H₂ u) x := (pd u v).value
  have h2 (u v w : X) : δ w (δ v (phi H₁ u)) x = δ w (δ v (phi H₂ u)) x := (pdd u v w).value
  have h3 (u v w t : X) : δ t (δ w (δ v (phi H₁ u))) x = δ t (δ w (δ v (phi H₂ u))) x :=
    (pddd u v w t).value
  simp only [kernelsOf, h0, h1, h2, h3]

#print axioms kernelsOf_jet_congr

end Hubbard.Ward.TraceJet

