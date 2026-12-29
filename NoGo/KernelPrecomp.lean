module
public import NoGo.WardBridgeJet

@[expose] public section
noncomputable section
namespace Hubbard.Ward.TraceJet
open Spectral Matrix
open scoped ContDiff Matrix.Norms.L2Operator

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Input precomposition, unlike output compression: push the directional
derivative through any continuous linear coordinate map. -/
theorem delta_precompCLM (L : X →L[ℝ] Y) {f : Y → Z}
    (h : ContDiff ℝ ∞ f) (u : X) :
    δ u (f ∘ L) = (δ (L u) f) ∘ L := by
  funext x
  have hd := ((h.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt)
  unfold δ
  rw [hd.fderiv]
  rfl

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [Fintype E]

/-- QBP derivative itself is covariant under linear input reparametrization. -/
theorem phi_precompCLM (L : X →L[ℝ] Y) {H : Y → Op ι}
    (h : ContDiff ℝ ∞ H) (u : X) :
    phi (H ∘ L) u = (phi H (L u)) ∘ L := by
  funext x
  have hr : rho (H ∘ L) = rho H ∘ L := rfl
  unfold phi
  rw [hr, delta_precompCLM L (smooth_rho h) u]
  rfl

theorem kernelsOf_precompCLM (L : X →L[ℝ] Y) {H : Y → Op ι}
    (h : ContDiff ℝ ∞ H) (hh : ∀ y, (H y).IsHermitian)
    (d₁ d₂ d₃ d₄ : E → X) (x : X) :
    kernelsOf (H ∘ L) d₁ d₂ d₃ d₄ x =
      kernelsOf H (L ∘ d₁) (L ∘ d₂) (L ∘ d₃) (L ∘ d₄) (L x) := by
  have hp (u : X) := phi_precompCLM L h u
  have hp1 (u v : X) : δ v (phi (H ∘ L) u) = (δ (L v) (phi H (L u))) ∘ L := by
    rw [hp u, delta_precompCLM L (smooth_phi h hh (L u)) v]
  have hp2 (u v w : X) : δ w (δ v (phi (H ∘ L) u)) =
      (δ (L w) (δ (L v) (phi H (L u)))) ∘ L := by
    rw [hp1 u v, delta_precompCLM L (smooth (smooth_phi h hh (L u)) (L v)) w]
  have hp3 (u v w t : X) : δ t (δ w (δ v (phi (H ∘ L) u))) =
      (δ (L t) (δ (L w) (δ (L v) (phi H (L u))))) ∘ L := by
    rw [hp2 u v w, delta_precompCLM L (smooth (smooth (smooth_phi h hh (L u)) (L v)) (L w)) t]
  have h0 (u : X) : phi (H ∘ L) u x = phi H (L u) (L x) := congrFun (hp u) x
  have h1 (u v : X) : δ v (phi (H ∘ L) u) x = δ (L v) (phi H (L u)) (L x) := congrFun (hp1 u v) x
  have h2 (u v w : X) : δ w (δ v (phi (H ∘ L) u)) x =
      δ (L w) (δ (L v) (phi H (L u))) (L x) := congrFun (hp2 u v w) x
  have h3 (u v w t : X) : δ t (δ w (δ v (phi (H ∘ L) u))) x =
      δ (L t) (δ (L w) (δ (L v) (phi H (L u)))) (L x) := congrFun (hp3 u v w t) x
  simp only [kernelsOf,Function.comp_apply,h0,h1,h2,h3]

#print axioms delta_precompCLM
#print axioms phi_precompCLM
#print axioms kernelsOf_precompCLM
end Hubbard.Ward.TraceJet

