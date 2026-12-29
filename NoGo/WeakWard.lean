module
public import NoGo.WeakAxes

@[expose] public section

/-!
# From two real curves to the complex four-linear Ward identity

The mixed coefficient uses the sum of the paths with g and −g. The
pure-axis terms vanish identically and the terms odd in g cancel.
The interface applies both to the spin-symmetric problem and to the
rescaled η-orientation problem.
-/

noncomputable section
namespace Hubbard.Ward.Geometry
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator
variable {E V : Type} [Fintype E]
variable {G : Links V E} {R : Form E} {T : Four V} {W : Config E → ℂ}

def planePath (G : Links V E) (f g : V → ℂ) :=
  loop (leftAxis G f g) (rightAxis G f g)

def zPath (h : E → ℂ) := ray (charge h)

def diffRay (W : Config E → ℂ) (h : E → ℂ) (t : ℝ) :=
  (t^2)⁻¹ • (W (zPath h t) - W 1)

def diffPlane (G : Links V E) (W : Config E → ℂ) (f g : V → ℂ) (t : ℝ) :=
  (t^4)⁻¹ • (W (planePath G f g t) - W 1)

def SecondTaylor (W : Config E → ℂ) (R : Form E) : Prop :=
  ∀ h, RealField h → Tendsto (diffRay W h) (𝓝[≠] 0) (𝓝 (-(R h h)/2))

def MixedTaylor (G : Links V E) (W : Config E → ℂ) (T : Four V) : Prop :=
  ∀ f g, RealField f → RealField g →
    Tendsto (fun t => diffPlane G W f g t + diffPlane G W f (-g) t)
      (𝓝[≠] 0) (𝓝 (T f g f g / 2))

structure Symmetries (W : Config E → ℂ) : Prop where
  analytic : AnalyticAt ℝ W 1
  z : ∀ u, W (rot σz u) = W u
  other : (∀ u, W (rot σx u) = W u) ∨ (∀ u, W (conjL u) = W u)

theorem Symmetries.stationary (h : Symmetries W)
    {p : FormalMultilinearSeries ℝ (Config E) ℂ} (hp : HasFPowerSeriesAt W p 1)
    {u : Config E} (hu : QuaternionicL u) : Stationary p u := by
  rcases h.other with hi | hi
  · exact spin_stationary hp h.z hi hu
  · exact real_stationary hp h.z hi u

theorem Symmetries.plane (h : Symmetries W) (G : Links V E) (h₂ : SecondTaylor W R)
    {f g : V → ℂ} (hf : RealField f) (hg : RealField g) :
    Tendsto (diffPlane G W f g) (𝓝[≠] 0)
      (𝓝 (-(R (G.wedge f g) (G.wedge f g))/2)) := by
  obtain ⟨p,hp⟩ := h.analytic
  have hl := loop_coefficient hp (left_star G f g) (right_star G f g)
    (fun t => h.stationary hp (loop_quaternionic (left_q G f g) (right_q G f g) t))
  rw [lattice_halfComm G hf hg] at hl
  have hr := ray_coefficient hp (charge_star (G.wedge f g))
    (fun t => h.stationary hp (ray_quaternionic (charge_q _) t))
  have he := tendsto_nhds_unique hr (h₂ _ (real_wedge G hf hg))
  rw [he] at hl
  exact hl

theorem Symmetries.diagonal (h : Symmetries W) (h₂ : SecondTaylor W R)
    (h₄ : MixedTaylor G W T) {f g : V → ℂ} (hf : RealField f) (hg : RealField g) :
    T f g f g = -2 * R (G.wedge f g) (G.wedge f g) := by
  have hg' : RealField (-g) := by unfold RealField at *; rw [star_neg,hg]
  have he := tendsto_nhds_unique (h₄ f g hf hg)
    ((h.plane G h₂ hf hg).add (h.plane G h₂ hf hg'))
  have hw : G.wedge f (-g) = - G.wedge f g := by
    funext e
    simp only [Links.wedge,Pi.neg_apply]
    ring
  simp only [hw, map_neg, LinearMap.neg_apply, neg_neg] at he
  linear_combination 2 * he

theorem diagonal_ward (h : Symmetries W) (h₂ : SecondTaylor W R)
    (h₄ : MixedTaylor G W T)
    (hr : ∀ x y, R x y = R y x)
    (h₁₃ : ∀ f g h k, T f g h k = T h g f k)
    (h₂₄ : ∀ f g h k, T f g h k = T f k h g) :
    G.DiagonalWard R T :=
  ⟨hr,h₁₃,h₂₄,fun _ _ hf hg => h.diagonal h₂ h₄ hf hg⟩

theorem ward_pair (h : Symmetries W) (h₂ : SecondTaylor W R)
    (h₄ : MixedTaylor G W T)
    (hr : ∀ x y, R x y = R y x)
    (h₁₃ : ∀ f g h k, T f g h k = T h g f k)
    (h₂₄ : ∀ f g h k, T f g h k = T f k h g)
    (f g u v : V → ℂ) : (T f g u v).re = G.paired R f g u v :=
  (diagonal_ward h h₂ h₄ hr h₁₃ h₂₄).pair f g u v

#print axioms diagonal_ward
#print axioms ward_pair
end Hubbard.Ward.Geometry
