module
public import NoGo.TripletLRBound
@[expose] public section

/-!
# The remote-effect propagation input for unrestricted triplets

For fixed local bounds, cardinality m, observation time T and tolerance δ,
a single graph-independent buffer controls the full interval [-T,T].
The first estimate also gives the tail parameter for the positive-energy
spectral filter. No positivity of the effect, spin transformation, or
particle-sector condition is needed for these two estimates.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset Matrix Hubbard.Ward
open Hubbard.Ward.Locality (heis)
open scoped Matrix.Norms.L2Operator

variable {Δ R m d : ℕ} {G : Graph Δ} {l u b w t T δ : ℝ}
variable {X : Finset (Site G)} {S F : Op G}

theorem lr_immediate (C : Couplings G l u b w R) (hb : 0 < b)
    (hm : X.card ≤ m) (hS : EvenAt X S) (hn : OpBound S 1) :
    ‖Cmt (LinearMap.toMatrix' (phys C.K C.K C.W)) (LinearMap.toMatrix' S)‖ ≤
      m * lrStrength Δ R u w := by
  rw [← LR.interaction_full C hb]
  exact LR.static_bound (LR.physical_bound C) (LR.local_mem hS)
    ((opBound_iff_matrix zero_le_one).mp hn) hm

theorem lr_envelope (C : Couplings G l u b w R) (hb : 0 < b)
    (hm : X.card ≤ m) (hS : EvenAt X S) (hF : EvenAt (univ \ enlarged d X) F)
    (hns : OpBound S 1) (hnf : OpBound F 1) (ht : |t| ≤ T) :
    ‖Cmt (heis (LinearMap.toMatrix' (phys C.K C.K C.W)) t (LinearMap.toMatrix' S))
       (LinearMap.toMatrix' F)‖ ≤
      LR.envelope (R+1+(R+1)) (ballBound Δ (R+1)) m (lrStrength Δ R u w) T *
        Real.exp (-(d:ℝ)) := by
  rw [← LR.interaction_full C hb]
  refine LR.remote_second (LR.physical_bound C) hm ?_ ?_ (LR.local_mem hF) (LR.local_mem hS)
    ((opBound_iff_matrix zero_le_one).mp hnf) ((opBound_iff_matrix zero_le_one).mp hns) ht
  · apply disjoint_left.mpr
    intro x hx hx'
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨x,hx',mem_ball.mpr (Near.refl _ _)⟩)
  · intro x hx y hy
    by_contra! hh
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr
      ⟨y,hy,mem_ball.mpr (LR.dist_near.mp hh.le).symm⟩)

/-- Section 5, in the norm and matrix coordinates used by the time filter.
The far operator is allowed to occupy the entire exterior of the buffer. -/
theorem finite_propagation (Δ R m : ℕ) (T : ℝ) {l u b w δ : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) :
    ∃ d : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R)
      (X : Finset (Site G)) (S F : Op G), X.card ≤ m → EvenAt X S →
      EvenAt (univ \ enlarged d X) F → OpBound S 1 → OpBound F 1 →
      ‖Cmt (LinearMap.toMatrix' (phys C.K C.K C.W)) (LinearMap.toMatrix' S)‖ ≤
        m * lrStrength Δ R u w ∧
      ∀ t : ℝ, |t| ≤ T →
        ‖Cmt (heis (LinearMap.toMatrix' (phys C.K C.K C.W)) t (LinearMap.toMatrix' S))
          (LinearMap.toMatrix' F)‖ ≤ δ := by
  obtain ⟨d,hd⟩ := LR.envelope_small (R+1+(R+1)) (ballBound Δ (R+1)) m
    (lrStrength Δ R u w) T hδ
  refine ⟨d,?_⟩
  intro G C X S F hm hS hF hns hnf
  exact ⟨lr_immediate C hb hm hS hns,fun t ht =>
    (lr_envelope C hb hm hS hF hns hnf ht).trans hd⟩

#print axioms finite_propagation
end Hubbard.GraphPair.Reflect.Extended.Triplet
