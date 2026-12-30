module
public import NoGo.TripletRemoteTest
public import NoGo.TripletProbeSupport
public import NoGo.TripletEffectFilter
@[expose] public section
/-! # Extract one low-energy trial from a buffered anchor window -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound Measurement
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {Δ K B : ℕ} {G : Graph Δ} {ι : Type}

namespace Frame.Separated
variable {F : Frame G K B} {e : ι ↪ Fin K} {X D : Finset (Site G)} {Y : Op G}

theorem measure [Fintype ι] [DecidableEq ι]
    (h : F.Separated e X D Y) (f : ι → ι) (hf : Function.Involutive f)
    (u v : Bool) {g : ℝ} (hi : 0 < Fintype.card ι)
    (hs : (Fintype.card ι : ℝ)*g ≤ ∑ i, dotR F.x ((F.joint e Y f u v i *
      ((iPhase u * iPhase v) • (F.c (e i) * F.c (e (f i))))) F.x)) :
    ∃ E : (ι → Bool) → Op G, (∀ y, EvenAt D (E y)) ∧
      (∀ y, 0 ≤ LinearMap.toMatrix' (E y)) ∧ (∀ y, OpBound (E y) 1) ∧
      (∑ y, povmMass F.x E y) = 1 ∧
      (∀ y, povmVal F.x (F.test e f u v) E y ≤ povmMass F.x E y) ∧
      (∀ y, 0 ≤ povmMass F.x E y) ∧ g ≤ ∑ y, povmVal F.x (F.test e f u v) E y := by
  have hj (i : ι) (a b : State G) :
      dotR a (F.joint e Y f u v i b) = dotR b (F.joint e Y f u v i a) :=
    (dag_adj _ a b).trans (by rw [h.joint_adj f u v i])
  obtain ⟨E,he,_,hb,hp,hm,hc⟩ := exists_povm _ hj (h.joint_bound f u v) (h.joint_comm f u v hf)
  have ht := F.test_at e f u v h.inside
  obtain ⟨h₁,h₂,h₃,h₄⟩ := povm_statistics F.x _ (F.test e f u v) E F.hx
    (fun i => quadrature_symm _ _) (F.test_bound e f u v)
    (fun i j => (ht i).comm (h.joint_at f u v j) h.disjoint) he hp hm hc
  refine ⟨E,fun y => povm_effect_at (h.joint_at f u v) (hc y),he,hb,h₁,h₂,h₃,?_⟩
  rw [h₄,le_div_iff₀ (by exact_mod_cast hi : 0 < (Fintype.card ι : ℝ)),mul_comm]
  simp only [h.joint_score f u v] at hs
  exact hs

end Frame.Separated
#print axioms Frame.Separated.measure
end Hubbard.GraphPair.Reflect.Extended.Triplet
