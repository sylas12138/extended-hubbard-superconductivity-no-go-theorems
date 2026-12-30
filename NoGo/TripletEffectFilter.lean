module
public import NoGo.TripletOutcomes
@[expose] public section

/-! # The single remote-effect estimate used by the window selection

No lower bound on the original mass is needed for the filter itself.
The same window width works for all normalized ground vectors, small
tests, and positive contractions supported outside its buffer.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound Measurement
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

def FilterWindow (Δ R m : ℕ) (l u b w α ε : ℝ) (d : ℕ) : Prop :=
  ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x : State G)
    (X : Finset (Site G)) (S F : Op G),
    overlap x x = 1 → AtBottom (phys C.K C.K C.W) x → X.card ≤ m →
    EvenAt X S → EvenAt (univ \ enlarged d X) F →
    (∀ u v, dotR u (S v) = dotR v (S u)) → OpBound S 1 →
    0 ≤ LinearMap.toMatrix' F → OpBound F 1 →
    ∃ Q : Op G, 0 ≤ LinearMap.toMatrix' Q ∧ OpBound Q 1 ∧
      dotR x (Q x) = dotR x (F x) ∧
      OpBound (bracket Q (phys C.K C.K C.W)) (8*ε/α^2) ∧
      OpBound (bracket Q S) (8/α^2) ∧
      dotR (S x) (F x) - 1/α ≤ dotR (S x) (Q x)

end Hubbard.GraphPair.Reflect.Extended.Triplet
