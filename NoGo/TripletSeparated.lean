module
public import NoGo.TripletRemoteAlgebra
public import NoGo.TripletProbeBase
@[expose] public section
/-! # Buffered anchor windows -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound Measurement
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {Δ K B : ℕ} {G : Graph Δ} {ι : Type}
namespace Frame
variable (F : Frame G K B) (e : ι ↪ Fin K) (X D : Finset (Site G)) (Y : Op G)
structure Separated : Prop where
  disjoint : Disjoint X D
  inside : ∀ i, lineSite F.o (e i) ∈ X
  remote : ∀ j : Exterior K B F.o, j.val ∈ D
  support : EvenAt D Y
  small : OpBound Y 1
  comm : ∀ i j, Commute Y (F.edge (e i) (e j))
  adj : ∀ i j, Commute Y (dag (F.edge (e i) (e j)))

def joint (f : ι → ι) (u v : Bool) (i : ι) : Op G :=
  quadrature u (-dag (Y*Y)) * quadrature v (F.edge (e i) (e (f i)))

lemma d_odd (h : ∀ j : Exterior K B F.o, j.val ∈ D) (i : Fin K) : OddAt D (F.d i) :=
  OddAt.sum _ fun j => (OddAt.destroy (h j) F.t).scale _

end Frame
end Hubbard.GraphPair.Reflect.Extended.Triplet
