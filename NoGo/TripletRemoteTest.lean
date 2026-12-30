module
public import NoGo.TripletSeparated
@[expose] public section
/-! # Joint exterior tests on disjoint directed matching edges -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound Measurement
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {Δ K B : ℕ} {G : Graph Δ} {ι : Type}

namespace Frame.Separated
variable {F : Frame G K B} {e : ι ↪ Fin K} {X D : Finset (Site G)} {Y : Op G}
variable (h : F.Separated e X D Y) (f : ι → ι) (u v : Bool)
include h

lemma inner_support (i : ι) :
    EvenAt X ((iPhase u * iPhase v) • (F.c (e i) * F.c (e (f i)))) :=
  ((OddAt.destroy (h.inside i) F.s).join (OddAt.destroy (h.inside (f i)) F.s)).scale _

lemma joint_at (i : ι) : EvenAt D (F.joint e Y f u v i) := by
  unfold joint
  rw [← neg_one_smul ℂ (dag _)]
  exact (((h.support.mul h.support).star.scale _).real _).mul
    (((F.d_odd D h.remote _).join (F.d_odd D h.remote _)).real _)

lemma joint_bound (i : ι) : OpBound (F.joint e Y f u v i) 1 := by
  unfold joint
  refine op_product_bound (quadrature_bound _ ?_)
    (quadrature_bound _ (op_product_bound (F.d_bound _) (F.d_bound _)))
  rw [← neg_one_smul ℂ (dag _)]
  simpa only [norm_neg,norm_one,one_mul] using (dag_bound (op_product_bound h.small h.small) zero_le_one).smul (-1 : ℂ)

lemma base_edge (i : ι) :
    Commute (quadrature u (-dag (Y*Y))) (quadrature v (F.edge (e i) (e (f i)))) := by
  rw [← neg_one_smul ℂ (dag _)]
  apply quad_comm
  · have hc := h.adj i (f i)
    have hc' := dagger_comm (hc.mul_left hc)
    rw [dag_dag] at hc'
    exact hc'.smul_left _
  · have hc := h.comm i (f i)
    exact (dagger_comm (hc.mul_left hc)).smul_left _

lemma joint_adj (i : ι) : dag (F.joint e Y f u v i) = F.joint e Y f u v i := by
  rw [joint,dag_mul,quad_adjoint,quad_adjoint,(h.base_edge f u v i).eq]

lemma joint_comm (hf : Function.Involutive f) (i j : ι) :
    Commute (F.joint e Y f u v i) (F.joint e Y f u v j) :=
  ((Commute.refl (quadrature u (-dag (Y*Y)))).mul_right (h.base_edge f u v j)).mul_left
    ((h.base_edge f u v i).symm.mul_right (F.matching_comm e f hf v i j))

lemma joint_score (i : ι) :
    dotR F.x ((F.joint e Y f u v i *
      ((iPhase u * iPhase v) • (F.c (e i) * F.c (e (f i))))) F.x) =
    dotR F.x ((F.joint e Y f u v i * F.test e f u v i) F.x) :=
  axes_real _ _ _ (h.joint_adj f u v i)
    ((h.joint_at f u v i).comm (h.inner_support f u v i).star h.disjoint.symm)

end Frame.Separated
#print axioms Frame.Separated.joint_comm
#print axioms Frame.Separated.joint_score
end Hubbard.GraphPair.Reflect.Extended.Triplet
