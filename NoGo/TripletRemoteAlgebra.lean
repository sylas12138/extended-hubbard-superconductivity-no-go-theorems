module
public import NoGo.TripletAxes
@[expose] public section
/-! # Algebra for the joint measurement on the exterior modes -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound Measurement
open scoped ComplexOrder Matrix
variable {Δ K B : ℕ} {G : Graph Δ} {P Q : Op G}

lemma dagger_comm (h : Commute P Q) : Commute (dag P) (dag Q) := by
  have ht := congrArg dag h.eq.symm
  rw [dag_mul,dag_mul] at ht
  exact ht

lemma quad_comm_right (h : Commute P Q) (h' : Commute P (dag Q)) (u : Bool) :
    Commute P (quadrature u Q) := by
  cases u
  · exact (h.add_right h').smul_right _
  · exact (h.sub_right h').smul_right _

lemma quad_comm (h : Commute P Q) (h' : Commute P (dag Q)) (u v : Bool) :
    Commute (quadrature u P) (quadrature v Q) := by
  have hd : Commute (dag P) Q := by simpa only [dag_dag] using dagger_comm h'
  exact (quad_comm_right (quad_comm_right h h' v).symm
    (quad_comm_right hd (dagger_comm h) v).symm u).symm

lemma quad_adjoint (u : Bool) (P : Op G) : dag (quadrature u P) = quadrature u P := by
  apply dag_unique
  intro x y
  rw [← ov_flip]
  exact root_overlap _ (quadrature_symm u P) _ _

lemma quad_minus (u : Bool) (P : Op G) : quadrature u (-P) = -quadrature u P := by
  have h : dag (-P) = -dag P := by
    rw [← neg_one_smul ℂ P,dag_smul,star_neg,star_one,neg_one_smul ℂ (dag P)]
  cases u <;> simp only [quadrature,ite_true,ite_false,Bool.false_eq_true,h] <;> module

lemma op_product_bound (h : OpBound P 1) (k : OpBound Q 1) : OpBound (P*Q) 1 :=
  (h.mul k zero_le_one).mono (le_of_eq (one_mul _))

namespace Frame
variable (F : Frame G K B)
def edge (i j : Fin K) := F.d i * F.d j

lemma d_bound (i : Fin K) : OpBound (F.d i) 1 := by
  have hi : Function.Injective (fun a : Exterior K B F.o => (a.val,F.t)) :=
    fun _ _ h => Subtype.ext (congrArg Prod.fst h)
  apply unit
  apply lower_contract hi
  simp only [norm_star,← col_dot F.Q i,F.hQ,Matrix.one_apply_eq,Complex.one_re,le_refl]

lemma d_anti (i j : Fin K) : F.d i * F.d j = -(F.d j * F.d i) :=
  lower_anti _ _ _ (fun _ => ann_lower_anti _ _ _)

lemma d_anti_dag {i j : Fin K} (h : i ≠ j) :
    F.d i * dag (F.d j) = -(dag (F.d j) * F.d i) := by
  let e (a : Exterior K B F.o) : Mode G := (a.val,F.t)
  have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg Prod.fst h)
  have ht := partner_car he F.Q F.hQ i j
  rw [ite_eq_right h] at ht
  have hd (z : Exterior K B F.o → ℂ) : dag (lower e z) = upper e z :=
    dag_unique (lower_adj _ _)
  unfold d
  rw [hd]
  exact eq_neg_of_add_eq_zero_left ht

lemma c_anti_dag (i j : Fin K) : F.c i * dag (F.d j) = -(dag (F.d j) * F.c i) := by
  let e (a : Exterior K B F.o) : Mode G := (a.val,F.t)
  have hd (z : Exterior K B F.o → ℂ) : dag (lower e z) = upper e z :=
    dag_unique (lower_adj _ _)
  unfold d
  rw [hd]
  exact ann_upper_anti _ e _ (fun a => remote_ne F.s F.t i a)

lemma edge_comm (i j k l : Fin K) : Commute (F.edge i j) (F.edge k l) :=
  (anticommutes_bilinear (F.d_anti i k) (F.d_anti i l)).mul_left
    (anticommutes_bilinear (F.d_anti j k) (F.d_anti j l))

lemma edge_comm_dag {i j k l : Fin K} (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    Commute (F.edge i j) (dag (F.edge k l)) := by
  unfold edge
  rw [dag_mul]
  exact (anticommutes_bilinear (F.d_anti_dag hil) (F.d_anti_dag hik)).mul_left
    (anticommutes_bilinear (F.d_anti_dag hjl) (F.d_anti_dag hjk))

lemma anchor_edge (i j k : Fin K) : Commute (F.A i) (F.edge j k) :=
  (anticommutes_bilinear (F.d_anti i j) (F.d_anti i k)).mul_left
    (anticommutes_bilinear (ann_lower_anti _ _ _) (ann_lower_anti _ _ _))

lemma anchor_dag_edge {i j k : Fin K} (hj : i ≠ j) (hk : i ≠ k) :
    Commute (F.A i) (dag (F.edge j k)) := by
  unfold edge
  rw [dag_mul]
  exact (anticommutes_bilinear (F.d_anti_dag hk) (F.d_anti_dag hj)).mul_left
    (anticommutes_bilinear (F.c_anti_dag i k) (F.c_anti_dag i j))

theorem matching_comm {ι : Type} (e : ι ↪ Fin K) (f : ι → ι)
    (hf : Function.Involutive f) (u : Bool) (i j : ι) :
    Commute (quadrature u (F.edge (e i) (e (f i))))
            (quadrature u (F.edge (e j) (e (f j)))) := by
  by_cases hij : i = j
  · subst j
    exact Commute.refl _
  by_cases h : f i = j
  · subst j
    rw [hf i,edge,edge,F.d_anti (e (f i)) (e i),quad_minus]
    rw [← neg_one_smul ℂ (quadrature _ _)]
    exact (Commute.refl (quadrature u (F.edge (e i) (e (f i))))).smul_right _
  have h' : i ≠ f j := fun he => h (by rw [he,hf j])
  exact quad_comm (F.edge_comm _ _ _ _) (F.edge_comm_dag (e.injective.ne hij)
    (e.injective.ne h') (e.injective.ne h) (e.injective.ne (hf.injective.ne hij))) _ _
end Frame
#print axioms Frame.matching_comm
#print axioms Frame.anchor_dag_edge
end Hubbard.GraphPair.Reflect.Extended.Triplet
