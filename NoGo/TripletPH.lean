module
public import NoGo.TripletNormal
public import NoGo.Support
@[expose] public section

/-!
# PR 110 §3. Physical particle-hole representation of mixed words

There is no reality restriction on the orbitals. Adjoints pass through
the physical transform by duality for the complex trace, with the row
phase included. Products retain their order on the left and reverse it
on the right.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Matrix Finset SpinBasis SpinBound Rotation
open scoped Topology ComplexOrder
variable {Δ p r : ℕ} {G : Graph Δ}
variable {A B : Op G} {L D : Mat (SpinSet G)}

lemma adjusted_surjective : Function.Surjective (adjusted (L := G)) := by
  intro X
  obtain ⟨x,hx⟩ := (transform G).surjective ((rowPhase G)ᴴ * X)
  exact ⟨x,by rw [adjusted_eq,hx,← Matrix.mul_assoc,mul_eq_one_comm.mp (rowPhase_unit G),
    Matrix.one_mul]⟩

lemma trace_ext {Y Z : Mat (SpinSet G)}
    (h : ∀ X, (Xᴴ * Y).trace = (Xᴴ * Z).trace) : Y = Z := by
  apply sub_eq_zero.mp
  rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff,Matrix.mul_sub,trace_sub,h,sub_self]

def Action (A : Op G) (L D : Mat (SpinSet G)) : Prop :=
  ∀ x, adjusted (A x) = L * adjusted x * D

lemma Action.star (ha : Action A L D) : Action (dag A) Lᴴ Dᴴ := by
  intro x
  apply trace_ext
  intro X
  obtain ⟨y,rfl⟩ := adjusted_surjective X
  rw [adjusted_overlap,← dag_ov,← adjusted_overlap,ha y,conjTranspose_mul,conjTranspose_mul,
    Matrix.mul_assoc Dᴴ, trace_mul_comm Dᴴ]
  simp only [Matrix.mul_assoc]

lemma Action.mul {L' D' : Mat (SpinSet G)} (ha : Action A L D) (hb : Action B L' D') :
    Action (A*B) (L*L') (D'*D) := by
  intro x
  rw [mul_apply_eq_comp,ha,hb]
  simp only [Matrix.mul_assoc]

def adj (s : Bool) (A : Op G) := if s then dag A else A

lemma Action.adj (ha : Action A L D) (e : Bool) : Action (adj e A) (side e L) (side e D) := by
  cases e
  · exact ha
  · exact ha.star

lemma side_contract {ι : Type} [Fintype ι] {X : Mat ι} (hx : MatContract X) (e : Bool) :
    MatContract (side e X) := by
  cases e
  · exact hx
  intro Y
  simp only [side,ite_true,conjTranspose_conjTranspose]
  exact ⟨(hx Y).2,(hx Y).1⟩

def signedPair (s : Fin p → Bool) (f : Fin p → Orbital G) : Op G :=
  (List.ofFn (fun k => adj (s k) (channel (f k) (f k)))).prod

def signedRight (s : Fin p → Bool) (f : Fin p → Orbital G) : Mat (SpinSet G) :=
  (List.ofFn (fun k => side (s k) (reflected (f k)))).reverse.prod

def signedTensor (s : Fin p → Bool) (f : Fin p → Orbital G) (j : Indices p) : Op G :=
  (List.ofFn (fun k => adj (s k) (bilinear (f k) (if s k then (j k).swap else j k)))).prod

lemma pair_succ (s : Fin (p+1) → Bool) (f : Fin (p+1) → Orbital G) :
    signedPair s f = adj (s 0) (channel (f 0) (f 0)) *
      signedPair (fun k : Fin p => s k.succ) (fun k => f k.succ) := by
  simp only [signedPair,List.ofFn_succ,List.prod_cons]

lemma right_succ (s : Fin (p+1) → Bool) (f : Fin (p+1) → Orbital G) :
    signedRight s f = signedRight (fun k : Fin p => s k.succ) (fun k => f k.succ) *
      side (s 0) (reflected (f 0)) := by
  simp only [signedRight,List.ofFn_succ,List.reverse_cons,List.prod_append,List.prod_singleton]

lemma tensor_succ (s : Fin (p+1) → Bool) (f : Fin (p+1) → Orbital G) (j : Indices (p+1)) :
    signedTensor s f j =
      adj (s 0) (bilinear (f 0) (if s 0 then (j 0).swap else j 0)) *
      signedTensor (fun k : Fin p => s k.succ) (fun k => f k.succ) (fun k => j k.succ) := by
  simp only [signedTensor,List.ofFn_succ,List.prod_cons]

theorem pair_ph (s : Fin p → Bool) (f : Fin p → Orbital G) :
    Action (signedPair s f) (mixed s f) (signedRight s f) := by
  induction p with
  | zero => intro x; simp [signedPair,mixed,signedRight]
  | succ p ih =>
    rw [pair_succ,mixed_succ,right_succ]
    exact ((Action.adj (channel_ph _ _) _).mul (ih _ _))

lemma tensor_one (s : Bool) (f : Orbital G) :
    Action (adj s (bilinear f (if s then (choice s).swap else choice s)))
      (side s (field f)) (side s (field f))ᴴ := by
  have h : Action (bilinear f (1,0)) (field f) (field f)ᴴ := spinFlip_ph f
  cases s
  · exact h
  · exact h.star

theorem tensor_ph (s : Fin p → Bool) (f : Fin p → Orbital G) :
    Action (signedTensor s f (chosen s)) (mixed s f) (mixed s f)ᴴ := by
  induction p with
  | zero => intro x; simp [signedTensor,mixed]
  | succ p ih =>
    rw [tensor_succ,mixed_succ,conjTranspose_mul]
    exact (tensor_one (s 0) (f 0)).mul (ih _ _)

theorem right_contract (s : Fin p → Bool) (f : Fin p → Orbital G)
    (hf : ∀ a, (∑ i, ‖f a i‖^2) ≤ 1) : MatContract (signedRight s f) := by
  induction p with
  | zero => intro X; simp [signedRight]
  | succ p ih =>
    rw [right_succ]
    refine mul_contract (ih _ _ (fun a => hf a.succ)) (side_contract (matrix_field ?_) _)
    simpa only [norm_mul,SpinBound.checker_norm,mul_one] using hf 0

lemma adj_unit {o : Site G} (ha : LocalUnit o r A) (s : Bool) : LocalUnit o r (adj s A) := by
  cases s
  · exact ha
  · exact ha.star

lemma pair_unit {o : Site G} (s : Fin p → Bool) {f : Fin p → Orbital G}
    (hf : ∀ a, OnBall o r (f a)) : LocalUnit o r (signedPair s f) := by
  induction p with
  | zero => simp only [signedPair,List.ofFn_zero,List.prod_nil]; exact LocalUnit.one
  | succ p ih =>
    rw [pair_succ]
    refine LocalUnit.mul (adj_unit ?_ _) (ih _ (fun a => hf a.succ))
    exact ⟨((hf 0).packet_odd _).join ((hf 0).packet_odd _),
      unit ((packet_contract (hf 0).norm _).mul (packet_contract (hf 0).norm _))⟩

lemma tensor_unit {o : Site G} (s : Fin p → Bool) {f : Fin p → Orbital G}
    (hf : ∀ a, OnBall o r (f a)) (j : Indices p) : LocalUnit o r (signedTensor s f j) := by
  induction p with
  | zero => simp only [signedTensor,List.ofFn_zero,List.prod_nil]; exact LocalUnit.one
  | succ p ih =>
    rw [tensor_succ]
    refine LocalUnit.mul (adj_unit ?_ _) (ih _ (fun a => hf a.succ) _)
    exact ⟨((hf 0).twist_odd _).join ((hf 0).packet_odd _),
      unit (((hf 0).twist_contract _).mul (packet_contract (hf 0).norm _))⟩

#print axioms pair_ph
#print axioms tensor_ph

end Hubbard.GraphPair.Reflect.Extended.Triplet
