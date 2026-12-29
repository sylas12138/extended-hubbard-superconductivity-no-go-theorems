module
public import NoGo.Quadrature
@[expose] public section

/-! # Even CAR observables supported on a finite set

Both conditions are verified for the concrete operators. The first tests
their support against elementary external fields. The second permits use of
any commuting operator as a test. Together they imply that observables on
disjoint sets commute, including their adjoints. -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended
open Finset SpinBound
variable {Δ p r : ℕ} {G : Graph Δ} {A B : Op G} {s t : Finset (Site G)}

def Central (A : Op G) (i : Site G) :=
  ∀ σ : Spin, Commute A (ann (i,σ)) ∧ Commute A (cre (i,σ))

def Tested (s : Finset (Site G)) (A : Op G) :=
  ∀ B : Op G, (∀ i ∈ s, Central B i) → Commute B A

structure OddAt (s : Finset (Site G)) (A : Op G) : Prop where
  away : ∀ i ∉ s, ∀ σ : Spin,
    ann (i,σ) * A = -(A * ann (i,σ)) ∧ cre (i,σ) * A = -(A * cre (i,σ))
  test : Tested s A

structure EvenAt (s : Finset (Site G)) (A : Op G) : Prop where
  away : ∀ i ∉ s, Central A i
  test : Tested s A

lemma OddAt.zero : OddAt s 0 :=
  ⟨fun _ _ _ => by simp,fun _ _ => Commute.zero_right _⟩

lemma OddAt.destroy {i : Site G} (hi : i ∈ s) (σ : Spin) : OddAt s (ann (i,σ)) := by
  refine ⟨?_,fun B h => (h i hi σ).1⟩
  intro j hj τ
  have h : (j,τ) ≠ (i,σ) := fun h => hj (by rw [show j = i from congrArg Prod.fst h]; exact hi)
  exact ⟨ann_ann _ _ h,cre_ann _ _ h⟩

lemma OddAt.create {i : Site G} (hi : i ∈ s) (σ : Spin) : OddAt s (cre (i,σ)) := by
  refine ⟨?_,fun B h => (h i hi σ).2⟩
  intro j hj τ
  have h : (j,τ) ≠ (i,σ) := fun h => hj (by rw [show j = i from congrArg Prod.fst h]; exact hi)
  exact ⟨ann_cre _ _ h,cre_cre _ _ h⟩

lemma OddAt.scale (ha : OddAt s A) (z : ℂ) : OddAt s (z • A) := by
  refine ⟨?_,fun B h => (ha.test B h).smul_right z⟩
  intro j hj τ
  obtain ⟨h,k⟩ := ha.away j hj τ
  simp only [mul_smul_comm,smul_mul_assoc,h,k,smul_neg,and_self]

lemma OddAt.sum {α : Type} [Fintype α] (f : α → Op G) (hf : ∀ i, OddAt s (f i)) :
    OddAt s (∑ i, f i) := by
  refine ⟨?_,fun B h => Commute.sum_right _ _ _ (fun i _ => (hf i).test B h)⟩
  intro j hj τ
  simp only [Finset.mul_sum,Finset.sum_mul,← sum_neg_distrib]
  exact ⟨sum_congr rfl (fun i _ => ((hf i).away j hj τ).1),
    sum_congr rfl (fun i _ => ((hf i).away j hj τ).2)⟩

lemma OddAt.join (ha : OddAt s A) (hb : OddAt s B) : EvenAt s (A*B) := by
  refine ⟨?_,fun D h => (ha.test D h).mul_right (hb.test D h)⟩
  intro j hj τ
  obtain ⟨h,k⟩ := ha.away j hj τ
  obtain ⟨h',k'⟩ := hb.away j hj τ
  exact ⟨(Pseudospin.two_swaps h h').symm,(Pseudospin.two_swaps k k').symm⟩

lemma central_dag {i : Site G} (h : Central A i) : Central (dag A) i := by
  intro σ
  have h1 := congrArg dag (h σ).1.eq
  have h2 := congrArg dag (h σ).2.eq
  rw [dag_mul,dag_mul,dag_ann] at h1
  rw [dag_mul,dag_mul,dag_cre] at h2
  exact ⟨h2.symm,h1.symm⟩

lemma EvenAt.star (ha : EvenAt s A) : EvenAt s (dag A) := by
  refine ⟨fun _ hi => central_dag (ha.away _ hi),?_⟩
  intro B hb
  have h := congrArg dag (ha.test (dag B) (fun i hi => central_dag (hb i hi))).eq
  rw [dag_mul,dag_mul,dag_dag] at h
  exact h.symm

lemma EvenAt.mono (ha : EvenAt s A) (ht : s ⊆ t) : EvenAt t A :=
  ⟨fun i hi => ha.away i (fun h => hi (ht h)),fun D h => ha.test D (fun i hi => h i (ht hi))⟩

lemma EvenAt.one : EvenAt s 1 :=
  ⟨fun _ _ _ => ⟨Commute.one_left _,Commute.one_left _⟩,fun _ _ => Commute.one_right _⟩

lemma EvenAt.zero : EvenAt s 0 :=
  ⟨fun _ _ _ => ⟨Commute.zero_left _,Commute.zero_left _⟩,fun _ _ => Commute.zero_right _⟩

lemma EvenAt.scale (ha : EvenAt s A) (z : ℂ) : EvenAt s (z • A) := by
  refine ⟨?_,fun D h => (ha.test D h).smul_right z⟩
  intro i hi σ
  exact ⟨(ha.away i hi σ).1.smul_left z,(ha.away i hi σ).2.smul_left z⟩

lemma EvenAt.add (ha : EvenAt s A) (hb : EvenAt s B) : EvenAt s (A+B) := by
  refine ⟨?_,fun D h => (ha.test D h).add_right (hb.test D h)⟩
  intro i hi σ
  exact ⟨(ha.away i hi σ).1.add_left (hb.away i hi σ).1,
    (ha.away i hi σ).2.add_left (hb.away i hi σ).2⟩

lemma EvenAt.sub (ha : EvenAt s A) (hb : EvenAt s B) : EvenAt s (A-B) := by
  refine ⟨?_,fun D h => (ha.test D h).sub_right (hb.test D h)⟩
  intro i hi σ
  exact ⟨(ha.away i hi σ).1.sub_left (hb.away i hi σ).1,
    (ha.away i hi σ).2.sub_left (hb.away i hi σ).2⟩

lemma EvenAt.mul (ha : EvenAt s A) (hb : EvenAt s B) : EvenAt s (A*B) := by
  refine ⟨?_,fun D h => (ha.test D h).mul_right (hb.test D h)⟩
  intro i hi σ
  exact ⟨(ha.away i hi σ).1.mul_left (hb.away i hi σ).1,
    (ha.away i hi σ).2.mul_left (hb.away i hi σ).2⟩

lemma EvenAt.sum {α : Type} [Fintype α] {f : α → Op G} (hf : ∀ i, EvenAt s (f i)) :
    EvenAt s (∑ i, f i) :=
  ⟨fun _ hi σ => ⟨Commute.sum_left _ _ _ (fun i _ => ((hf i).away _ hi σ).1),
     Commute.sum_left _ _ _ (fun i _ => ((hf i).away _ hi σ).2)⟩,
    fun D h => Commute.sum_right _ _ _ (fun i _ => (hf i).test D h)⟩

lemma EvenAt.real (ha : EvenAt s A) (q : Bool) : EvenAt s (quadrature q A) := by
  cases q
  · exact (ha.add ha.star).scale _
  · exact (ha.sub ha.star).scale _

lemma EvenAt.comm (ha : EvenAt s A) (hb : EvenAt t B)
    (hd : Disjoint s t) : Commute A B :=
  hb.test A (fun _ hi => ha.away _ (fun hj => disjoint_left.mp hd hj hi))

lemma EvenAt.disjoint {i j : Site G} {a b : ℕ}
    (ha : EvenAt (ball a i) A) (hb : EvenAt (ball b j) B)
    (hd : ¬ Near (a+b) i j) : Commute A B := by
  apply ha.comm hb
  exact disjoint_left.mpr (fun _ hi hj => hd ((mem_ball.mp hi).trans (mem_ball.mp hj).symm))


section Concrete
variable {o : Site G} {f : Orbital G}
lemma OnBall.packet_odd (hf : OnBall o r f) (σ : Spin) : OddAt (ball r o) (packet f σ) := by
  apply OddAt.sum
  intro i
  by_cases hi : i ∈ ball r o
  · exact (OddAt.destroy hi σ).scale _
  rw [hf.outside i (mt mem_ball.mpr hi),zero_smul]
  exact OddAt.zero

lemma OnBall.twist_odd (hf : OnBall o r f) (σ : Spin) : OddAt (ball r o) (twist f σ) := by
  apply OddAt.sum
  intro i
  by_cases hi : i ∈ ball r o
  · exact ((OddAt.create hi σ).scale _).scale _
  rw [hf.outside i (mt mem_ball.mpr hi),star_zero,zero_smul]
  exact OddAt.zero

lemma OnBall.twist_contract (hf : OnBall o r f) (σ : Spin) : Contract (twist f σ) := by
  let g := fun i => f i * (checker i:ℂ)
  have hg : ∑ i, ‖g i‖^2 ≤ 1 := by
    simpa only [g,norm_mul,checker_norm,mul_one] using hf.norm
  have he : twist f σ = upper (fun i => (i,σ)) g := by
    refine sum_congr rfl (fun i _ => ?_)
    rw [smul_smul]
    simp only [g,star_mul,Complex.star_def,Complex.conj_ofReal,mul_comm (checker i:ℂ)]
  rw [he]
  exact upper_contract (fun _ _ h => congrArg Prod.fst h) hg

structure LocalUnit (o : Site G) (r : ℕ) (A : Op G) : Prop where
  loc : EvenAt (ball r o) A
  bnd : OpBound A 1

lemma LocalUnit.one : LocalUnit o r 1 :=
  ⟨EvenAt.one,fun _ => by simp⟩

lemma LocalUnit.mul (ha : LocalUnit o r A) (hb : LocalUnit o r B) : LocalUnit o r (A*B) :=
  ⟨ha.loc.mul hb.loc,(ha.bnd.mul hb.bnd zero_le_one).mono (by norm_num)⟩

lemma LocalUnit.scale (ha : LocalUnit o r A) {z : ℂ} (hz : ‖z‖ ≤ 1) : LocalUnit o r (z • A) :=
  ⟨ha.loc.scale _,(ha.bnd.smul z).mono (by simpa using hz)⟩

lemma LocalUnit.real (ha : LocalUnit o r A) (q : Bool) : LocalUnit o r (quadrature q A) :=
  ⟨ha.loc.real q,quadrature_bound q ha.bnd⟩

lemma LocalUnit.star (ha : LocalUnit o r A) : LocalUnit o r (dag A) :=
  ⟨ha.loc.star,dag_bound ha.bnd zero_le_one⟩

lemma raw_unit {F : Fin p → Orbital G} (hf : ∀ a, OnBall o r (F a)) (j : Indices p) :
    LocalUnit o r (raw F j) := by
  induction p with
  | zero => simp only [raw,List.ofFn_zero,List.prod_nil]; exact LocalUnit.one
  | succ p ih =>
    rw [raw_succ]
    refine LocalUnit.mul ?_ (ih (fun a => hf a.succ) _)
    exact ⟨((hf 0).twist_odd _).join ((hf 0).packet_odd _),
      unit (((hf 0).twist_contract _).mul (packet_contract (hf 0).norm _))⟩

lemma signal_unit {F : Fin p → Orbital G} (hf : ∀ a, OnBall o r (F a)) :
    LocalUnit o r (signal F) := by
  induction p with
  | zero => simp only [signal,channelWord,List.ofFn_zero,List.prod_nil]; exact LocalUnit.one
  | succ p ih =>
    unfold signal
    rw [channelWord_succ]
    refine LocalUnit.mul ?_ (ih (fun a => hf a.succ))
    exact ⟨((hf 0).packet_odd _).join ((hf 0).packet_odd _),
      unit ((packet_contract (hf 0).norm _).mul (packet_contract (hf 0).norm _))⟩

end Concrete
end Hubbard.GraphPair.Reflect.Extended
