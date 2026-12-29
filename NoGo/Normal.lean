module
public import NoGo.Propagation
@[expose] public section
/-! # CAR normal ordering for unbounded *fixed* particle degree

We prove the sandwich lemma by a two-level induction on the algebra of
bilinears in a prescribed ball. The CAR contraction is kept even when
the corresponding site labels coincide for a varying subsequence. -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended
open Matrix Finset SpinBasis
open scoped Topology ComplexOrder
variable {Δ : ℕ} {L : ℕ → Graph Δ} {r : ℕ}
abbrev Singles (L : ℕ → Graph Δ) := Track (fun n => SpinSet (L n))
def Inside (o : Profiles L) (r : ℕ) (i : Profiles L) := ∀ n, Near r (o n) (i n)
def V (i j : Profiles L) : Singles L := fun n => link (i n) (j n)

/-- The number-conserving algebra in a fixed ball. -/
inductive Cluster (o : Profiles L) (r : ℕ) : Singles L → Prop
  | one : Cluster o r (fun _ => 1)
  | link {i j : Profiles L} : Inside o r i → Inside o r j → Cluster o r (V i j)
  | sub {A B} : Cluster o r A → Cluster o r B → Cluster o r (fun n => A n - B n)
  | mul {A B} : Cluster o r A → Cluster o r B → Cluster o r (fun n => A n * B n)
  | scale {A} {c : ℕ → ℂ} {M : ℝ} : Cluster o r A → (∀ n, ‖c n‖ ≤ M) →
      Cluster o r (fun n => c n • A n)

variable {o i j : Profiles L} {A B : Singles L}

lemma Cluster.zero : Cluster o r (fun _ => 0) := by
  simpa only [sub_self] using ((Cluster.one (o:=o) (r:=r)).sub .one)

lemma Cluster.add (ha : Cluster o r A) (hb : Cluster o r B) :
    Cluster o r (fun n => A n + B n) := by
  simpa only [zero_sub, sub_neg_eq_add] using ha.sub (Cluster.zero.sub hb)

lemma Cluster.sum {α : Type} [Fintype α] {f : α → Singles L}
    (h : ∀ i, Cluster o r (f i)) : Cluster o r (fun n => ∑ i, f i n) := by
  classical
  suffices hh : ∀ s : Finset α, Cluster o r (fun n => ∑ i ∈ s, f i n) from hh univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using Cluster.zero (o:=o) (r:=r)
  | @insert a s ha ih => simpa only [sum_insert ha] using (h a).add ih

lemma Cluster.short (ha : Cluster o r A) : ShortPoly L (fun n => dup (A n)) := by
  induction ha with
  | one => simp only [dup_one]; exact .one
  | @link i j hi hj =>
    exact ShortPoly.link i j (r:=r+r) (fun n => (hi n).symm.trans (hj n))
  | sub _ _ h k => simp only [← dup_sub]; exact h.sub k
  | mul _ _ h k => simp only [← dup_mul]; exact h.mul k
  | scale _ hc h => simp only [dup_smul]; exact h.scale hc

def raised (i j : Profiles L) (A : Singles L) : Singles L :=
  fun n => (oneAnn (i n))ᴴ * A n * oneAnn (j n)

def Ready (o : Profiles L) (r : ℕ) (A : Singles L) : Prop :=
  ∀ i j : Profiles L, Inside o r i → Inside o r j → Cluster o r (raised i j A)

lemma Ready.one : Ready o r (fun _ => 1) := by
  intro i j hi hj
  unfold raised; simp only [Matrix.mul_one]
  exact Cluster.link hi hj

lemma Ready.prepend (hb : Ready o r B) (ha : Cluster o r A) :
    Ready o r (fun n => A n * B n) := by
  induction ha generalizing B with
  | one => simpa only [Matrix.one_mul] using hb
  | @link k l hk hl =>
    intro i j hi hj
    let c := fun n => if l n = i n then (1:ℂ) else 0
    have hc (n : ℕ) : ‖c n‖ ≤ 1 := by unfold c; split <;> simp
    have he (n : ℕ) : raised i j (fun n => V k l n * B n) n =
        V k l n * raised i j B n - c n • raised k j B n := by
      have hf : (oneAnn (i n))ᴴ * V k l n = V k l n * (oneAnn (i n))ᴴ -
          c n • (oneAnn (k n))ᴴ := by
        have h := link_cre (k n) (l n) (i n)
        simp only [c, V,ite_smul,one_smul,zero_smul]
        rw [← h,sub_sub_cancel]
      simp only [raised, ← Matrix.mul_assoc,hf,Matrix.sub_mul,Matrix.smul_mul]
    change Cluster o r (fun n => raised i j (fun n => V k l n * B n) n)
    simp only [he]
    exact ((Cluster.link hk hl).mul (hb _ _ hi hj)).sub ((hb _ _ hk hj).scale hc)
  | @sub A D _ _ h k =>
    intro i j hi hj
    unfold raised; simp only [ Matrix.sub_mul, Matrix.mul_sub]
    exact (h hb i j hi hj).sub (k hb i j hi hj)
  | mul _ _ h k =>
    simp only [Matrix.mul_assoc]
    exact h (k hb)
  | scale _ hc h =>
    intro i j hi hj
    unfold raised; simp only [Matrix.smul_mul,Matrix.mul_smul]
    exact (h hb i j hi hj).scale hc

lemma Cluster.ready (ha : Cluster o r A) : Ready o r A := by
  simpa only [Matrix.mul_one] using Ready.one.prepend ha

section Fields
variable {G : Graph Δ}

abbrev Orbital (G : Graph Δ) := Site G → ℂ

structure OnBall (o : Site G) (r : ℕ) (f : Orbital G) : Prop where
  norm : (∑ i, ‖f i‖^2) ≤ 1
  outside : ∀ i, ¬ Near r o i → f i = 0

lemma OnBall.bound {o : Site G} {f : Orbital G} (hf : OnBall o r f) (j : Site G) : ‖f j‖ ≤ 1 := by
  have h := (single_le_sum (f:=fun k => ‖f k‖^2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans hf.norm
  nlinarith only [h,sq_nonneg (‖f j‖-1)]

lemma OnBall.move {o o' : Site G} {f : Orbital G} (hf : OnBall o r f) {s : ℕ}
    (h : Near s o' o) : OnBall o' (s+r) f :=
  ⟨hf.norm,fun i hi => hf.outside i (fun h' => hi (h.trans h'))⟩

def field (f : Orbital G) : Mat (SpinSet G) := ∑ i, f i • oneAnn i

/-- Fixed number of orbital slots, independently of the graph.
    Each occupied slot and each padding slot is inside the same ball. -/
lemma OnBall.expand {o : Site G} {f : Orbital G} (hf : OnBall o r f) :
    ∃ (i : Fin (ballBound Δ r) → Site G) (c : Fin (ballBound Δ r) → ℂ),
      (∀ a, Near r o (i a)) ∧ (∀ a, ‖c a‖ ≤ 1) ∧ field f = ∑ a, c a • oneAnn (i a) := by
  obtain ⟨p,c,hc,hp⟩ := padded o _ (ball_card r o)
  let i := fun a => if p a ∈ ball r o then p a else o
  refine ⟨i,fun a => (c a:ℂ) * f (p a),?_,?_,?_⟩
  · intro a; unfold i; split
    next h => exact mem_ball.mp h
    next => exact Near.refl _ _
  · intro a
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc a)).trans (hf.bound _)
  have he : field f = ∑ j ∈ ball r o, f j • oneAnn j := by
    unfold field
    symm
    refine sum_subset (subset_univ _) ?_
    intro j _ hj
    rw [hf.outside j (mt mem_ball.mpr hj),zero_smul]
  rw [he,hp]
  refine sum_congr rfl ?_
  intro a _
  rw [smul_smul]
  unfold i
  split
  · rfl
  next h => simp only [hf.outside _ (mt mem_ball.mpr h),mul_zero,zero_smul]

def word {p : ℕ} (f : Fin p → Orbital G) : Mat (SpinSet G) :=
  (List.ofFn (fun a => field (f a))).prod

lemma word_zero (f : Fin 0 → Orbital G) : word f = 1 := by simp [word]
lemma word_succ {p : ℕ} (f : Fin (p+1) → Orbital G) :
    word f = field (f 0) * word (fun a : Fin p => f a.succ) := by
  simp only [word,List.ofFn_succ,List.prod_cons]
end Fields

lemma Cluster.packet (ha : Cluster o r A) {f g : ∀ n, Orbital (L n)}
    (hf : ∀ n, OnBall (o n) r (f n)) (hg : ∀ n, OnBall (o n) r (g n)) :
    Cluster o r (fun n => (field (f n))ᴴ * A n * field (g n)) := by
  choose i c hi hc he using fun n => (hf n).expand
  choose j d hj hd he' using fun n => (hg n).expand
  simp only [he,he',conjTranspose_sum,conjTranspose_smul,Matrix.sum_mul,Matrix.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul]
  apply Cluster.sum
  intro a
  apply Cluster.scale (c:=fun n => d n a) (M:=1) _ (fun n => hd n a)
  apply Cluster.sum
  intro b
  exact (ha.ready (fun n => i n b) (fun n => j n a) (fun n => hi n b) (fun n => hj n a)).scale
    (c:=fun n => star (c n b)) (M:=1)
    (fun n => by simpa using hc n b)

lemma Cluster.words (ha : Cluster o r A) {p : ℕ}
    {f g : ∀ n, Fin p → Orbital (L n)}
    (hf : ∀ n a, OnBall (o n) r (f n a)) (hg : ∀ n a, OnBall (o n) r (g n a)) :
    Cluster o r (fun n => (word (f n))ᴴ * A n * word (g n)) := by
  induction p generalizing A with
  | zero => simpa only [word_zero,conjTranspose_one,Matrix.one_mul,Matrix.mul_one] using ha
  | succ p ih =>
    have h := ha.packet (f:=fun n => f n 0) (g:=fun n => g n 0)
      (fun n => hf n 0) (fun n => hg n 0)
    have hv := ih h (f:=fun n a => f n a.succ) (g:=fun n a => g n a.succ)
      (fun n a => hf n a.succ) (fun n a => hg n a.succ)
    simpa only [word_succ,conjTranspose_mul,Matrix.mul_assoc] using hv

/-- In particular each overlap of p-annihilator words supported in a common
ball is in the class accepted by the propagation theorem. -/
theorem word_short {p : ℕ} {f g : ∀ n, Fin p → Orbital (L n)}
    (hf : ∀ n a, OnBall (o n) r (f n a)) (hg : ∀ n a, OnBall (o n) r (g n a)) :
    ShortPoly L (fun n => dup ((word (f n))ᴴ * word (g n))) := by
  have h := Cluster.one.words (f:=f) (g:=g) hf hg
  simpa only [Matrix.mul_one] using h.short

end Hubbard.GraphPair.Reflect.Extended
