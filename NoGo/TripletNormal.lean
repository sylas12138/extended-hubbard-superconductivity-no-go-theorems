module
public import NoGo.Moment
public import NoGo.TripletWinding
@[expose] public section

/-!
# PR 110 §3. Mixed words in the local number-conserving algebra

All terms contributing to a particular segment have the same sequence of
creation/annihilation signs. Thus one new sandwich closure suffices. We
derive the reverse sandwich from the matrix CAR, including the contraction
on coincident sites. This argument extends the orbitals of `NoGo.Normal`.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Matrix Finset SpinBasis
open scoped Topology ComplexOrder
variable {Δ : ℕ} {L : ℕ → Graph Δ} {r : ℕ}
variable {G : Graph Δ} {o i j : Profiles L} {A B : Singles L}

lemma reverse_base (i j : Site G) :
    oneAnn i * (oneAnn j)ᴴ = (if i = j then (1:ℂ) else 0) • (1 : Mat (SpinSet G)) - link j i := by
  obtain ⟨x,hx⟩ := (transform G).surjective 1
  have h := congrArg (fun T : Op G => transform G (T x))
    (swap_ann_cre (i,0) (j,0))
  rw [eq_sub_iff_add_eq,link]
  by_cases hij : i = j
  · simpa [hij,mul_apply_eq_comp,up_ann,up_cre,hx] using h
  · simpa [hij,mul_apply_eq_comp,up_ann,up_cre,hx] using h

def Lowerable (o : Profiles L) (r : ℕ) (B : Singles L) : Prop :=
  ∀ i j : Profiles L, Inside o r i → Inside o r j →
    Cluster o r (fun n => oneAnn (i n) * B n * (oneAnn (j n))ᴴ)

lemma Lowerable.one : Lowerable o r (fun _ => 1) := by
  intro i j hi hj
  simp only [Matrix.mul_one,reverse_base]
  exact (Cluster.one.scale (M:=1)
    (c:=fun n => if i n = j n then 1 else 0) (fun n => by split <;> simp)).sub (.link hj hi)

lemma Lowerable.prepend (hb : Lowerable o r B) (ha : Cluster o r A) :
    Lowerable o r (fun n => A n * B n) := by
  induction ha generalizing B with
  | one => simpa only [Matrix.one_mul] using hb
  | @link k l hk hl =>
    intro i j hi hj
    let c := fun n => if i n = k n then (1:ℂ) else 0
    have hc (n : ℕ) : ‖c n‖ ≤ 1 := by unfold c; split <;> simp
    have hf (n : ℕ) : oneAnn (i n) * V k l n =
        V k l n * oneAnn (i n) + c n • oneAnn (l n) := by
      simp only [V,c,ite_smul,one_smul,zero_smul]
      rw [← ann_link,add_sub_cancel]
    simp only [← Matrix.mul_assoc,hf,Matrix.add_mul,Matrix.smul_mul]
    simpa only [Matrix.mul_assoc] using
      ((Cluster.link hk hl).mul (hb _ _ hi hj)).add ((hb _ _ hl hj).scale hc)
  | sub _ _ h k =>
    intro i j hi hj
    simp only [Matrix.sub_mul,Matrix.mul_sub]
    exact (h hb i j hi hj).sub (k hb i j hi hj)
  | mul _ _ h k =>
    simp only [Matrix.mul_assoc]
    exact h (k hb)
  | scale _ hc h =>
    intro i j hi hj
    simp only [Matrix.smul_mul,Matrix.mul_smul]
    exact (h hb i j hi hj).scale hc

lemma lowerable (ha : Cluster o r A) : Lowerable o r A := by
  simpa only [Matrix.mul_one] using Lowerable.one.prepend ha

lemma reverse_packet (ha : Cluster o r A) {f g : ∀ n, Orbital (L n)}
    (hf : ∀ n, OnBall (o n) r (f n)) (hg : ∀ n, OnBall (o n) r (g n)) :
    Cluster o r (fun n => field (f n) * A n * (field (g n))ᴴ) := by
  choose i c hi hc he using fun n => (hf n).expand
  choose j d hj hd he' using fun n => (hg n).expand
  simp only [he,he',conjTranspose_sum,conjTranspose_smul,Matrix.sum_mul,Matrix.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul]
  apply Cluster.sum
  intro a
  apply Cluster.scale (c:=fun n => star (d n a)) (M:=1) _ (fun n => by simpa using hd n a)
  apply Cluster.sum
  intro b
  exact (lowerable ha (fun n => i n b) (fun n => j n a) (fun n => hi n b)
    (fun n => hj n a)).scale (M:=1) (c:=fun n => c n b) (fun n => hc n b)

def side {ι : Type} (e : Bool) (M : Mat ι) := if e then Mᴴ else M

lemma packet_side (ha : Cluster o r A) {f g : ∀ n, Orbital (L n)}
    (hf : ∀ n, OnBall (o n) r (f n)) (hg : ∀ n, OnBall (o n) r (g n)) (e : Bool) :
    Cluster o r (fun n => (side e (field (f n)))ᴴ * A n * side e (field (g n))) := by
  cases e
  · exact ha.packet hf hg
  · simpa only [side,ite_true,conjTranspose_conjTranspose] using reverse_packet ha hf hg

variable {p : ℕ}

def mixed (s : Fin p → Bool) (f : Fin p → Orbital G) : Mat (SpinSet G) :=
  (List.ofFn (fun k => side (s k) (field (f k)))).prod

lemma mixed_zero (s : Fin 0 → Bool) (f : Fin 0 → Orbital G) : mixed s f = 1 := by simp [mixed]
lemma mixed_succ (s : Fin (p+1) → Bool) (f : Fin (p+1) → Orbital G) :
    mixed s f = side (s 0) (field (f 0)) *
      mixed (fun a : Fin p => s a.succ) (fun a => f a.succ) := by
  simp only [mixed,List.ofFn_succ,List.prod_cons]

lemma mixed_words (ha : Cluster o r A) (s : Fin p → Bool)
    {f g : ∀ n, Fin p → Orbital (L n)}
    (hf : ∀ n a, OnBall (o n) r (f n a)) (hg : ∀ n a, OnBall (o n) r (g n a)) :
    Cluster o r (fun n => (mixed s (f n))ᴴ * A n * mixed s (g n)) := by
  induction p generalizing A with
  | zero => simpa only [mixed_zero,conjTranspose_one,Matrix.one_mul,Matrix.mul_one] using ha
  | succ p ih =>
    have h := packet_side ha (f:=fun n => f n 0) (g:=fun n => g n 0)
      (fun n => hf n 0) (fun n => hg n 0) (s 0)
    have hv := ih h (fun a => s a.succ) (f:=fun n a => f n a.succ)
      (g:=fun n a => g n a.succ) (fun n a => hf n a.succ) (fun n a => hg n a.succ)
    simpa only [mixed_succ,conjTranspose_mul,Matrix.mul_assoc] using hv

theorem mixed_short (s : Fin p → Bool) {f g : ∀ n, Fin p → Orbital (L n)}
    (hf : ∀ n a, OnBall (o n) r (f n a)) (hg : ∀ n a, OnBall (o n) r (g n a)) :
    ShortPoly L (fun n => dup ((mixed s (f n))ᴴ * mixed s (g n))) := by
  have h := mixed_words .one s (f:=f) (g:=g) hf hg
  simpa only [Matrix.mul_one] using h.short

def mixedOverlap (s : Fin p → Bool) (f g : Fin p → Orbital G) :=
  dup ((mixed s f)ᴴ * mixed s g)

theorem mixed_uniform (Δ R r : ℕ) (s : Fin p → Bool) {t u b w : ℝ} (ht : 0 < t)
    (hb : 0 < b) {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {G : Graph Δ} (C : Couplings G t u b w R) (x z : State G)
      (P Q : Mat (SpinSet G)) (o : Site G) (f g : Fin p → Orbital G),
      G.Bipartite → Canonical (phys C.K C.K C.W) x → overlap z z = 1 →
      deltaE C.K C.W x z ≤ ε → WPolar C.K C.W x z P Q →
      (∀ a, OnBall o r (f a)) → (∀ a, OnBall o r (g a)) →
      tau (blockPlus z P Q) (blockMinus z P Q) (mixedOverlap s f g) (mixedOverlap s f g) ≤ δ := by
  let Good := fun (G : Graph Δ) (A : Mat (Doubling G)) =>
    ∃ (o : Site G) (f g : Fin p → Orbital G), (∀ a, OnBall o r (f a)) ∧
      (∀ a, OnBall o r (g a)) ∧ A = mixedOverlap s f g
  have hshort {L : ℕ → Graph Δ} {A : Blocks L} (h : ∀ n, Good (L n) (A n)) : ShortPoly L A := by
    choose o f g hf hg he using h
    rw [show A = (fun n => mixedOverlap s (f n) (g n)) from funext he]
    exact mixed_short s (o:=o) (f:=f) (g:=g) hf hg
  obtain ⟨ε,hε,hh⟩ := polar_uniform Δ R (u:=u) (w:=w) ht hb Good hshort hd
  exact ⟨ε,hε,fun C x z P Q o f g he hg hz hE hp hf hg' =>
    hh C x z P Q _ he hg hz hE hp ⟨o,f,g,hf,hg',rfl⟩⟩

#print axioms mixed_uniform
end Hubbard.GraphPair.Reflect.Extended.Triplet
