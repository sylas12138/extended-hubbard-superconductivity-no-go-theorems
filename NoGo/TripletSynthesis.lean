module
public import NoGo.TripletBarrier
public import NoGo.Gram
@[expose] public section

/-!
# Uniform sums of local mixed words

A bundle may be indexed by *all* finite volumes, supports, and local
operators satisfying a given predicate. One inductive certificate works
for the entire bundle. Thus a finite sum and every scalar bound below
are uniform in the volume and in the chosen local observable.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset Rotation
variable {Δ p q r R m : ℕ} {G : Graph Δ} {l u b w : ℝ}

structure Bundle (Δ : ℕ) where
  I : Type
  graph : I → Graph Δ
  center : ∀ i, Site (graph i)

namespace Bundle

variable {D : Bundle Δ}
abbrev Ops (D : Bundle Δ) := ∀ i, Op (D.graph i)
abbrev Loc (D : Bundle Δ) (r : ℕ) := ∀ i, {j : Site (D.graph i) // Near r (D.center i) j}
abbrev Orb (D : Bundle Δ) (r : ℕ) := ∀ i, {f : Orbital (D.graph i) // OnBall (D.center i) r f}
abbrev Scalars (D : Bundle Δ) := D.I → ℂ
def Bounded (c : D.Scalars) := ∃ M : ℝ, ∀ i, ‖c i‖ ≤ M
def const (D : Bundle Δ) (c : ℂ) : D.Scalars := fun _ => c

lemma Bounded.const (c : ℂ) : Bounded (D.const c) := ⟨‖c‖,fun _ => le_rfl⟩
lemma Bounded.mul {c d : D.Scalars} (hc : Bounded c) (hd : Bounded d) : Bounded (c*d) := by
  obtain ⟨M,hM⟩ := hc
  obtain ⟨N,hN⟩ := hd
  refine ⟨M*N,?_⟩
  intro i
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul (hM i) (hN i) (norm_nonneg _) ((norm_nonneg _).trans (hM i))

def scale (c : D.Scalars) (A : D.Ops) : D.Ops := fun i => c i • A i
def wordOp (s : Fin p → Bool) (f : Fin p → D.Orb r) : D.Ops :=
  fun i => signedPair s (fun k => (f k i).val)

lemma word_append (s : Fin p → Bool) (t : Fin q → Bool)
    (f : Fin p → D.Orb r) (g : Fin q → D.Orb r) :
    wordOp (Fin.append s t) (Fin.append f g) = wordOp s f * wordOp t g := by
  funext i
  simp only [wordOp,signedPair,List.ofFn_add,Fin.append_left',Fin.append_right,List.prod_append,
    Pi.mul_apply]

lemma excess_append (s : Fin p → Bool) (t : Fin q → Bool) :
    excess (Fin.append s t) = excess s + excess t := by
  simp only [excess,Fin.sum_univ_add,Fin.append_left,Fin.append_right]

/-- Scalars synthesized from mixed, charged singlet products. The integer
counts annihilation *pairs* minus creation pairs. -/
inductive Synth (D : Bundle Δ) (r : ℕ) : ℤ → D.Ops → Prop
  | zero (k : ℤ) : Synth D r k 0
  | term {p : ℕ} (s : Fin p → Bool) (f : Fin p → D.Orb r) {c : D.Scalars}
      (hc : Bounded c) : Synth D r (excess s) (scale c (wordOp s f))
  | add {k : ℤ} {A B : D.Ops} : Synth D r k A → Synth D r k B → Synth D r k (A+B)

variable {k t : ℤ} {A B : D.Ops}

lemma Synth.word (s : Fin p → Bool) (f : Fin p → D.Orb r) :
    Synth D r (excess s) (wordOp s f) := by
  convert Synth.term s f (Bounded.const 1) using 1
  funext i; simp [scale,Bundle.const]

lemma Synth.one : Synth D r 0 1 := by
  convert Synth.word (D:=D) (r:=r) (p:=0) Fin.elim0 Fin.elim0 using 1
  · simp [excess]
  funext i; simp [wordOp,signedPair]

lemma Synth.atom (s : Bool) (f : D.Orb r) :
    Synth D r (weight s) (fun i => adj s (channel (f i).val (f i).val)) := by
  convert Synth.word (D:=D) (r:=r) (p:=1) (fun _ => s) (fun _ => f) using 1
  · simp [excess]
  funext i; simp [wordOp,signedPair,List.ofFn_succ]

lemma Synth.smul (ha : Synth D r k A) {c : D.Scalars} (hc : Bounded c) :
    Synth D r k (scale c A) := by
  induction ha with
  | zero => rw [show scale c 0 = 0 by funext i; simp [scale]]; exact .zero _
  | term s f hd =>
    convert Synth.term s f (hc.mul hd) using 1
    funext i; simp only [scale,smul_smul,Pi.mul_apply]
  | add _ _ h h' =>
    have he (X Y : D.Ops) : scale c (X+Y) = scale c X + scale c Y := by
      funext i; simp only [scale,Pi.add_apply,smul_add]
    rw [he]; exact h.add h'

lemma Synth.const (ha : Synth D r k A) (c : ℂ) : Synth D r k (c • A) :=
  ha.smul (Bounded.const c)

lemma Synth.sub (ha : Synth D r k A) (hb : Synth D r k B) : Synth D r k (A-B) := by
  convert ha.add (hb.const (-1)) using 1
  funext i; simp [sub_eq_add_neg]
  exact (neg_one_smul ℂ (B i)).symm

lemma Synth.sum {J : Type} [Fintype J] {F : J → D.Ops} (h : ∀ j, Synth D r k (F j)) :
    Synth D r k (∑ j, F j) := by
  classical
  suffices ∀ S : Finset J, Synth D r k (∑ j ∈ S, F j) from this univ
  intro S
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero k
  | insert a S ha ih => rw [sum_insert ha]; exact (h _).add ih

lemma Synth.mul (ha : Synth D r k A) (hb : Synth D r t B) : Synth D r (k+t) (A*B) := by
  induction ha with
  | zero => rw [zero_mul]; exact .zero _
  | add _ _ h h' => rw [add_mul]; exact h.add h'
  | term s f hc =>
    induction hb with
    | zero => rw [mul_zero]; exact .zero _
    | add _ _ h h' => rw [mul_add]; exact h.add h'
    | @term n u g d hd =>
      have hh := Synth.term (Fin.append s u) (Fin.append f g) (hc.mul hd)
      rw [excess_append,word_append] at hh
      convert hh using 1
      funext i
      simp only [scale,Pi.mul_apply,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm]

end Bundle

/-- A tag is local auxiliary data, e.g. a normalized, dressed invariant
operator *at that site*. All sites may independently choose their tags. -/
abbrev Tags (Δ : ℕ) := (G : Graph Δ) → Site G → Type

def context (P : Tags Δ) : Bundle Δ where
  I := Σ (G : Graph Δ) (i : Site G), P G i
  graph := fun e => e.1
  center := fun e => e.2.1

def select {P : Tags Δ} (X : (context P).Ops) {G : Graph Δ}
    (v : ∀ i, P G i) (i : Site G) : Op G := X ⟨G,i,v i⟩

def Small (R : ℕ) (l u b w : ℝ) {P : Tags Δ} (X : (context P).Ops) : Prop :=
  ∀ σ : ℝ, 0 < σ → ∃ N : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x z : State G) (i : Site G)
        (v : ∀ i, P G i) {m : ℕ}, N ≤ m → m ≤ G.n → G.Bipartite →
        Canonical (phys C.K C.K C.W) x → overlap z z = 1 → deltaE C.K C.W x z ≤ ε →
        dotR z (lineOp (select X v) m i z) < σ

theorem small_of_synth {P : Tags Δ} {X : (context P).Ops} {k : ℤ} (R : ℕ)
    {l u b w : ℝ} (hl : 0 < l) (hb : 0 < b) (h : Bundle.Synth (context P) r k X)
    (hk : k ≠ 0) : Small R l u b w X := by
  induction h with
  | zero =>
    intro σ hσ
    refine ⟨0,1,zero_lt_one,?_⟩
    intro G C x z i v m _ _ _ _ _ _
    rw [show select (0 : (context P).Ops) v = fun _ => 0 by rfl]
    simpa [lineOp,dotR,overlap] using hσ
  | @add k A B _ _ ha hb' =>
    intro σ hσ
    obtain ⟨N,ε,hε,hA⟩ := ha hk (σ/2) (half_pos hσ)
    obtain ⟨M,δ,hδ,hB⟩ := hb' hk (σ/2) (half_pos hσ)
    refine ⟨max N M,min ε δ,lt_min hε hδ,?_⟩
    intro G C x z i v m hm hG he hg hz hx
    obtain ⟨hN,hM⟩ := max_le_iff.mp hm
    obtain ⟨hε',hδ'⟩ := le_min_iff.mp hx
    have h1 := hA C x z i v hN hG he hg hz hε'
    have h2 := hB C x z i v hM hG he hg hz hδ'
    have heq : lineOp (select (A+B) v) m i = lineOp (select A v) m i + lineOp (select B v) m i := by
      rw [show select (A+B) v = fun j => select A v j + select B v j by rfl]
      simp only [lineOp,sum_add_distrib,smul_add]
    rw [heq,LinearMap.add_apply,dotR_add]
    linarith only [h1,h2]
  | @term p s f c hc =>
    intro σ hσ
    obtain ⟨M,hM⟩ := hc
    let D := max 1 M
    have hD : 0 < D := lt_max_of_lt_left zero_lt_one
    obtain ⟨N,ε,hε,hh⟩ := mixed_small Δ R r s hk (u:=u) (w:=w) hl hb (div_pos hσ hD)
    refine ⟨N,ε,hε,?_⟩
    intro G C x z i v m hm hG he hg hz hx
    let F : Composite G p r :=
      { f := fun j a => (f a ⟨G,j,v j⟩).val
        c := fun j => c ⟨G,j,v j⟩ / (D:ℂ)
        orbit := fun j a => (f a ⟨G,j,v j⟩).property
        weight := fun j => by
          rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hD,div_le_iff₀ hD,one_mul]
          exact (hM _).trans (le_max_right _ _) }
    have heq : select (Bundle.scale c (Bundle.wordOp s f)) v = fun j => (D:ℂ) • multi s F j := by
      funext j
      simp only [select,Bundle.scale,Bundle.wordOp,multi,F,smul_smul]
      rw [mul_div_cancel₀ _ (by exact_mod_cast hD.ne' : (D:ℂ) ≠ 0)]
      rfl
    rw [heq]
    have hid : lineOp (fun j => (D:ℂ) • multi s F j) m i = (D:ℂ) • lineOp (multi s F) m i := by
      rw [lineOp,lineOp,← Finset.smul_sum,smul_comm]
    rw [hid,LinearMap.smul_apply,dotR_rmul,mul_comm]
    exact (lt_div_iff₀ hD).mp (hh C x z i F hm hG he hg hz hx)

#print axioms small_of_synth
end Hubbard.GraphPair.Reflect.Extended.Triplet
