module
public import NoGo.Local
@[expose] public section
/-!
# Support bookkeeping for a sequence of arbitrary bounded-degree graphs

A local polynomial commutes with all but uniformly many number operators.
Consequently only uniformly many pairs contribute to the weighted interaction
in the defect of a sandwich map, even if its two local factors are very far apart.
-/

noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended
open Matrix Finset

variable {Δ : ℕ}
section Geometry
variable {G : Graph Δ}

def ball : ℕ → Site G → Finset (Site G)
  | 0, i => {i}
  | r+1, i => insert i ((G.adj i).biUnion (ball r))

lemma mem_ball {i j : Site G} {r : ℕ} : j ∈ ball r i ↔ Near r i j := by
  induction r generalizing i with
  | zero => simp only [ball,mem_singleton,Near,eq_comm]
  | succ r ih =>
    simp only [ball,mem_insert,mem_biUnion,ih,Near]
    rw [eq_comm (a:=j)]

def ballBound (Δ : ℕ) : ℕ → ℕ
  | 0 => 1
  | r+1 => Δ * ballBound Δ r + 1

lemma ball_card (r : ℕ) (i : Site G) : (ball r i).card ≤ ballBound Δ r := by
  induction r generalizing i with
  | zero => simp [ball,ballBound]
  | succ r ih =>
    rw [ball,ballBound]
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    exact (card_biUnion_le_card_mul _ _ _ (fun j _ => ih j)).trans
      (Nat.mul_le_mul_right _ (G.degree i))

def enlarged (r : ℕ) (s : Finset (Site G)) := s.biUnion (ball r)

def touching (r : ℕ) (s : Finset (Site G)) :=
  (s ×ˢ enlarged r s) ∪ (enlarged r s ×ˢ s)

lemma touching_card {d : ℕ} (r : ℕ) {s : Finset (Site G)} (h : s.card ≤ d) :
    (touching r s).card ≤ d * (d * ballBound Δ r) + (d * ballBound Δ r) * d := by
  have he : (enlarged r s).card ≤ d * ballBound Δ r :=
    (card_biUnion_le_card_mul _ _ _ (fun i _ => ball_card r i)).trans
      (Nat.mul_le_mul_right _ h)
  refine (card_union_le _ _).trans ?_
  rw [card_product,card_product]
  exact Nat.add_le_add (Nat.mul_le_mul h he) (Nat.mul_le_mul he h)

lemma touching_mem {r : ℕ} {s : Finset (Site G)} {i j : Site G}
    (h : Near r i j) (hs : i ∈ s ∨ j ∈ s) : (i,j) ∈ touching r s := by
  rw [touching,mem_union,mem_product,mem_product]
  rcases hs with hi|hj
  · exact Or.inl ⟨hi,mem_biUnion.mpr ⟨i,hi,mem_ball.mpr h⟩⟩
  · exact Or.inr ⟨mem_biUnion.mpr ⟨j,hj,mem_ball.mpr h.symm⟩,hj⟩

lemma dblLink_bracket (i j k l : Site G) :
    dblLink i j * dblLink k l - dblLink k l * dblLink i j =
      (if j=k then dblLink i l else 0) - (if l=i then dblLink k j else 0) := by
  have h0 : dup (0 : Mat (SpinSet G)) = 0 := by
    ext x y; cases x <;> cases y <;> simp [dup]
  rw [dblLink,dblLink,dup_mul,dup_mul,dup_sub,link_bracket,← dup_sub]
  simp only [apply_ite dup,h0,dblLink]

lemma dblOcc_comm_off (i j k : Site G) (hi : k ≠ i) (hj : k ≠ j) :
    Commute (dblOcc G k) (dblLink i j) := by
  change Commute (dup (occ k)) _
  rw [← link_self]
  apply sub_eq_zero.mp
  simpa only [ite_eq_right hi,ite_eq_right hj.symm, sub_zero,dblLink] using dblLink_bracket k k i j
end Geometry

section Support
variable {L : ℕ → Graph Δ} {A B : Blocks L}

def Supported (A : Blocks L) (s : ∀ n, Finset (Site (L n))) : Prop :=
  ∀ n i, i ∉ s n → Commute (dblOcc (L n) i) (A n)

lemma Local.support (ha : Local L A) :
    ∃ (d : ℕ) (s : ∀ n, Finset (Site (L n))), (∀ n, (s n).card ≤ d) ∧ Supported A s := by
  induction ha with
  | one => exact ⟨0,fun _ => ∅,fun _ => le_rfl,fun _ _ _ => Commute.one_right _⟩
  | link i j =>
    refine ⟨2,fun n => {i n,j n},fun n => ?_,?_⟩
    · exact (card_insert_le _ _).trans (by simp)
    intro n k hk
    simp only [mem_insert,mem_singleton,not_or] at hk
    exact dblOcc_comm_off _ _ _ hk.1 hk.2
  | sub _ _ ia ib =>
    obtain ⟨d,s,hs,hA⟩ := ia
    obtain ⟨e,t,ht,hB⟩ := ib
    refine ⟨d+e,fun n => s n ∪ t n,
      fun n => (card_union_le _ _).trans (Nat.add_le_add (hs n) (ht n)),?_⟩
    intro n i hi
    rw [mem_union,not_or] at hi
    exact (hA n i hi.1).sub_right (hB n i hi.2)
  | mul _ _ ia ib =>
    obtain ⟨d,s,hs,hA⟩ := ia
    obtain ⟨e,t,ht,hB⟩ := ib
    refine ⟨d+e,fun n => s n ∪ t n,
      fun n => (card_union_le _ _).trans (Nat.add_le_add (hs n) (ht n)),?_⟩
    intro n i hi
    rw [mem_union,not_or] at hi
    exact (hA n i hi.1).mul_right (hB n i hi.2)
  | scale _ _ ia =>
    obtain ⟨d,s,hs,hA⟩ := ia
    exact ⟨d,s,hs,fun n i hi => (hA n i hi).smul_right _⟩
end Support


/-- Enumerate an arbitrary small set by a fixed finite type, filling empty slots
    with a fixed index and scalar zero. No ordering of pairs of sites is needed. -/
theorem padded {α : Type} [Fintype α] (x : α) (s : Finset α) {d : ℕ} (hs : s.card ≤ d) :
    ∃ (p : Fin d → α) (c : Fin d → ℝ), (∀ i, |c i| ≤ 1) ∧
      ∀ {β : Type} [AddCommMonoid β] [Module ℂ β] (f : α → β),
        (∑ j ∈ s, f j) = ∑ i, (c i : ℂ) • f (p i) := by
  classical
  let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let p := fun a : Fin d => if h : a.val < s.card then (e ⟨a.val,h⟩).val else x
  refine ⟨p,fun a => if a.val < s.card then 1 else 0,fun a => ?_,?_⟩
  · dsimp only; split <;> norm_num
  intro β _ _ f
  simp only [apply_ite Complex.ofReal,Complex.ofReal_zero,Complex.ofReal_one,
    ite_smul,one_smul,zero_smul,← sum_filter]
  have he (a : Fin d) (h : a.val < s.card) : p a = (e ⟨a.val,h⟩).val := dite_eq_left h
  symm
  refine sum_bij (fun a _ => p a) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    rw [he a (mem_filter.mp ha).2]
    exact (e _).property
  · intro a ha b hb hab
    rw [he a (mem_filter.mp ha).2,he b (mem_filter.mp hb).2] at hab
    exact Fin.ext (congrArg (fun x : Fin s.card => x.val) (e.injective (Subtype.ext hab)))
  · intro y hy
    obtain ⟨a,ha⟩ := e.surjective ⟨y,hy⟩
    refine ⟨a.castLE hs,mem_filter.mpr ⟨mem_univ _,a.isLt⟩,?_⟩
    rw [he _ a.isLt]
    exact congrArg Subtype.val ha

end Hubbard.GraphPair.Reflect.Extended
