module
public import NoGo.TripletLocalStep
@[expose] public section
/-! # A common geometric buffer for adjacent children of a triplet frame -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound Measurement
open scoped ComplexOrder Matrix
variable {Δ K B n q k : ℕ} {G : Graph Δ}

def win (e : Fin ((n*q)*k) ↪ Fin K) (i : Fin n) : Fin q × Fin k ↪ Fin K where
  toFun a := grid e (finProdFinEquiv (i,a.1),a.2)
  inj' := by
    intro a b h
    have hp := (grid e).injective h
    exact Prod.ext (congrArg Prod.snd (finProdFinEquiv.injective
      (congrArg Prod.fst hp))) (by simpa using congrArg Prod.snd hp)

lemma win_apply (e : Fin ((n*q)*k) ↪ Fin K) (i : Fin n) (u : Fin q) (j : Fin k) :
    win e i (u,j) = grid e (finProdFinEquiv (i,u),j) := rfl

lemma Consecutive.win_block {e : Fin ((n*q)*k) ↪ Fin K} (h : Consecutive e) (i : Fin n) :
    Consecutive (finProdFinEquiv.symm.toEmbedding.trans (win e i)) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a + k*(q*i.val), fun j => ?_⟩
  obtain ⟨⟨u,l⟩,rfl⟩ := finProdFinEquiv.surjective j
  simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Equiv.symm_apply_apply, win_apply]
  change (e (finProdFinEquiv (finProdFinEquiv (i,u),l))).val = _
  rw [ha]
  change a + (l.val + k*(u.val + q*i.val)) = a + k*(q*i.val) + (l.val + k*u.val)
  ring

namespace Frame
variable (F : Frame G K B) (e : Fin ((n*q)*k) ↪ Fin K) (i : Fin n) (b₀ : ℕ)

def cutSites : Finset (Site G) := univ.image (fun j => lineSite F.o (win e i j))

def cutFar : Finset (Site G) := univ \ enlarged b₀ (F.cutSites e i)

def cutDel : Finset (Fin (n*q) × Fin k) :=
  univ.filter (fun j => lineSite F.o (grid e j) ∈ enlarged b₀ (F.cutSites e i))

def cutParent (j : Fin (n*q)) : Finset (Fin (n*q) × Fin k) :=
  F.cutDel e (finProdFinEquiv.symm j).1 b₀

def cutY : Op G := trimmed (fun j => F.A (grid e j)) (F.cutDel e i b₀)

lemma cutSites_card : (F.cutSites e i).card ≤ q*k := by
  unfold cutSites
  apply card_image_le.trans
  simp

lemma mem_cutSites (a : Fin q × Fin k) : lineSite F.o (win e i a) ∈ F.cutSites e i :=
  mem_image_of_mem _ (mem_univ _)

lemma cut_disjoint : Disjoint (F.cutSites e i) (F.cutFar e i b₀) := by
  apply disjoint_left.mpr
  intro x hx h
  exact (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨x,hx,mem_ball.mpr (Near.refl _ _)⟩)

lemma cutDel_card : (F.cutDel e i b₀).card ≤ (q*k)*ballBound Δ b₀ := by
  let f := fun j => lineSite F.o (grid e j)
  have hf : Function.Injective f := (lineSite_inj F.hK F.o).comp (grid e).injective
  have hs : (F.cutDel e i b₀).image f ⊆ enlarged b₀ (F.cutSites e i) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hj).2
  rw [← card_image_of_injective _ hf]
  apply (card_le_card hs).trans
  exact (card_biUnion_le_card_mul _ _ _ (fun j _ => ball_card b₀ j)).trans
    (Nat.mul_le_mul_right _ (F.cutSites_card e i))

lemma cutParent_card (j : Fin (n*q)) : (F.cutParent e b₀ j).card ≤ (q*k)*ballBound Δ b₀ :=
  F.cutDel_card e _ b₀

lemma cut_retained {j : Fin (n*q) × Fin k} (h : j ∉ F.cutDel e i b₀) :
    lineSite F.o (grid e j) ∈ F.cutFar e i b₀ :=
  mem_sdiff.mpr ⟨mem_univ _, fun hx => h (mem_filter.mpr ⟨mem_univ _,hx⟩)⟩

lemma cut_deleted (u : Fin q) (j : Fin k) :
    (finProdFinEquiv (i,u),j) ∈ F.cutDel e i b₀ :=
  mem_filter.mpr ⟨mem_univ _,mem_biUnion.mpr
    ⟨_,F.mem_cutSites e i (u,j),mem_ball.mpr (Near.refl _ _)⟩⟩

lemma cut_exterior (hB : b₀ ≤ B) (a : Exterior K B F.o) :
    a.val ∈ F.cutFar e i b₀ := by
  apply mem_sdiff.mpr
  refine ⟨mem_univ _,?_⟩
  intro h
  obtain ⟨x,hx,hb⟩ := mem_biUnion.mp h
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp a.property).2 (win e i j) (mem_ball.mpr ((mem_ball.mp hb).mono hB))


/-- One group of adjacent children attains the parent average using a common cut. -/
theorem cut_score {a : ℝ} (hn : 0 < n)
    (hs : ((n*q : ℕ):ℝ)*a ≤ F.score e (F.cutParent e b₀)) :
    ∃ i : Fin n, (Fintype.card (Fin q):ℝ)*a ≤ ∑ u : Fin q,
      let D := pairMean (fun j : Fin k => F.A (win e i (u,j)))
      dotR (F.cutY e i b₀ (F.cutY e i b₀ F.x)) (D (D F.x)) := by
  let f (r : Fin (n*q)) :=
    let D := pairMean (fun j : Fin k => F.A (grid e (r,j)))
    let Y := trimmed (fun j => F.A (grid e j)) (F.cutParent e b₀ r)
    dotR (Y (Y F.x)) (D (D F.x))
  change _ ≤ ∑ r, f r at hs
  rw [← Equiv.sum_comp finProdFinEquiv f, Fintype.sum_prod_type] at hs
  by_contra! h
  have hh : ∀ i : Fin n, (∑ u : Fin q, f (finProdFinEquiv (i,u))) <
      (Fintype.card (Fin q):ℝ)*a := by
    intro i
    simpa only [f,cutParent,Equiv.symm_apply_apply,win_apply,cutY] using h i
  have hu : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  have hh' := sum_lt_sum_of_nonempty hu (fun i _ => hh i)
  rw [sum_const,card_univ,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul] at hh'
  rw [Nat.cast_mul,mul_assoc] at hs
  exact (not_lt_of_ge hs) hh'

end Frame
end Hubbard.GraphPair.Reflect.Extended.Triplet
