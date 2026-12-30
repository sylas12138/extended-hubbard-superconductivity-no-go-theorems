module
public import NoGo.TripletScales
@[expose] public section
/-! # The one-scale implication and its exact relationship to the unrestricted claim -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound Measurement Filter
open scoped ComplexOrder Matrix Topology
variable {Δ R K B k p : ℕ} {G : Graph Δ} {l u b w : ℝ}

def grid (e : Fin (p*k) ↪ Fin K) : Fin p × Fin k ↪ Fin K :=
  finProdFinEquiv.toEmbedding.trans e

def child (e : Fin (p*k) ↪ Fin K) (i : Fin p) : Fin k ↪ Fin K where
  toFun j := grid e (i,j)
  inj' := by
    intro a b h
    exact congrArg Prod.snd ((grid e).injective h)

lemma Consecutive.child_block {e : Fin (p*k) ↪ Fin K} (h : Consecutive e) (i : Fin p) :
    Consecutive (child e i) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a+k*i.val,fun j => ?_⟩
  change (e (finProdFinEquiv (i,j))).val = _
  rw [ha,Nat.add_assoc,Nat.add_comm (k*i.val)]
  rfl

lemma grid_mean (F : Frame G K B) (e : Fin (p*k) ↪ Fin K) :
    pairMean (fun j => F.A (grid e j)) = pairMean (fun j => F.A (e j)) := by
  have h : (∑ j, F.A (grid e j)) = ∑ i, F.A (e i) :=
    Equiv.sum_comp finProdFinEquiv (fun i => F.A (e i))
  unfold pairMean
  rw [h,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]

def Frame.score (F : Frame G K B) (e : Fin (p*k) ↪ Fin K)
    (del : Fin p → Finset (Fin p × Fin k)) : ℝ :=
  let A := fun j => F.A (grid e j)
  let D := fun i : Fin p => pairMean (fun j : Fin k => A (i,j))
  let Y := fun i => trimmed A (del i)
  ∑ i, dotR (Y i (Y i F.x)) (D i (D i F.x))

/-- At a *single* child width k, choose finitely many children
and cuts that discard at most b₁ anchors. If the sum of square correlations
survives, convert it to one low-total-energy fixed-range trial. -/
def LocalCut (Δ R : ℕ) (l u b w η σ : ℝ) (N : ℕ → ℕ) (ε : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ p b₀ b₁ : ℕ, 0 < p ∧
    2 / ((p:ℝ)*k) + 2 * ((b₁:ℝ) / ((p:ℝ)*k)) ≤ η^4 / 4 ∧
    ∀ {G : Graph Δ} {K B : ℕ} (C : Couplings G l u b w R)
      (F : Frame G K B) (e : Fin (p*k) ↪ Fin K),
      b₀ ≤ B → Consecutive e → AtBottom (phys C.K C.K C.W) F.x →
      ∃ del : Fin p → Finset (Fin p × Fin k), (∀ i, (del i).card ≤ b₁) ∧
        ((p:ℝ) * (η^4 / 2) ≤ F.score e del → Hit C F.x σ N ε)

theorem gain_of_local {η σ : ℝ} {N : ℕ → ℕ} {ε : ℕ → ℝ} (hη : 0 < η)
    (h : LocalCut Δ R l u b w η σ N ε) :
    GainStep Δ R l u b w η σ ((η^4 / 16)^2) N ε := by
  intro k hk
  obtain ⟨p,b₀,b₁,hp,hsmall,ht⟩ := h k hk
  refine ⟨p*k,b₀,by positivity,?_⟩
  intro G K B C F e hB he hg hn hm
  obtain ⟨del,hdel,hh⟩ := ht C F e hB he hg
  have : NeZero p := ⟨hp.ne'⟩
  have : NeZero k := ⟨hk.ne'⟩
  have alt := anchor_trimmed_dichotomy F.s F.t F.Q F.hQ F.hK F.x F.hx
    (grid e) del (by positivity : 0 < η^4/16) hdel
  change (∃ i : Fin p, _ < _) ∨ _ at alt
  have hm' : pairMean (fun j => anchorPair F.s F.t F.Q (grid e j)) =
      pairMean (fun j => F.A (e j)) := grid_mean F e
  rcases alt with ⟨i,hi⟩ | hsum
  · refine ⟨child e i, he.child_block i, ?_⟩
    rw [hm'] at hi
    exact hi
  · exfalso
    apply hn
    apply hh
    have hsq : η^4 ≤ F.mass e ^ 2 := by
      rw [show 4 = 2*2 by rfl,pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) hm 2
    simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at hsum
    refine le_trans ?_ hsum
    rw [hm']
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold Frame.mass at hsq
    linarith only [hsq,hsmall,sq_nonneg (η^2)]

/-- Reduction to LocalCut, discharged in TripletCutFilter and TripletUnrestricted. -/
theorem unrestricted_of_local {ρ σ : ℝ} (hl : 0 < l) (hb : 0 < b)
    (hρ : 0 < ρ) (hσ : 0 < σ)
    (h : ∀ (N : ℕ → ℕ) (ε : ℕ → ℝ), (∀ i, 0 < ε i) →
       LocalCut Δ R l u b w (ρ/8) σ N ε) :
    ∃ V : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x : State G),
      V ≤ G.n → G.Bipartite → Canonical (phys C.K C.K C.W) x →
      0 ≤ unrestricted x ∧ unrestricted x < ρ * G.n :=
  unrestricted_of_transfer Δ R hl hb hρ
    (PartnerTransfer.to_window
      (transfer_of_gain (by positivity : 0 < ρ/8) hσ (by positivity : 0 < ((ρ/8)^4/16)^2)
        (fun N ε he => gain_of_local (by positivity) (h N ε he))))

#print axioms gain_of_local
#print axioms unrestricted_of_local
end Hubbard.GraphPair.Reflect.Extended.Triplet
