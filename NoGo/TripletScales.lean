module
public import NoGo.TripletTrim
@[expose] public section
/-! # A volume-independent finite choice of scales for the triplet transfer -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound Measurement
open scoped ComplexOrder Matrix
variable {Δ R K B k : ℕ} {G : Graph Δ} {l u b w : ℝ}

structure Frame (G : Graph Δ) (K B : ℕ) where
  x : State G
  s : Spin
  t : Spin
  o : Site G
  Q : Matrix (Exterior K B o) (Fin K) ℂ
  hx : overlap x x = 1
  hK : K ≤ G.n
  hQ : Qᴴ * Q = 1

def Frame.A (F : Frame G K B) := anchorPair F.s F.t F.Q

def Frame.mass (F : Frame G K B) (e : Fin k ↪ Fin K) : ℝ :=
  let v := pairMean (fun i => F.A (e i)) F.x
  dotR v v

def Consecutive (e : Fin k ↪ Fin K) : Prop :=
  ∃ a : ℕ, ∀ i : Fin k, (e i).val = a + i.val

def Hit (C : Couplings G l u b w R) (x : State G) (σ : ℝ) (N : ℕ → ℕ) (ε : ℕ → ℝ) :=
  ∃ r m : ℕ, N r ≤ m ∧ m ≤ G.n ∧ TrialAt C x r m σ (ε r)

theorem Frame.mass_le (F : Frame G K B) (e : Fin k ↪ Fin K) : F.mass e ≤ 1 := by
  have h := contract_of_bound (pairMean_bound (fun i => F.A (e i))
    (fun i => anchor_bound F.s F.t F.Q F.hQ (e i))) F.x
  rw [normalized_dot F.hx] at h
  exact h

theorem Frame.mass_gt (F : Frame G K B) (hk : 0 < K) {η : ℝ} (hη : 0 < η)
    (h : η * (K:ℝ) < stateLength (∑ i, F.A i F.x)) :
    η^2 < F.mass (Function.Embedding.refl (Fin K)) := by
  let v := ∑ i, F.A i F.x
  have ht := pow_lt_pow_left₀ h (by positivity) (by norm_num : (2:ℕ) ≠ 0)
  rw [length_sq,mul_pow] at ht
  unfold mass
  simp only [Function.Embedding.refl_apply,pairMean,Fintype.card_fin,LinearMap.smul_apply,
    LinearMap.sum_apply,dr_left,dotR_rmul]
  have hp : 0 < (K:ℝ) := by positivity
  rw [← mul_assoc, ← mul_inv, ← sq, inv_mul_eq_div]
  exact (lt_div_iff₀ (by positivity)).mpr ht

/-- On failure to produce a trial, a parent with appreciable mass has a child
whose squared mass is larger by a fixed amount. Width and buffer may depend on
the child size. The gain cannot depend on that size or on the graph. -/
def GainStep (Δ R : ℕ) (l u b w η σ γ : ℝ) (N : ℕ → ℕ) (ε : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ L b₀ : ℕ, 0 < L ∧
    ∀ {G : Graph Δ} {K B : ℕ} (C : Couplings G l u b w R)
      (F : Frame G K B) (e : Fin L ↪ Fin K),
      b₀ ≤ B → Consecutive e → AtBottom (phys C.K C.K C.W) F.x →
      ¬Hit C F.x σ N ε → η^2 ≤ F.mass e →
      ∃ f : Fin k ↪ Fin K, Consecutive f ∧ F.mass e + γ < F.mass f

def BlockExclusion (Δ R : ℕ) (l u b w η σ q : ℝ) (N : ℕ → ℕ) (ε : ℕ → ℝ) : Prop :=
  ∃ L b₀ : ℕ, 0 < L ∧
    ∀ {G : Graph Δ} {K B : ℕ} (C : Couplings G l u b w R)
      (F : Frame G K B) (e : Fin L ↪ Fin K),
      b₀ ≤ B → Consecutive e → AtBottom (phys C.K C.K C.W) F.x →
      ¬Hit C F.x σ N ε → η^2 ≤ F.mass e → F.mass e ≤ q

theorem gain_iterate {η σ γ : ℝ} {N : ℕ → ℕ} {ε : ℕ → ℝ}
    (hγ : 0 < γ) (h : GainStep Δ R l u b w η σ γ N ε) (n : ℕ) :
    BlockExclusion Δ R l u b w η σ (1-(n:ℝ)*γ) N ε := by
  induction n with
  | zero =>
    refine ⟨1,0,by decide,?_⟩
    intro G K B C F e _ _ _ _ _
    simpa only [Nat.cast_zero,zero_mul,sub_zero] using F.mass_le e
  | succ n ih =>
    obtain ⟨k,b₁,hk,h1⟩ := ih
    obtain ⟨L,b₂,hL,h2⟩ := h k hk
    refine ⟨L,max b₁ b₂,hL,?_⟩
    intro G K B C F e hb he hg hn hm
    obtain ⟨f,hf,hg'⟩ := h2 C F e (le_of_max_le_right hb) he hg hn hm
    have h3 := h1 C F f (le_of_max_le_left hb) hf hg hn (by linarith only [hγ,hm,hg'])
    rw [Nat.cast_succ]
    linarith only [h3,hg']

theorem transfer_of_gain {η σ γ : ℝ} (hη : 0 < η) (hσ : 0 < σ) (hγ : 0 < γ)
    (h : ∀ (N : ℕ → ℕ) (ε : ℕ → ℝ), (∀ i, 0 < ε i) →
       GainStep Δ R l u b w η σ γ N ε) :
    PartnerTransfer Δ R l u b w η := by
  refine ⟨σ,hσ,?_⟩
  intro N ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / γ)
  obtain ⟨L,b₀,hL,he⟩ := gain_iterate hγ (h N ε hε) n
  refine ⟨L,b₀,hL,?_⟩
  intro G C x s t o Q hg hx hK hQ hS
  let F : Frame G L b₀ := ⟨x,s,t,o,Q,hx,hK,hQ⟩
  have hh : η^2 < F.mass (Function.Embedding.refl (Fin L)) := F.mass_gt hL hη hS
  change Hit C F.x σ N ε
  by_contra hnot
  have hs := he C F (Function.Embedding.refl (Fin L)) le_rfl
    ⟨0,fun _ => (Nat.zero_add _).symm⟩ hg hnot hh.le
  linarith only [hs,hh,(div_lt_iff₀ hγ).mp hn,sq_nonneg η]

#print axioms Frame.mass_gt
#print axioms gain_iterate
#print axioms transfer_of_gain
end Hubbard.GraphPair.Reflect.Extended.Triplet
