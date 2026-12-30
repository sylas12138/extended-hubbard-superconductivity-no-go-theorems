module
public import NoGo.TripletPolar
@[expose] public section
/-! # Orthogonal external annihilators, their CAR and their common coherent sum -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Matrix Finset SpinBound Measurement
open scoped ComplexOrder
variable {Δ R : ℕ} {G : Graph Δ} {l u b w : ℝ}
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
omit [Fintype ι] in
lemma partner_car {e : κ → Mode G} (he : Function.Injective e)
    (Q : Matrix κ ι ℂ) (hQ : Qᴴ * Q = 1) (i j : ι) :
    lower e (fun a => star (Q a i)) * upper e (fun a => star (Q a j)) +
    upper e (fun a => star (Q a j)) * lower e (fun a => star (Q a i)) =
      (if i = j then (1 : Op G) else 0) := by
  classical
  have h (a b : κ) :
      star (Q a i) • ann (e a) * (Q b j • cre (e b)) +
      Q b j • cre (e b) * (star (Q a i) • ann (e a)) =
      if a = b then (star (Q a i) * Q a j) • (1 : Op G) else 0 := by
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      smul_smul, smul_smul, mul_comm (Q b j), ← smul_add]
    by_cases hab : a = b
    · subst b
      rw [car_same, ite_eq_left rfl]
    · rw [ann_cre _ _ (he.ne hab), neg_add_cancel, smul_zero, ite_eq_right hab]
  unfold lower upper
  rw [sum_mul, mul_sum, ← sum_add_distrib]
  simp only [star_star, sum_mul, mul_sum, ← sum_add_distrib, h, sum_ite_eq, mem_univ,
    ite_true, ← sum_smul]
  have heq : (∑ a, star (Q a i) * Q a j) = (1 : Matrix ι ι ℂ) i j := by
    simpa only [Matrix.mul_apply,conjTranspose_apply] using congrArg
      (fun M : Matrix ι ι ℂ => M i j) hQ
  rw [heq,Matrix.one_apply]
  split <;> simp

abbrev Exterior {G : Graph Δ} (K B : ℕ) (o : Site G) := ↥(outside K B o)

def anchorPair {K B : ℕ} {o : Site G} (s t : Spin)
    (Q : Matrix (Exterior K B o) (Fin K) ℂ) (i : Fin K) : Op G :=
  lower (fun j : Exterior K B o => (j.val,t)) (fun j => star (Q j i)) *
    ann (lineSite o i,s)

/-- A large window has one family of orthogonal partners for all its rows. -/
theorem orthogonal_partners {K B : ℕ} {η : ℝ} (o : Site G) (x v : State G)
    (s t : Spin) (hv : overlap v v = 1) (hcard : K ≤ (outside K B o).card)
    (hA : ∀ z : Fin K → ℂ, ∑ j : ↥(outside K B o), ‖∑ i : Fin K, z i *
        amplitude x v s t (lineSite o i) j.val‖^2 ≤ ∑ i, ‖z i‖^2)
    (hmass : η * (K : ℝ) < ∑ i : Fin K, ∑ j ∈ outside K B o,
        ‖amplitude x v s t (lineSite o i) j‖^2) :
    ∃ Q : Matrix (Exterior K B o) (Fin K) ℂ, Qᴴ * Q = 1 ∧
      η * (K : ℝ) < stateLength (∑ i, anchorPair s t Q i x) := by
  let A : Matrix (Exterior K B o) (Fin K) ℂ :=
    Matrix.of (fun j i => amplitude x v s t (lineSite o i) j.val)
  have hc : Fintype.card (Fin K) ≤ Fintype.card (Exterior K B o) := by
    simpa only [Fintype.card_fin,Exterior,Fintype.card_coe] using hcard
  obtain ⟨Q,hQ,hM⟩ := polar_rect A hc (fun z => by
    simpa only [mulVec, dotProduct,A,Matrix.of_apply,mul_comm] using hA z)
  have ht : η * (K : ℝ) < ∑ i, ∑ j, ‖A j i‖^2 := by
    refine hmass.trans_eq (sum_congr rfl fun i _ => ?_)
    exact (sum_attach (outside K B o) (fun j => ‖amplitude x v s t (lineSite o i) j‖^2)).symm
  refine ⟨Q,hQ, (ht.trans_le hM).trans_le ?_⟩
  have h := dot_le_length v (∑ i, anchorPair s t Q i x)
  rw [length_one hv, one_mul] at h
  simpa only [dotR,anchorPair,mul_apply_eq_comp,lower,LinearMap.sum_apply,
    LinearMap.smul_apply,ov_sum,ov_smul,A,Matrix.of_apply,amplitude] using h

def PartnerTransfer (Δ R : ℕ) (l u b w η : ℝ) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∀ (N : ℕ → ℕ) (ε : ℕ → ℝ), (∀ i, 0 < ε i) →
    ∃ K B : ℕ, 0 < K ∧ ∀ {G : Graph Δ} (C : Couplings G l u b w R)
      (x : State G) (s t : Spin) (o : Site G) (Q : Matrix (Exterior K B o) (Fin K) ℂ),
      AtBottom (phys C.K C.K C.W) x → overlap x x = 1 → K ≤ G.n → Qᴴ * Q = 1 →
      η * (K : ℝ) < stateLength (∑ i, anchorPair s t Q i x) →
      ∃ r m : ℕ, N r ≤ m ∧ m ≤ G.n ∧ TrialAt C x r m σ (ε r)

theorem PartnerTransfer.to_window {η : ℝ} (h : PartnerTransfer Δ R l u b w η) :
    WindowTransfer Δ R l u b w η := by
  obtain ⟨σ,hσ,hs⟩ := h
  refine ⟨σ,hσ,?_⟩
  intro N ε hε
  obtain ⟨K,B,hK,h⟩ := hs N ε hε
  refine ⟨K,B,hK,?_⟩
  intro G C x v s t o hb hx hv hm hc ha he
  obtain ⟨Q,hQ,hY⟩ := orthogonal_partners o x v s t hv hc ha he
  exact h C x s t o Q hb hx hm hQ hY

#print axioms partner_car
#print axioms orthogonal_partners
#print axioms PartnerTransfer.to_window
end Hubbard.GraphPair.Reflect.Extended.Triplet
