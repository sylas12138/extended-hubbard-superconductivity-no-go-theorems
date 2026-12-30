module
public import NoGo.TripletPartners
@[expose] public section
/-! # Local selection by deterministic descent and reflected pairings -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound Measurement
open scoped ComplexOrder
variable {Δ : ℕ} {G : Graph Δ} {ι κ : Type} [Fintype ι] [Fintype κ]

lemma children_variance (z : State G) (v : ι → State G)
    (hm : (∑ i, v i) = ((Fintype.card ι : ℝ) : ℂ) • z) :
    ∑ i, (stateLength (v i - z))^2 = ∑ i, (dotR (v i) (v i) - dotR z z) := by
  have h : (∑ i, dotR z (v i)) = (Fintype.card ι : ℝ) * dotR z z := by
    rw [← dotR_sum,hm,dotR_rmul]
  simp only [length_sq,dot_sub_l,dr_sub,dotR_comm z (v _),sum_sub_distrib,
    sum_const,card_univ,nsmul_eq_mul]
  simp only [dotR_comm z (v _)] at h
  linarith only [h]

/-- If no child has increased squared length, a large squared-pair score
survives on average. All errors are deterministic and measured on one parent. -/
theorem child_or_score [Nonempty ι] (z : State G) (v : ι → State G)
    (score : ι → ℝ) {d a : ℝ} (hd : 0 < d)
    (hm : (∑ i, v i) = ((Fintype.card ι : ℝ) : ℂ) • z)
    (hs : ∀ i, a - 2 * stateLength (v i - z) ≤ score i) :
    (∃ i, dotR z z + d^2 < dotR (v i) (v i)) ∨
    (Fintype.card ι : ℝ) * (a - 2*d) ≤ ∑ i, score i := by
  by_cases h : ∃ i, dotR z z + d^2 < dotR (v i) (v i)
  · exact Or.inl h
  right
  push Not at h
  have e := children_variance z v hm
  have h1 := sum_le_sum (s := (univ : Finset ι)) (fun i _ =>
    show dotR (v i) (v i) - dotR z z ≤ d^2 by linarith only [h i])
  rw [← e] at h1
  have h2 := sum_le_sum (s := (univ : Finset ι)) (fun i _ =>
    show 2*d*stateLength (v i-z) ≤ stateLength (v i-z)^2 + d^2 by
      nlinarith only [sq_nonneg (stateLength (v i-z) - d)])
  have h3 := sum_le_sum (s := (univ : Finset ι)) (fun i _ => hs i)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at h1 h2 h3
  have hl : ∑ i, stateLength (v i-z) ≤ (Fintype.card ι : ℝ) * d := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [h1,h2]
  linarith only [h3,hl]

/-- Real score comparison for one child. u = X_C²Ω, y = Y_I²Ω and v = X_D²Ω. -/
lemma score_stability (u y v : State G) (hu : stateLength u ≤ 1)
    (hy : stateLength y ≤ 1) {a c t : ℝ} (h0 : a ≤ dotR u u)
    (h1 : stateLength (u-y) ≤ c) (h2 : stateLength (u-v) ≤ t) :
    a - c - t ≤ dotR y v := by
  have h3 := (dot_le_length (u-y) u).trans
    ((mul_le_of_le_one_right (length_nonneg _) hu).trans h1)
  have h4 := (dot_le_length y (u-v)).trans
    ((mul_le_of_le_one_left (length_nonneg _) hy).trans h2)
  rw [dot_sub_l] at h3
  rw [dr_sub] at h4
  linarith only [h0,h3,h4]

/-- No random matching is needed. One common reflection of the cyclic labels
works in every child, with each child contributing to the total. The objective
is a sum over directed edges. Fixed points have zero physical score by CAR. -/
theorem reflected_score [AddCommGroup κ] [Nonempty κ] (f : ι → κ → κ → ℝ) :
    ∃ c : κ, (∀ i : κ, c - (c - i) = i) ∧
      (∑ u, ∑ i, ∑ j, f u i j) ≤
      (Fintype.card κ : ℝ) * ∑ u, ∑ i, f u i (c-i) := by
  classical
  let S (c : κ) := ∑ u, ∑ i, f u i (c-i)
  obtain ⟨c,_,hc⟩ := exists_max_image univ S univ_nonempty
  refine ⟨c,fun i => sub_sub_cancel c i,?_⟩
  have he : (∑ u, ∑ i, ∑ j, f u i j) = ∑ b, S b := by
    unfold S
    rw [sum_comm (f := fun b u => ∑ i, f u i (b-i))]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm (f := fun b i => f u i (b-i))]
    exact sum_congr rfl (fun i _ =>
      (Equiv.sum_comp (Equiv.subRight i) (f u i)).symm)
  rw [he]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    (sum_le_sum (s:=univ) (fun b hb => hc b hb))

/-- Finite selection of a non-negligible outcome of an exterior measurement. -/
theorem select_effect (p a : ι → ℝ) {g pmin : ℝ}
    (hp : (∑ i, p i) = 1) (hg : 0 < g)
    (he : (Fintype.card ι : ℝ) * pmin ≤ g / 2) (hm : 0 < pmin)
    (ha : ∀ i, a i ≤ p i) (hn : ∀ i, 0 ≤ p i) (hs : g ≤ ∑ i, a i) :
    ∃ i, pmin ≤ p i ∧ (g / 2) * p i ≤ a i := by
  by_contra! h
  have hall (i : ι) : a i < (g / 2) * p i + pmin := by
    by_cases hi : pmin ≤ p i
    · linarith only [h i hi,hm]
    · linarith only [hi,ha i,mul_nonneg (half_pos hg).le (hn i)]
  have hh : (univ : Finset ι).Nonempty := by
    by_contra! he'
    simp [he'] at hp
  have hle := sum_lt_sum_of_nonempty hh (fun i _ => hall i)
  rw [sum_add_distrib,← mul_sum,hp,sum_const,card_univ,nsmul_eq_mul] at hle
  linarith only [hle,he,hs]
#print axioms child_or_score
#print axioms score_stability
#print axioms reflected_score
#print axioms select_effect
end Hubbard.GraphPair.Reflect.Extended.Triplet
