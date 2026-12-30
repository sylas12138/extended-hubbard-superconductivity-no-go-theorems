module
public import NoGo.TripletDescent
@[expose] public section
/-! # Removing the buffer from the large cell with the same denominator -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound Measurement
open scoped ComplexOrder Matrix
variable {Δ : ℕ} {G : Graph Δ} {ι κ : Type} [Fintype ι] [Fintype κ]
variable [DecidableEq ι]

def trimmed (A : ι → Op G) (D : Finset ι) :=
  pairMean (fun i => if i ∈ D then 0 else A i)

lemma trimmed_bound (A : ι → Op G) (h : ∀ i, OpBound (A i) 1) (D : Finset ι) :
    OpBound (trimmed A D) 1 := by
  refine pairMean_bound _ (fun i => ?_)
  by_cases hi : i ∈ D
  · rw [ite_eq_left hi]
    intro x
    simpa only [LinearMap.zero_apply,length_zero,one_mul] using length_nonneg x
  · rw [ite_eq_right hi]
    exact h i

lemma trim_error (A : ι → Op G) (h : ∀ i, OpBound (A i) 1) (D : Finset ι) :
    OpBound (pairMean A - trimmed A D) ((D.card : ℝ) / Fintype.card ι) := by
  have hs : ∑ i, (A i - (if i ∈ D then 0 else A i)) = ∑ i ∈ D, A i := by
    rw [← sum_subset (s₁:=D) (s₂:=univ) (subset_univ D)
      (f:=fun i => A i - (if i ∈ D then 0 else A i))
      (fun i _ hi => by simp [hi])]
    exact sum_congr rfl fun i hi => by simp [hi]
  unfold trimmed pairMean
  have hh (z : ℂ) (a b : Op G) : z • a - z • b = z • (a-b) := (smul_sub _ _ _).symm
  rw [hh, ← sum_sub_distrib,hs]
  have ht := OpBound.sum (s:=D) (T:=A) (D:=fun _ => 1) (fun i _ => h i)
  refine (ht.smul _).mono ?_
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity :
    0 ≤ (Fintype.card ι : ℝ)⁻¹), sum_const,nsmul_eq_mul,mul_one]
  exact le_of_eq (by rw [mul_comm,div_eq_mul_inv])

lemma trimmed_square_error (A : ι → Op G) (h : ∀ i, OpBound (A i) 1)
    (hc : ∀ i j, Commute (A i) (A j)) (D : Finset ι)
    (x : State G) (hx : overlap x x = 1) :
    stateLength (pairMean A (pairMean A x) - trimmed A D (trimmed A D x)) ≤
      2 * ((D.card : ℝ) / Fintype.card ι) := by
  have ht : Commute (pairMean A) (trimmed A D) := by
    refine mean_commute _ _ ?_
    intro i j
    split
    · exact Commute.zero_right _
    · exact hc i j
  have he := trim_error A h D x
  rw [LinearMap.sub_apply,length_one hx,mul_one] at he
  exact (square_difference _ _ (pairMean_bound A h) (trimmed_bound A h D) ht x).trans
    (mul_le_mul_of_nonneg_left he (by norm_num))

/-- The deterministic two-scale step on the actual CAR operators, with arbitrary
sets of deleted anchors. The only geometric input here is the deletion count. -/
theorem anchor_trimmed_dichotomy [Nonempty ι] [Nonempty κ] [DecidableEq κ]
    {K B : ℕ} {o : Site G} (s t : Spin)
    (Q : Matrix (Exterior K B o) (Fin K) ℂ) (hQ : Qᴴ * Q = 1)
    (hK : K ≤ G.n) (x : State G) (hx : overlap x x = 1)
    (e : (ι × κ) ↪ Fin K) (del : ι → Finset (ι × κ)) {d : ℝ} (hd : 0 < d)
    {b : ℕ} (hb : ∀ i, (del i).card ≤ b) :
    let A := fun j => anchorPair s t Q (e j)
    let C := pairMean A
    let D := fun i => pairMean (fun j => A (i,j))
    let Y := fun i => trimmed A (del i)
    (∃ i, dotR (C x) (C x) + d^2 < dotR (D i x) (D i x)) ∨
    (Fintype.card ι : ℝ) * (dotR (C x) (C x) ^ 2 -
      2 / Fintype.card (ι × κ) - 2 * ((b:ℝ) / Fintype.card (ι × κ)) - 2*d) ≤
      ∑ i, dotR (Y i (Y i x)) (D i (D i x)) := by
  intro A C D Y
  have hA : ∀ j, OpBound (A j) 1 := fun j => anchor_bound s t Q hQ (e j)
  refine anchor_dichotomy s t Q hQ hK x hx e (fun i => Y i (Y i x)) hd ?_ ?_
  · intro i
    exact square_unit _ (trimmed_bound A hA (del i)) x hx
  · intro i
    exact (trimmed_square_error A hA (fun i j => anchor_comm s t Q (e i) (e j))
      (del i) x hx).trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hb i)) (by positivity)) (by norm_num))
#print axioms trimmed_square_error
#print axioms anchor_trimmed_dichotomy
end Hubbard.GraphPair.Reflect.Extended.Triplet
