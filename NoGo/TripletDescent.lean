module
public import NoGo.TripletAnchor
@[expose] public section
/-! # A single parent gives either a strict density gain or an exterior correlation -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound Measurement
open scoped ComplexOrder Matrix
variable {Δ : ℕ} {G : Graph Δ} {ι κ : Type} [Fintype ι] [Fintype κ]

lemma pairMean_prod [Nonempty ι] (A : ι × κ → Op G) (x : State G) :
    (∑ i, pairMean (fun j => A (i,j)) x) =
      ((Fintype.card ι : ℝ) : ℂ) • pairMean A x := by
  have hp : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [pairMean,LinearMap.smul_apply,LinearMap.sum_apply,Fintype.sum_prod_type,
    ← Finset.smul_sum, Fintype.card_prod,Nat.cast_mul,Complex.ofReal_inv,
    Complex.ofReal_natCast,Complex.ofReal_mul,smul_smul]
  congr 1
  field_simp

lemma mean_commute (A : ι → Op G) (B : κ → Op G)
    (h : ∀ i j, Commute (A i) (B j)) : Commute (pairMean A) (pairMean B) := by
  exact Commute.smul_left (Commute.smul_right (Commute.sum_left _ _ _ (fun i _ =>
    Commute.sum_right _ _ _ (fun j _ => h i j))) _) _

lemma square_unit (A : Op G) (h : OpBound A 1) (x : State G) (hx : overlap x x = 1) :
    stateLength (A (A x)) ≤ 1 := by
  have h1 := h (A x)
  have h2 := h x
  rw [one_mul] at h1
  rw [one_mul,length_one hx] at h2
  exact h1.trans h2

/-- A parent and its equal-sized children, instantiated with the physical operators.
The vectors y are allowed to vary with the child, subject only to the two stated
inequalities. Later they will be constant on children sharing the same interval. -/
theorem anchor_dichotomy [Nonempty ι] [Nonempty κ]
    {K B : ℕ} {o : Site G} (s t : Spin)
    (Q : Matrix (Exterior K B o) (Fin K) ℂ) (hQ : Qᴴ * Q = 1)
    (hK : K ≤ G.n) (x : State G) (hx : overlap x x = 1)
    (e : (ι × κ) ↪ Fin K) (y : ι → State G) {d c : ℝ} (hd : 0 < d) :
    let A := fun j => anchorPair s t Q (e j)
    let C := pairMean A
    let D := fun i => pairMean (fun j => A (i,j))
    (∀ i, stateLength (y i) ≤ 1) →
    (∀ i, stateLength (C (C x) - y i) ≤ c) →
    (∃ i, dotR (C x) (C x) + d^2 < dotR (D i x) (D i x)) ∨
    (Fintype.card ι : ℝ) * (dotR (C x) (C x) ^ 2 -
      2 / Fintype.card (ι × κ) - c - 2*d) ≤
      ∑ i, dotR (y i) (D i (D i x)) := by
  intro A C D hy hc
  have hA : ∀ j, OpBound (A j) 1 := fun j => anchor_bound s t Q hQ (e j)
  have hC : OpBound C 1 := pairMean_bound _ hA
  have hD (i : ι) : OpBound (D i) 1 := pairMean_bound _ (fun j => hA (i,j))
  have hcomm (i : ι) : Commute C (D i) :=
    mean_commute A (fun j => A (i,j)) (fun a j => anchor_comm s t Q (e a) (e (i,j)))
  refine child_or_score (C x) (fun i => D i x) (fun i => dotR (y i) (D i (D i x)))
    hd (pairMean_prod A x) ?_
  intro i
  have ht := square_difference (D i) C (hD i) hC (hcomm i).symm x
  have he (v w : State G) : stateLength (v-w) = stateLength (w-v) := by
    unfold stateLength
    rw [dot_sub_l,dr_sub,dr_sub,dot_sub_l,dr_sub,dr_sub]
    congr 1
    ring
  rw [he (D i (D i x))] at ht
  exact score_stability _ _ _ (square_unit C hC x hx) (hy i)
    (anchor_square s t Q hQ hK x hx e) (hc i) ht
#print axioms anchor_dichotomy
end Hubbard.GraphPair.Reflect.Extended.Triplet
