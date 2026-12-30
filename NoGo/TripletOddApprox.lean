module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section
/-! # Uniform finite sine tests for a positive-frequency filter -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset Real

/-- Odd polynomials approaching +1 on the positive half of the unit interval. -/
def oddPulse : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, x => oddPulse n x + x * (1 - oddPulse n x ^ 2) / 2

lemma oddPulse_neg (n : ℕ) (x : ℝ) : oddPulse n (-x) = -oddPulse n x := by
  induction n with
  | zero => simp [oddPulse]
  | succ n ih => rw [oddPulse, oddPulse, ih]; ring

lemma oddPulse_mem (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ oddPulse n x ∧ oddPulse n x ≤ 1 := by
  induction n with
  | zero => simp [oddPulse]
  | succ n ih =>
    rw [oddPulse]
    have hp : 0 ≤ 1 - oddPulse n x ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ih.2) (show 0 ≤ 1 + oddPulse n x by linarith [ih.1])]
    constructor
    · linarith [ih.1, mul_nonneg hx hp]
    · nlinarith [mul_le_mul_of_nonneg_right hx' hp, sq_nonneg (1 - oddPulse n x)]

lemma oddPulse_abs (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) : |oddPulse n x| ≤ 1 := by
  rcases le_total 0 x with h | h
  · obtain ⟨h₁,h₂⟩ := oddPulse_mem n h ((le_abs_self x).trans hx)
    rwa [abs_of_nonneg h₁]
  · obtain ⟨h₁,h₂⟩ := oddPulse_mem n (neg_nonneg.mpr h) ((neg_le_abs x).trans hx)
    rw [oddPulse_neg] at h₁ h₂
    rwa [abs_of_nonpos (neg_nonneg.mp h₁)]

lemma oddPulse_error (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (n:ℝ) * (x * (1 - oddPulse n x)) ≤ 2 := by
  suffices (n:ℝ) * (x * (1 - oddPulse n x)) ≤ 2 * oddPulse n x by
    linarith [(oddPulse_mem n hx hx').2]
  induction n with
  | zero => simp [oddPulse]
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := oddPulse_mem n hx hx'
    have hb : x * (1 - oddPulse n x) ≤ x * (1 - oddPulse n x ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hx
    have hs : oddPulse n x ≤ oddPulse (n+1) x := by
      rw [oddPulse]
      linarith [mul_nonneg hx (sub_nonneg.mpr h₂)]
    have hu := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hs 1) hx)
      (Nat.cast_nonneg (α := ℝ) (n+1))
    rw [Nat.cast_add, Nat.cast_one] at hu ⊢
    apply hu.trans
    rw [oddPulse]
    linarith

variable {ι : Type} [Fintype ι]

def trigSmall (f : ℝ → ℝ) (ω ν : ι → ℝ) (A a : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ A → |∑ i, ν i * f (t * ω i)| ≤ a

lemma trigSmall_shift {ω ν : ι → ℝ} {A a : ℝ} (h : ℝ) :
    (trigSmall sin ω ν (A + |h|) a →
      trigSmall cos ω (fun i => ν i * sin (h * ω i)) A a) ∧
    (trigSmall cos ω ν (A + |h|) a →
      trigSmall sin ω (fun i => ν i * sin (h * ω i)) A a) := by
  constructor <;> intro hB t ht
  · have ha := hB (h + t) ((abs_add_le _ _).trans (by linarith))
    have hb := hB (h - t) ((abs_sub _ _).trans (by linarith))
    have he : 2 * (∑ i, ν i * sin (h * ω i) * cos (t * ω i)) =
        (∑ i, ν i * sin ((h + t) * ω i)) + (∑ i, ν i * sin ((h - t) * ω i)) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [add_mul, sub_mul, sin_add, sin_sub]; ring
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith
  · have ha := hB (h + t) ((abs_add_le _ _).trans (by linarith))
    have hb := hB (h - t) ((abs_sub _ _).trans (by linarith))
    have he : 2 * (∑ i, ν i * sin (h * ω i) * sin (t * ω i)) =
        (∑ i, ν i * cos ((h - t) * ω i)) - (∑ i, ν i * cos ((h + t) * ω i)) := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by rw [sub_mul, add_mul, cos_sub, cos_add]; ring
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith

lemma trigSmall_mono {ω ν : ι → ℝ} {A a B b : ℝ} {f : ℝ → ℝ}
    (hf : trigSmall f ω ν B b) (hA : A ≤ B) (ha : b ≤ a) : trigSmall f ω ν A a :=
  fun t ht => (hf t (ht.trans hA)).trans ha

lemma trigSmall_step {ω ν : ι → ℝ} {A a : ℝ} (f : ℝ → ℝ) (n : ℕ) (h : ℝ)
    (h₁ : trigSmall f ω (fun i => ν i * oddPulse n (sin (h * ω i))) A (a/2))
    (h₂ : trigSmall f ω (fun i => ν i * sin (h * ω i)) A (a/2))
    (h₃ : trigSmall f ω (fun i =>
        ν i * oddPulse n (sin (h * ω i)) * oddPulse n (sin (h * ω i)) *
          sin (h * ω i)) A (a/2)) :
    trigSmall f ω (fun i => ν i * oddPulse (n+1) (sin (h * ω i))) A a := by
  intro t ht
  specialize h₁ t ht
  specialize h₂ t ht
  specialize h₃ t ht
  have he : (∑ i, ν i * oddPulse (n+1) (sin (h * ω i)) * f (t * ω i)) =
      (∑ i, ν i * oddPulse n (sin (h * ω i)) * f (t * ω i)) +
      ((∑ i, ν i * sin (h * ω i) * f (t * ω i)) -
       (∑ i, ν i * oddPulse n (sin (h * ω i)) * oddPulse n (sin (h * ω i)) *
         sin (h * ω i) * f (t * ω i))) / 2 := by
    rw [← sum_sub_distrib, div_eq_mul_inv, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [oddPulse]; ring
  rw [he]
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

/-- A dimension-independent loss of precision suffices after multiplication by the filter. -/
lemma trigSmall_oddPulse (n : ℕ) (h : ℝ) (A a : ℝ) (hA : 0 ≤ A) (ha : 0 < a) :
    ∃ W ε : ℝ, 0 < W ∧ 0 < ε ∧ ∀ {ι : Type} [Fintype ι] (ω ν : ι → ℝ),
      (trigSmall sin ω ν W ε →
        trigSmall cos ω (fun i => ν i * oddPulse n (sin (h * ω i))) A a) ∧
      (trigSmall cos ω ν W ε →
        trigSmall sin ω (fun i => ν i * oddPulse n (sin (h * ω i))) A a) := by
  induction n generalizing A a with
  | zero =>
    refine ⟨1, 1, one_pos, one_pos, ?_⟩
    intro ι _ ω ν
    constructor <;> intro _ t _ <;> simpa [oddPulse] using ha.le
  | succ n ih =>
    obtain ⟨W, ε, hW, he, hfirst⟩ := ih (A + |h|) (a/2) (by positivity) (by positivity)
    obtain ⟨U, b, hU, hb, hsecond⟩ := ih W ε hW.le he
    refine ⟨max (A + |h|) (max W U), min (a/2) (min ε b), ?_, ?_, ?_⟩
    · exact lt_of_lt_of_le hU ((le_max_right _ _).trans (le_max_right _ _))
    · positivity
    intro ι _ ω ν
    have hle : A ≤ A + |h| := le_add_of_nonneg_right (abs_nonneg _)
    constructor
    · intro hin
      apply trigSmall_step
      · exact trigSmall_mono ((hfirst ω ν).1
          (trigSmall_mono hin ((le_max_left _ _).trans (le_max_right _ _))
            ((min_le_right _ _).trans (min_le_left _ _)))) hle le_rfl
      · exact (trigSmall_shift h).1 (trigSmall_mono hin (le_max_left _ _) (min_le_left _ _))
      · apply (trigSmall_shift h).1
        apply (hfirst ω _).2
        exact (hsecond ω ν).1 (trigSmall_mono hin
          ((le_max_right _ _).trans (le_max_right _ _))
          ((min_le_right _ _).trans (min_le_right _ _)))
    · intro hin
      apply trigSmall_step
      · exact trigSmall_mono ((hfirst ω ν).2
          (trigSmall_mono hin ((le_max_left _ _).trans (le_max_right _ _))
            ((min_le_right _ _).trans (min_le_left _ _)))) hle le_rfl
      · exact (trigSmall_shift h).2 (trigSmall_mono hin (le_max_left _ _) (min_le_left _ _))
      · apply (trigSmall_shift h).2
        apply (hfirst ω _).1
        exact (hsecond ω ν).2 (trigSmall_mono hin
          ((le_max_right _ _).trans (le_max_right _ _))
          ((min_le_right _ _).trans (min_le_right _ _)))
end Hubbard.GraphPair.Reflect.Extended.Triplet
