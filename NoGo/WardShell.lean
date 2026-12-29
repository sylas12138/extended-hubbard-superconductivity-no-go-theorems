module

public import NoGo.WardHilbert
public import NoGo.WardIR
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-!
# Positive x faces suffice

A shell uses x-frequency ±r and y-frequency ±m with 1 ≤ m ≤ r. Both
choices of each sign are included. This is a subfamily of the proposed
test functions for which one obtains the same logarithmic power.
-/

noncomputable section
namespace Hubbard.Ward
open Finset

abbrev Shell (u v : ℕ) := ↥(Icc u v)
abbrev Wave (u v : ℕ) := Σ r : Shell u v, Bool × Bool × Fin r.val

variable {u v : ℕ}

def harmonicBand (u v : ℕ) : ℝ := ∑ r ∈ Icc u v, 1 / (r : ℝ)

def rad (i : Wave u v) : ℕ := i.1.val
theorem rad_lo (i : Wave u v) : u ≤ rad i := (mem_Icc.mp i.1.property).1
theorem rad_hi (i : Wave u v) : rad i ≤ v := (mem_Icc.mp i.1.property).2

def amp (r : ℕ) : ℝ := Real.sqrt (1 / (r : ℝ)^3)
theorem amp_sq (r : ℕ) : amp r ^ 2 = 1 / (r : ℝ)^3 :=
  Real.sq_sqrt (by positivity)

theorem wave_sum (u v : ℕ) (f : ℕ → ℝ) :
    ∑ i : Wave u v, f (rad i) = ∑ r ∈ Icc u v, 4 * r * f r := by
  rw [Fintype.sum_sigma, ← Finset.sum_attach (Icc u v)]
  change (∑ r : Shell u v, ∑ _b : Bool × Bool × Fin r.val, f r.val) = ∑ r : Shell u v, 4 * (r.val : ℝ) * f r.val
  refine sum_congr rfl fun r _ => ?_
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem wave_sq (hu : 1 ≤ u) :
    ∑ i : Wave u v, 1 / (rad i : ℝ)^2 = 4 * harmonicBand u v := by
  rw [wave_sum u v (fun r => 1 / (r : ℝ)^2), harmonicBand, mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have h : (0:ℝ) < r := by exact_mod_cast (show 0 < r from hu.trans (mem_Icc.mp hr).1)
  field_simp

def triangle (r s : ℕ) : ℝ := if s ≤ r then 1/(r:ℝ)^2 else 0

theorem triangle_cost (hu : 1 ≤ u) :
    ∑ r ∈ Icc u v, ∑ s ∈ Icc u v, triangle r s ≤ harmonicBand u v := by
  refine sum_le_sum fun r hr => ?_
  have h : 0 < r := hu.trans (mem_Icc.mp hr).1
  have h' : (0:ℝ) < r := by exact_mod_cast h
  unfold triangle
  rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
  have hsub : {s ∈ Icc u v | s ≤ r} ⊆ Icc 1 r := by
    intro s hs
    obtain ⟨hs,h'⟩ := mem_filter.mp hs
    exact mem_Icc.mpr ⟨hu.trans (mem_Icc.mp hs).1, h'⟩
  have hc := card_le_card hsub
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  refine (mul_le_mul_of_nonneg_right (show (({s ∈ Icc u v | s ≤ r}.card : ℕ) : ℝ) ≤ r from by exact_mod_cast hc)
    (by positivity : 0 ≤ 1/(r:ℝ)^2)).trans ?_
  exact le_of_eq (by field_simp)

def crossMin (A : ℝ) (r s : ℕ) : ℝ :=
  min (amp r ^ 2 * (A / s)) (amp s ^ 2 * (A / r))

theorem per_pair {A : ℝ} (hA : 0 ≤ A) {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    4 * (r:ℝ) * (4 * (s:ℝ) * crossMin A r s) ≤
      16 * A * (triangle r s + triangle s r) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  unfold crossMin
  rw [amp_sq,amp_sq]
  have tn (x y : ℕ) : 0 ≤ triangle x y := by
    unfold triangle
    split <;> positivity
  rcases le_total s r with h|h
  · refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) (by positivity)).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (tn s r)) (by positivity))
    rw [triangle,ite_eq_left h]
    exact le_of_eq (by field_simp; ring)
  · refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) (by positivity)).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (tn r s)) (by positivity))
    rw [triangle,ite_eq_left h]
    exact le_of_eq (by field_simp; ring)

theorem cross_sum {A : ℝ} (hA : 0 ≤ A) (hu : 1 ≤ u) :
    (∑ i : Wave u v, ∑ j : Wave u v, crossMin A (rad i) (rad j)) ≤
    32 * A * harmonicBand u v := by
  rw [wave_sum u v (fun r => ∑ j : Wave u v, crossMin A r (rad j))]
  simp_rw [wave_sum u v (crossMin A _), Finset.mul_sum]
  refine (sum_le_sum fun r hr => sum_le_sum fun s hs =>
    per_pair hA (hu.trans (mem_Icc.mp hr).1) (hu.trans (mem_Icc.mp hs).1)).trans ?_
  simp only [← mul_sum, Finset.sum_add_distrib]
  have h := triangle_cost (v:=v) hu
  have h' : (∑ r ∈ Icc u v, ∑ s ∈ Icc u v, triangle s r) ≤ harmonicBand u v := by
    rw [Finset.sum_comm]
    exact h
  refine (mul_le_mul_of_nonneg_left (add_le_add h h') (by positivity : 0 ≤ 16 * A)).trans ?_
  exact le_of_eq (by ring)

theorem cost_bound {V E : Type} [Fintype E] (G : Links V E)
    (f : Wave u v → V → ℂ) {A : ℝ} (hA : 0 ≤ A) (hu : 1 ≤ u)
    (grad : ∀ i, sqL (G.d (f i)) ≤ A / rad i) :
    G.pairCost f (fun i => amp (rad i)) ≤ 32 * A * harmonicBand u v := by
  apply le_trans _ (cross_sum hA hu)
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    min_le_min (mul_le_mul_of_nonneg_left (grad j) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (grad i) (sq_nonneg _))

theorem harmonic_lower (hu : 1 ≤ u) (hv : 2*u ≤ v) :
    (1:ℝ)/2 ≤ harmonicBand u v := by
  have hp : (0:ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have hcard : (v:ℝ) ≤ 2 * (#(Icc u v) : ℝ) := by
    rw [Nat.card_Icc]
    exact_mod_cast (show v ≤ 2 * (v+1-u) by omega)
  have h : (∑ _r ∈ Icc u v, (1:ℝ)/v) ≤ harmonicBand u v := by
    refine sum_le_sum fun r hr => ?_
    have hr0 : (0:ℝ) < r := by exact_mod_cast (show 0 < r from hu.trans (mem_Icc.mp hr).1)
    exact one_div_le_one_div_of_le hr0 (by exact_mod_cast (mem_Icc.mp hr).2)
  rw [sum_const, nsmul_eq_mul,← mul_div_assoc,mul_one] at h
  exact le_trans ((le_div_iff₀ hp).mpr (by linarith)) h

theorem harmonic_log (hu : 1 ≤ u) (hv : u ≤ v) :
    Real.log ((v:ℝ)+1) - Real.log u ≤ harmonicBand u v := by
  have he := Finset.sum_Icc_sub hv (fun r => Real.log (r:ℝ))
  simp only [Nat.cast_add,Nat.cast_one] at he
  rw [← he]
  refine sum_le_sum fun r hr => ?_
  have hp : (0:ℝ) < r := by exact_mod_cast (show 0 < r from hu.trans (mem_Icc.mp hr).1)
  rw [← Real.log_div (by positivity) hp.ne']
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  exact le_of_eq (by field_simp; ring)

theorem infrared_log {L : ℕ} (hu : 1 ≤ u) (hL : 16*u ≤ L) :
    1 + Real.log ((L : ℝ) / u) ≤ 17 * harmonicBand u (L/8) := by
  have hp : (0:ℝ) < u := by exact_mod_cast (show 0 < u from hu)
  have hl : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hscale : (L:ℝ) ≤ 8 * (((L/8 : ℕ) : ℝ) + 1) := by
    exact_mod_cast (show L ≤ 8 * (L / 8 + 1) by omega)
  have h := Real.log_le_log hl hscale
  rw [Real.log_mul (by norm_num) (by positivity)] at h
  rw [Real.log_div hl.ne' hp.ne']
  linarith only [h, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8),
    harmonic_log (v:=L/8) hu (by omega), harmonic_lower (v:=L/8) hu (by omega)]

#print axioms cost_bound
#print axioms infrared_log

end Hubbard.Ward
