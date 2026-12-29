module
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace Hubbard.Euler
open NormedSpace Filter Topology

/-! A norm convergence theorem for positive finite path approximants.
The approximating maps may fail to commute with their limit generator. -/

variable {A : Type} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
lemma power_error (x y : A) {r : ℝ} (hr : 1 ≤ r) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (n : ℕ) : ‖x^n - y^n‖ ≤ n * ‖x-y‖ * r^n := by
  have hp := le_trans zero_le_one hr
  induction n with
  | zero => simp
  | succ n ih =>
    have hl : ‖y^n‖ ≤ r^n := (norm_pow_le y n).trans (pow_le_pow_left₀ (norm_nonneg _) hy _)
    have he : x^(n+1) - y^(n+1) = (x^n - y^n)*x + y^n*(x-y) := by
      rw [pow_succ, pow_succ, sub_mul, mul_sub]
      abel
    rw [he, Nat.cast_succ, pow_succ]
    apply le_trans (norm_add_le _ _)
    apply le_trans (add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul ih hx (norm_nonneg _) (by positivity))) ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hl (norm_nonneg _))))
    nlinarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ r^n * ‖x-y‖ by positivity)]

omit [CompleteSpace A] in
lemma bound {u : ℕ → A} {a : A}
    (h : Tendsto (fun n : ℕ => (n:ℝ) • (u n - 1)) atTop (𝓝 a)) :
    ∀ᶠ n : ℕ in atTop, ‖u n‖ ≤ Real.exp ((‖a‖+1) / n) := by
  filter_upwards [h.norm.eventually (gt_mem_nhds (show ‖a‖ < ‖a‖ + 1 by linarith)),
    eventually_gt_atTop 0] with n hn hn'
  have hpos : (0:ℝ) < n := by exact_mod_cast hn'
  have hd : ‖u n - 1‖ ≤ (‖a‖ + 1)/n := by
    rw [le_div_iff₀ hpos, mul_comm]
    simpa only [norm_smul, Real.norm_natCast] using hn.le
  calc
    _ = ‖u n - 1 + 1‖ := by simp
    _ ≤ ‖u n - 1‖ + ‖(1:A)‖ := norm_add_le _ _
    _ ≤ (‖a‖ + 1)/n + 1 := by rw [norm_one]; gcongr
    _ ≤ _ := Real.add_one_le_exp _

theorem power_limit {u : ℕ → A} {a : A}
    (h : Tendsto (fun n : ℕ => (n:ℝ) • (u n - 1)) atTop (𝓝 a)) :
    Tendsto (fun n => (u n)^n) atTop (𝓝 (exp a)) := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  let v : ℕ → A := fun n => exp ((n:ℝ)⁻¹ • a)
  have hvs : Tendsto (fun n : ℕ => (n:ℝ) • (v n - 1)) atTop (𝓝 a) := by
    have hder := (hasDerivAt_exp_smul_const a (0:ℝ)).tendsto_slope_zero_right
    have hlim : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[>] 0) :=
      tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
    simpa [v, Function.comp_def] using hder.comp hlim
  have hsmall : Tendsto (fun n => n * ‖u n - v n‖ * Real.exp (‖a‖+1)) atTop (𝓝 0) := by
    simpa only [← smul_sub, sub_sub_sub_cancel_right, sub_self, norm_zero, zero_mul,
      norm_smul, Real.norm_natCast] using (h.sub hvs).norm.mul_const (Real.exp (‖a‖+1))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsmall
  filter_upwards [bound h,bound hvs,eventually_gt_atTop 0] with n hu hv hn
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  have he : v n ^ n = exp a := by
    rw [show v n = exp ((n:ℝ)⁻¹ • a) from rfl, ← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, mul_inv_cancel₀ hn0, one_smul]
  have hr : 1 ≤ Real.exp ((‖a‖+1) / n) := Real.one_le_exp_iff.mpr (by positivity)
  have ht := power_error _ _ hr hu hv n
  rw [he, ← Real.exp_natCast_mul, mul_div_cancel₀ _ hn0] at ht
  exact ht

/-- In particular an arbitrary quadratic correction, even one which does
not commute with the linear term, leaves the exponential limit unchanged. -/
theorem quadratic (a b : A) :
    Tendsto (fun n : ℕ => (1 + (n:ℝ)⁻¹ • a + ((n:ℝ)⁻¹)^2 • b)^n) atTop (𝓝 (exp a)) := by
  apply power_limit
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ => a + (n:ℝ)⁻¹ • b) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x:=a) (f:=atTop (α:=ℕ))).add (hi.smul_const b)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  simp only [add_assoc, add_sub_cancel_left, smul_add, smul_smul, mul_inv_cancel₀ hn0,
    one_smul, sq, ← mul_assoc, one_mul]

end Hubbard.Euler

