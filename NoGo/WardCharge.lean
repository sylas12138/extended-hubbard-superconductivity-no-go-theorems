module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Finite-volume charge/spin comparison

Part of the formal audit of manybody-lab PR 104, §7. Both partitions on the
diagonal must have the same path index and measure as the mixed one. With a
canonical projection the index includes a *common* number block. For the
grand canonical ensemble each amplitude is a single unprojected trace.
-/

noncomputable section
namespace Hubbard.Ward
open Filter Topology

/-- Real part of the mixed Gram entry for a finite set of paths. -/
def pairSum {ι : Type} [Fintype ι] (a b : ι → ℂ) : ℝ :=
  (∑ i, a i * star (b i)).re

/-- Diagonal Gram entry. Measure factors can be included as square roots
in the amplitudes. -/
def selfSum {ι : Type} [Fintype ι] (a : ι → ℂ) : ℝ := ∑ i, ‖a i‖ ^ 2

theorem path_cauchy {ι : Type} [Fintype ι] (a b : ι → ℂ) :
    pairSum a b ^ 2 ≤ selfSum a * selfSum b := by
  have hb : |pairSum a b| ≤ ∑ i, ‖a i‖ * ‖b i‖ := by
    apply le_trans (Complex.abs_re_le_norm _)
    simpa only [norm_mul, norm_star] using
      norm_sum_le (Finset.univ : Finset ι) (fun i => a i * star (b i))
  exact (sq_le_sq.mpr (hb.trans (le_abs_self _))).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun i => ‖b i‖))

/-- Approximation by common finite-path sums. The approximation dimension
is allowed to grow without a uniform bound. -/
structure MatchedPaths (Zpm Zpp Zmm : ℝ) where
  paths : ℕ → Type
  fin : ∀ k, Fintype (paths k)
  a : ∀ k, paths k → ℂ
  b : ∀ k, paths k → ℂ
  mixed : Tendsto (fun k => @pairSum _ (fin k) (a k) (b k)) atTop (𝓝 Zpm)
  plus : Tendsto (fun k => @selfSum _ (fin k) (a k)) atTop (𝓝 Zpp)
  minus : Tendsto (fun k => @selfSum _ (fin k) (b k)) atTop (𝓝 Zmm)

theorem MatchedPaths.compare {Zpm Zpp Zmm : ℝ}
    (p : MatchedPaths Zpm Zpp Zmm) : Zpm ^ 2 ≤ Zpp * Zmm := by
  apply le_of_tendsto_of_tendsto (p.mixed.pow 2) (p.plus.mul p.minus)
  exact Eventually.of_forall fun k => @path_cauchy _ (p.fin k) _ _

def free (β : ℝ) (Z : ℝ → ℝ) (t : ℝ) := -(Real.log (Z t)) / β

/-- Symmetric free energy curvature, with the derivative taken at finite
volume before all thermodynamic or infrared limits. -/
def quotient (F : ℝ → ℝ) (t : ℝ) := (F t + F (-t) - 2 * F 0) / t ^ 2

def Curvature (F : ℝ → ℝ) (r : ℝ) : Prop :=
  Tendsto (quotient F) (𝓝[≠] (0 : ℝ)) (𝓝 r)

/-- Factor of four from the *spin angle* -2t. No evenness of either
partition is needed, since the inequalities at ±t can be added. -/
theorem factor_four {Fc Fs : ℝ → ℝ} {rc rs : ℝ}
    (heq : Fc 0 = Fs 0) (h : ∀ t : ℝ, Fc t + Fc (-t) ≤ 2 * Fs (-2 * t))
    (hc : Curvature Fc rc) (hs : Curvature Fs rs) : rc ≤ 4 * rs := by
  have ht : Tendsto (fun t : ℝ => (-2 : ℝ) * t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((tendsto_const_nhds (x := (-2 : ℝ))).mul
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_ne_zero (by norm_num) (show t ≠ 0 from ht)
  unfold Curvature at hc hs
  apply le_of_tendsto_of_tendsto hc (tendsto_const_nhds.mul (hs.comp ht))
  filter_upwards [self_mem_nhdsWithin] with t ht0
  have htt : t ≠ 0 := ht0
  have neg := h (-t)
  rw [neg_neg, mul_neg] at neg
  change quotient Fc t ≤ 4 * quotient Fs (-2 * t)
  unfold quotient
  rw [heq, show 4 * ((Fs (-2 * t) + Fs (-(-2 * t)) - 2 * Fs 0) / (-2 * t)^2) =
      (Fs (-2 * t) + Fs (-(-2 * t)) - 2 * Fs 0) / t^2 by field_simp; ring]
  exact div_le_div_of_nonneg_right (by linarith only [neg, h t]) (sq_nonneg _)

theorem log_compare {Zc Zs : ℝ → ℝ} {β : ℝ}
    (hb : 0 < β) (hc : ∀ t, 0 < Zc t) (hs : ∀ t, 0 < Zs t)
    (h : ∀ t, Zs (-2 * t) ^ 2 ≤ Zc t * Zc (-t)) (t : ℝ) :
    free β Zc t + free β Zc (-t) ≤ 2 * free β Zs (-2 * t) := by
  have hl := Real.log_le_log (sq_pos_of_pos (hs _)) (h t)
  rw [Real.log_pow, Real.log_mul (hc _).ne' (hc _).ne'] at hl
  norm_num at hl
  unfold free
  rw [← add_div, ← mul_div_assoc, neg_mul]
  exact div_le_div_of_nonneg_right (by linarith) hb.le

theorem charge_spin_of_compare {Zc Zs : ℝ → ℝ} {β rc rs : ℝ}
    (hb : 0 < β) (hc : ∀ t, 0 < Zc t) (hs : ∀ t, 0 < Zs t)
    (h0 : Zc 0 = Zs 0) (rep : ∀ t, Zs (-2 * t) ^ 2 ≤ Zc t * Zc (-t))
    (fc : Curvature (free β Zc) rc) (fs : Curvature (free β Zs) rs) :
    rc ≤ 4 * rs :=
  factor_four (by simp only [free, h0]) (log_compare hb hc hs rep) fc fs

theorem charge_spin {Zc Zs : ℝ → ℝ} {β rc rs : ℝ}
    (hb : 0 < β) (hc : ∀ t, 0 < Zc t) (hs : ∀ t, 0 < Zs t)
    (h0 : Zc 0 = Zs 0) (rep : ∀ t, MatchedPaths (Zs (-2 * t)) (Zc t) (Zc (-t)))
    (fc : Curvature (free β Zc) rc) (fs : Curvature (free β Zs) rs) :
    rc ≤ 4 * rs :=
  charge_spin_of_compare hb hc hs h0 (fun t => (rep t).compare) fc fs

#print axioms charge_spin

end Hubbard.Ward
