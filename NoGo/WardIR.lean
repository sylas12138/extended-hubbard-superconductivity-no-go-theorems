module

public import NoGo.WardCharge
public import Mathlib.Data.EReal.Operations
public import Mathlib.Order.LiminfLimsup

@[expose] public section

/-!
# Infrared limits of one-sided bounds

All limsups here take values in EReal. Thus an upper bound does not
silently assume or prove any lower bound. Use x = max(1,|n|) / L.
-/

noncomputable section
namespace Hubbard.Ward
open Filter Topology

def LogBound (C x r : ℝ) : Prop :=
  0 < x ∧ (x ≤ 1/16 → r ≤ C / (1 + Real.log (1/x)))

theorem LogBound.transfer {C x rs rc : ℝ} (b : LogBound C x rs)
    (h : rc ≤ 4 * rs) : LogBound (4 * C) x rc := by
  refine ⟨b.1, fun hx => h.trans ?_⟩
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (b.2 hx) (by norm_num)

theorem LogBound.uniform (C : ℝ) (hC : 0 ≤ C)
    (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x r, LogBound C x r → x < δ → r ≤ ε := by
  refine ⟨min (1/16) (Real.exp (-(C/ε))), lt_min (by norm_num) (Real.exp_pos _), ?_⟩
  intro x r hr hx
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hx
  have hpos := hr.1
  have hl := Real.log_le_log hpos h2.le
  rw [Real.log_exp] at hl
  have hlog : C / ε ≤ Real.log (1 / x) := by
    rw [one_div, Real.log_inv]
    linarith
  have hden : 0 < 1 + Real.log (1 / x) := by
    linarith only [(div_nonneg hC he.le).trans hlog]
  exact (hr.2 h1.le).trans ((div_le_iff₀ hden).mpr (by
    linarith only [(div_le_iff₀ he).mp hlog, he]))

theorem single_IR {ι : Type*} {l : Filter ι} [l.NeBot] {C : ℝ}
    (hC : 0 ≤ C) {x r : ι → ℝ} (hx : Tendsto x l (𝓝 0))
    (h : ∀ᶠ i in l, LogBound C (x i) (r i)) :
    limsup (fun i => (r i : EReal)) l ≤ 0 := by
  apply EReal.le_of_forall_lt_iff_le.mp
  intro ε he
  obtain ⟨δ,hd,b⟩ := LogBound.uniform C hC ε (by exact_mod_cast he)
  apply limsup_le_of_le (h := ?_)
  filter_upwards [h, hx.eventually (gt_mem_nhds hd)] with i hi hδ
  exact EReal.coe_le_coe (b _ _ hi hδ)

/-- First take the thermodynamic limsup at a fixed nonzero (or zero)
wavevector. Then take the infrared limsup. Neither convergence nor a
lower bound on the response is assumed. -/
theorem iterated_IR {ι κ : Type*} {l : Filter ι} [l.NeBot]
    {m : Filter κ} [m.NeBot] {C : ℝ} (hC : 0 ≤ C)
    {q : ι → ℝ} {x r : ι → κ → ℝ} (hq : Tendsto q l (𝓝 0))
    (hx : ∀ᶠ i in l, Tendsto (x i) m (𝓝 (q i)))
    (h : ∀ᶠ i in l, ∀ᶠ k in m, LogBound C (x i k) (r i k)) :
    limsup (fun i => limsup (fun k => (r i k : EReal)) m) l ≤ 0 := by
  apply EReal.le_of_forall_lt_iff_le.mp
  intro ε he
  obtain ⟨δ,hd,b⟩ := LogBound.uniform C hC ε (by exact_mod_cast he)
  apply limsup_le_of_le (h := ?_)
  filter_upwards [h, hx, hq.eventually (gt_mem_nhds hd)] with i hi ht hδ
  apply limsup_le_of_le (h := ?_)
  filter_upwards [hi, ht.eventually (gt_mem_nhds hδ)] with k hk hδk
  exact EReal.coe_le_coe (b _ _ hk hδk)

def finiteCut (L n : ℕ) : ℝ := (max 1 (n : ℝ)) / L

/-- The discrete probe uses frequencies |q|/(2π)=n/L. -/
theorem finiteCut_tendsto {ι : Type*} {m : Filter ι}
    {L n : ι → ℕ} {q : ℝ} (hq : 0 ≤ q)
    (hL : Tendsto L m atTop)
    (hn : Tendsto (fun i => (n i : ℝ) / L i) m (𝓝 q)) :
    Tendsto (fun i => finiteCut (L i) (n i)) m (𝓝 q) := by
  have h : Tendsto (fun i => (1 : ℝ) / L i) m (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hL)
  have h' := h.max hn
  rw [max_eq_right hq] at h'
  apply h'.congr'
  exact Eventually.of_forall fun i =>
    max_div_div_right (by positivity : (0:ℝ) ≤ L i) (1:ℝ) (n i)

#print axioms single_IR
#print axioms iterated_IR

end Hubbard.Ward
