module
public import NoGo.TripletOddApprox
@[expose] public section
/-! # Odd-to-even transfer for signed finite measures with positive frequencies -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset Real

/-- Quantitative pointwise error. The last term is charged to the first absolute moment. -/
lemma oddPulse_remainder {δ M T w s : ℝ} {n : ℕ}
    (hδ : 0 < δ) (hM : 0 < M) (hT : 0 ≤ T) (hw : 0 ≤ w) (hs : |s| ≤ T)
    (hn : 0 < (n : ℝ)) (hn' : 8*T*M ≤ δ*n) :
    |(1 - cos (s*w)) * (1 - oddPulse n (sin (π/(2*M)*w)))| ≤ δ/4 + 4/M*w := by
  rw [abs_mul]
  by_cases h : w ≤ M
  · have hu : π/(2*M)*w ≤ π/2 := by
      calc
        _ ≤ π/(2*M)*M := mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by field_simp
    have hu₀ : 0 ≤ π/(2*M)*w := by positivity
    have hu₁ : w ≤ M * sin (π/(2*M)*w) := by
      calc
        _ = M * (2/π * (π/(2*M)*w)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_sin hu₀ hu) hM.le
    have hx := sin_nonneg_of_nonneg_of_le_pi hu₀ (hu.trans (by linarith [pi_pos]))
    have hx' := sin_le_one (π/(2*M)*w)
    have hp := (oddPulse_mem n hx hx').2
    have he := oddPulse_error n hx hx'
    have hc : |1 - cos (s*w)| ≤ T*w := by
      calc
        _ ≤ |s*w| := by simpa using abs_cos_sub_cos_le 0 (s*w)
        _ ≤ _ := by rw [abs_mul, abs_of_nonneg hw]; exact mul_le_mul_of_nonneg_right hs hw
    rw [abs_of_nonneg (sub_nonneg.mpr hp)]
    calc
      _ ≤ T * (M * sin (π/(2*M)*w)) * (1 - oddPulse n (sin (π/(2*M)*w))) :=
        mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_left hu₁ hT))
          (sub_nonneg.mpr hp)
      _ ≤ δ / 4 := by
        apply le_of_mul_le_mul_left _ hn
        linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ T*M by positivity), hn']
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hc : |1 - cos (s*w)| ≤ 2 := by
      linarith [abs_sub (1:ℝ) (cos (s*w)), abs_cos_le_one (s*w), abs_one (α := ℝ)]
    have hp : |1 - oddPulse n (sin (π/(2*M)*w))| ≤ 2 := by
      linarith [abs_sub (1:ℝ) (oddPulse n (sin (π/(2*M)*w))),
        oddPulse_abs n (abs_sin_le_one (π/(2*M)*w)), abs_one (α := ℝ)]
    calc
      _ ≤ 2 * 2 := mul_le_mul hc hp (abs_nonneg _) (by norm_num)
      _ = 4/M*M := by field_simp; ring
      _ ≤ 4/M*w := mul_le_mul_of_nonneg_left (le_of_not_ge h) (by positivity)
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- The required time radius and sine accuracy depend only on the prescribed final
accuracy, the absolute first moment bound, and the target time radius. -/
theorem odd_filter_uniform (δ M₀ T : ℝ) (hδ : 0 < δ) (hM : 0 ≤ M₀) (hT : 0 ≤ T) :
    ∃ W ε : ℝ, 0 < W ∧ 0 < ε ∧ ∀ {ι : Type} [Fintype ι] (ω ν : ι → ℝ),
      (∀ i, 0 ≤ ω i) → (∑ i, |ν i|) ≤ 1 → (∑ i, |ν i| * ω i) ≤ M₀ →
      (∀ t : ℝ, |t| ≤ W → |∑ i, ν i * Real.sin (t * ω i)| ≤ ε) →
      ∀ s : ℝ, |s| ≤ T → |∑ i, ν i * (1 - Real.cos (s * ω i))| ≤ δ := by
  let M := 1 + 16 * M₀ / δ
  have hm : 0 < M := by unfold M; positivity
  have htail : 4 / M * M₀ ≤ δ / 4 := by
    have hbig : 16 * M₀ ≤ M * δ := by
      unfold M
      rw [add_mul, div_mul_cancel₀ _ hδ.ne']
      linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hm]
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (8*T*M/δ)
  have hn₀ : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  have hn' : 8*T*M ≤ δ*n := by linarith [(div_lt_iff₀ hδ).mp hn]
  let h := π/(2*M)
  obtain ⟨W,ε,hW,hε,hf⟩ := trigSmall_oddPulse n h T (δ/4) hT (by positivity)
  refine ⟨W,ε,hW,hε,?_⟩
  intro ι _ ω ν hw hv hmoment hsin s hs
  let p (i : ι) := oddPulse n (sin (h * ω i))
  have hcos := (hf ω ν).1 hsin
  have h₀ : |∑ i, ν i * p i| ≤ δ / 4 := by
    simpa [p] using hcos 0 (by simpa)
  have h₁ : |∑ i, ν i * p i * cos (s * ω i)| ≤ δ / 4 := hcos s hs
  have h₂ : |∑ i, ν i * ((1 - cos (s * ω i)) * (1 - p i))| ≤ δ / 2 := by
    calc
      _ ≤ ∑ i, |ν i * ((1 - cos (s * ω i)) * (1 - p i))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (δ/4 * |ν i| + 4/M * (|ν i| * ω i)) := by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        apply (mul_le_mul_of_nonneg_left
          (oddPulse_remainder hδ hm hT (hw i) hs hn₀ hn') (abs_nonneg (ν i))).trans
        exact le_of_eq (by ring)
      _ ≤ δ / 2 := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        linarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ δ/4 by positivity),
          mul_le_mul_of_nonneg_left hmoment (show 0 ≤ 4/M by positivity)]
  have he : (∑ i, ν i * (1 - cos (s * ω i))) =
      (∑ i, ν i * p i) - (∑ i, ν i * p i * cos (s * ω i)) +
      (∑ i, ν i * ((1 - cos (s * ω i)) * (1 - p i))) := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he]
  rw [abs_le] at h₀ h₁ h₂ ⊢
  constructor <;> linarith

end Hubbard.GraphPair.Reflect.Extended.Triplet
