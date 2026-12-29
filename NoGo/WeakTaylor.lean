module
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Normalized Taylor coefficients along moving directions

This limit is valid for an arbitrary real analytic map between normed
spaces. In particular the ambient map need not be complex analytic.
-/

noncomputable section
namespace Hubbard.Ward.Geometry
open NormedSpace Filter Topology Finset
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : E → F} {p : FormalMultilinearSeries ℝ E F} {x : E}
variable {ι : Type*} {l : Filter ι} {s : ι → ℝ} {u : ι → E} {a : E}

def coeff (p : FormalMultilinearSeries ℝ E F) (n : ℕ) (z : E) := p n fun _ => z

theorem coeff_smul (n : ℕ) (s : ℝ) (z : E) :
    coeff p n (s • z) = s^n • coeff p n z := by
  simpa only [prod_const,card_univ,Fintype.card_fin,coeff] using
    (p n).map_smul_univ (fun _ => s) (fun _ => z)

theorem coeff_limit (n : ℕ) (hu : Tendsto u l (𝓝 a)) :
    Tendsto (fun i => coeff p n (u i)) l (𝓝 (coeff p n a)) :=
  ((p n).coe_continuous.tendsto (fun _ => a)).comp
    (show Tendsto (fun i (_ : Fin n) => u i) l (𝓝 (fun _ => a)) from
      tendsto_pi_nhds.mpr fun _ => hu)

theorem taylor_remainder (h : HasFPowerSeriesAt f p x) (n : ℕ)
    (hs : Tendsto s l (𝓝 0)) (hn : ∀ᶠ i in l, s i ≠ 0)
    (hu : Tendsto u l (𝓝 a)) :
    Tendsto (fun i => (s i ^ n)⁻¹ • (f (x + s i • u i) -
      p.partialSum (n+1) (s i • u i))) l (𝓝 0) := by
  obtain ⟨C,hC⟩ := (h.isBigO_sub_partialSum_pow (n+1)).bound
  have hsu := hs.smul hu
  rw [zero_smul] at hsu
  have hb : Tendsto (fun i => C * ‖s i‖ * ‖u i‖ ^ (n+1)) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=C) |>.mul hs.norm).mul (hu.norm.pow (n+1))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [hn,hsu.eventually hC] with i hi hb
  rw [norm_smul,norm_inv,norm_pow]
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (‖s i‖ ^ n)⁻¹)).trans
  rw [norm_pow,norm_norm,norm_smul,mul_pow,pow_succ ‖s i‖]
  have hsi := norm_ne_zero_iff.mpr hi
  exact le_of_eq (by field_simp)

theorem taylor_coefficient (h : HasFPowerSeriesAt f p x) (n : ℕ)
    (hs : Tendsto s l (𝓝 0)) (hn : ∀ᶠ i in l, s i ≠ 0)
    (hu : Tendsto u l (𝓝 a)) :
    Tendsto (fun i => (s i ^ n)⁻¹ • (f (x + s i • u i) -
      p.partialSum n (s i • u i))) l (𝓝 (coeff p n a)) := by
  have ht := (taylor_remainder h n hs hn hu).add (coeff_limit (p:=p) n hu)
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [hn] with i hi
  have he : p.partialSum (n+1) (s i • u i) =
      p.partialSum n (s i • u i) + s i ^ n • coeff p n (u i) := by
    rw [← coeff_smul]
    exact Finset.sum_range_succ _ _
  rw [he,← sub_sub,smul_sub,inv_smul_smul₀ (pow_ne_zero n hi),sub_add_cancel]

theorem taylor_two (h : HasFPowerSeriesAt f p x) (hs : Tendsto s l (𝓝 0))
    (hn : ∀ᶠ i in l, s i ≠ 0) (hu : Tendsto u l (𝓝 a)) :
    Tendsto (fun i => (s i ^ 2)⁻¹ •
      (f (x + s i • u i) - f x - coeff p 1 (s i • u i))) l (𝓝 (coeff p 2 a)) := by
  have he (z : E) : p.partialSum 2 z = f x + coeff p 1 z := by
    rw [FormalMultilinearSeries.partialSum,sum_range_succ,sum_range_one,h.coeff_zero]
    rfl
  simpa only [he,← sub_sub] using taylor_coefficient h 2 hs hn hu

#print axioms taylor_coefficient
#print axioms taylor_two
end Hubbard.Ward.Geometry
