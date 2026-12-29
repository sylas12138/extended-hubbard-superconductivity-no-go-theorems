module

public import NoGo.LocalityQBP
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# Real finite-difference mixed-partial interpolation and complex polydisc Cauchy bounds

This module supplies the analytic derivative engine for §3:
1. Real symmetric finite-difference interpolation bounding 1st, 2nd, and 3rd mixed
   partial derivatives from a uniform smallness bound `δ` and a uniform higher-derivative
   bound `M`;
2. Polydisc Cauchy estimates for complex-smooth families on `Fin n → ℂ`, combined with
   differentiation under the `qbpKernel` integral to yield volume-independent bounds on
   derivatives up to order 4 of `x ↦ qbpInt (K₀ + V(x)) (B(x))`.
-/

noncomputable section
namespace Hubbard.Ward.Locality

open MeasureTheory Filter Topology NormedSpace
open scoped ContDiff Matrix.Norms.L2Operator

section FiniteDifference

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- 1D MVT norm increment bound on `[-h, h]` from a derivative bound `M`. -/
theorem norm_sub_le_of_deriv_le {f : ℝ → E} {h M : ℝ} (hh : 0 ≤ h) (hM : 0 ≤ M)
    (hd : ∀ x ∈ Set.Icc (-h) h, DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ Set.Icc (-h) h, ‖deriv f x‖ ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (-h) h) :
    ‖f x - f 0‖ ≤ M * h := by
  by_cases h0h : h = 0
  · subst h0h
    have hx0 : x = 0 := by linarith [hx.1, hx.2]
    simp [hx0]
  have hpos : 0 < h := lt_of_le_of_ne hh (Ne.symm h0h)
  have hconv : Convex ℝ (Set.Icc (-h) h) := convex_Icc (-h) h
  have h0 : (0 : ℝ) ∈ Set.Icc (-h) h := ⟨by linarith, hh⟩
  have hdiffOn : DifferentiableOn ℝ f (Set.Icc (-h) h) :=
    fun y hy => (hd y hy).differentiableWithinAt
  have hnorm : ∀ y ∈ Set.Icc (-h) h, ‖derivWithin f (Set.Icc (-h) h) y‖ ≤ M := by
    intro y hy
    have hu : UniqueDiffWithinAt ℝ (Set.Icc (-h) h) y :=
      uniqueDiffOn_Icc (by linarith : -h < h) y hy
    rw [(hd y hy).hasDerivAt.hasDerivWithinAt.derivWithin hu]
    exact hb y hy
  have hmvt := Convex.norm_image_sub_le_of_norm_derivWithin_le hdiffOn hnorm hconv h0 hx
  have hdist : ‖x - 0‖ ≤ h := by
    rw [sub_zero, Real.norm_eq_abs, abs_le]
    exact hx
  exact hmvt.trans (mul_le_mul_of_nonneg_left hdist hM)

/-- 1-variable symmetric finite-difference bound on `deriv g 0`. -/
theorem deriv1_of_bound {g : ℝ → E} {ρ δ M h : ℝ}
    (hρ : 0 < ρ) (hh0 : 0 < h) (hhρ : h ≤ ρ) (hM : 0 ≤ M)
    (hg : ContDiff ℝ ∞ g)
    (hval : ∀ x ∈ Set.Icc (-ρ) ρ, ‖g x‖ ≤ δ)
    (hder2 : ∀ x ∈ Set.Icc (-ρ) ρ, ‖deriv (deriv g) x‖ ≤ M) :
    ‖deriv g 0‖ ≤ δ / h + M * h := by
  have hsub : Set.Icc (-h) h ⊆ Set.Icc (-ρ) ρ := Set.Icc_subset_Icc (by linarith) hhρ
  have hg1 : ContDiff ℝ ∞ (deriv g) := by
    have heq : deriv g = (fun p : ℝ × ℝ => fderiv ℝ g p.1 p.2) ∘ fun x => (x, (1 : ℝ)) := by
      funext x
      exact (hg.differentiable (by simp) x).hasFDerivAt.hasDerivAt.deriv
    rw [heq]
    exact (hg.contDiff_fderiv_apply (m := ∞) (by simp)).comp
      (contDiff_id.prodMk (contDiff_const (c := (1 : ℝ))))
  have hftc : g h - g (-h) = ∫ x in (-h)..h, deriv g x := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ =>
      (hg.differentiable (by simp) x).hasDerivAt)
      (hg1.continuous.intervalIntegrable (-h) h)).symm
  have hconst : (2 * h) • deriv g 0 = ∫ _x in (-h)..h, deriv g 0 := by
    rw [intervalIntegral.integral_const, show h - -h = 2 * h by ring]
  have hdiff_eq : (g h - g (-h)) - (2 * h) • deriv g 0 =
      ∫ x in (-h)..h, (deriv g x - deriv g 0) := by
    rw [hftc, hconst, intervalIntegral.integral_sub
      (hg1.continuous.intervalIntegrable (-h) h) (continuous_const.intervalIntegrable (-h) h)]
  have hnorm_int : ‖(g h - g (-h)) - (2 * h) • deriv g 0‖ ≤ (2 * h) * (M * h) := by
    rw [hdiff_eq]
    have hpt : ∀ x ∈ Set.uIoc (-h) h, ‖deriv g x - deriv g 0‖ ≤ M * h := by
      intro x hx
      rw [Set.uIoc_of_le (by linarith : -h ≤ h)] at hx
      exact norm_sub_le_of_deriv_le hh0.le hM
        (fun y _ => hg1.differentiable (by simp) y)
        (fun y hy => hder2 y (hsub hy)) ⟨hx.1.le, hx.2⟩
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [abs_of_nonneg (by linarith : 0 ≤ h - -h)] at hle
    exact hle.trans (le_of_eq (by ring))
  have hgh : ‖g h - g (-h)‖ ≤ 2 * δ := by
    have h1 := hval h ⟨by linarith, hhρ⟩
    have h2 := hval (-h) ⟨by linarith, by linarith⟩
    calc ‖g h - g (-h)‖ ≤ ‖g h‖ + ‖g (-h)‖ := norm_sub_le _ _
      _ ≤ δ + δ := add_le_add h1 h2
      _ = 2 * δ := by ring
  have htri : ‖(2 * h) • deriv g 0‖ ≤ 2 * δ + (2 * h) * (M * h) := by
    have h1 : (2 * h) • deriv g 0 = (g h - g (-h)) - ((g h - g (-h)) - (2 * h) • deriv g 0) := by abel
    rw [h1]
    exact (norm_sub_le _ _).trans (add_le_add hgh hnorm_int)
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * h)] at htri
  have h2h : 0 < 2 * h := by positivity
  have hdiv := (le_div_iff₀' h2h).mpr htri
  refine hdiv.trans (le_of_eq ?_)
  field_simp [hh0.ne']

/-- 2-variable symmetric finite-difference bound on mixed partial `∂₂ ∂₁ g (0, 0)`. -/
theorem deriv2_of_bound {g : ℝ → ℝ → E} {ρ δ M h : ℝ}
    (hh0 : 0 < h) (hhρ : h ≤ ρ) (hM : 0 ≤ M)
    (hg1_diff : ∀ y ∈ Set.Icc (-ρ) ρ, ∀ x ∈ Set.Icc (-ρ) ρ,
      HasDerivAt (fun u => g u y) (deriv (fun u => g u y) x) x)
    (hg1_cont : ∀ y ∈ Set.Icc (-ρ) ρ, ContinuousOn (fun u => deriv (fun u => g u y) u) (Set.Icc (-ρ) ρ))
    (hg12_diff : ∀ x ∈ Set.Icc (-ρ) ρ, ∀ y ∈ Set.Icc (-ρ) ρ,
      HasDerivAt (fun v => deriv (fun u => g u v) x)
        (deriv (fun v => deriv (fun u => g u v) x) y) y)
    (hg12_cont_y : ∀ x ∈ Set.Icc (-ρ) ρ,
      ContinuousOn (fun v => deriv (fun w => deriv (fun u => g u w) x) v) (Set.Icc (-ρ) ρ))
    (hg12_cont_x : ContinuousOn (fun x =>
      ∫ y in (-h)..h, deriv (fun v => deriv (fun u => g u v) x) y) (Set.Icc (-h) h))
    (hval : ∀ x ∈ Set.Icc (-ρ) ρ, ∀ y ∈ Set.Icc (-ρ) ρ, ‖g x y‖ ≤ δ)
    (hder_x : ∀ x ∈ Set.Icc (-ρ) ρ, ∀ y ∈ Set.Icc (-ρ) ρ,
      DifferentiableAt ℝ (fun u => deriv (fun v => deriv (fun w => g w v) u) y) x ∧
      ‖deriv (fun u => deriv (fun v => deriv (fun w => g w v) u) y) x‖ ≤ M)
    (hder_y : ∀ y ∈ Set.Icc (-ρ) ρ,
      DifferentiableAt ℝ (fun v => deriv (fun w => deriv (fun u => g u w) 0) v) y ∧
      ‖deriv (fun v => deriv (fun w => deriv (fun u => g u w) 0) v) y‖ ≤ M) :
    ‖deriv (fun v => deriv (fun u => g u v) 0) 0‖ ≤ δ / h ^ 2 + 2 * M * h := by
  let g1 : ℝ → ℝ → E := fun x y => deriv (fun u => g u y) x
  let g12 : ℝ → ℝ → E := fun x y => deriv (fun v => g1 x v) y
  have hsub : Set.Icc (-h) h ⊆ Set.Icc (-ρ) ρ := Set.Icc_subset_Icc (by linarith) hhρ
  have hftc1 : ∀ y ∈ Set.Icc (-h) h, g h y - g (-h) y = ∫ x in (-h)..h, g1 x y := by
    intro y hy
    have hmem := hsub hy
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hg1_diff y hmem x (hsub (by rwa [Set.uIcc_of_le (by linarith)] at hx)))
      ((hg1_cont y hmem).mono hsub |>.intervalIntegrable_of_Icc (by linarith))).symm
  have hftc2 : ∀ x ∈ Set.Icc (-h) h, g1 x h - g1 x (-h) = ∫ y in (-h)..h, g12 x y := by
    intro x hx
    have hmem := hsub hx
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy => hg12_diff x hmem y (hsub (by rwa [Set.uIcc_of_le (by linarith)] at hy)))
      ((hg12_cont_y x hmem).mono hsub |>.intervalIntegrable_of_Icc (by linarith))).symm
  let D : E := (g h h - g (-h) h) - (g h (-h) - g (-h) (-h))
  have hD_int : D = ∫ x in (-h)..h, ∫ y in (-h)..h, g12 x y := by
    have h1 := hftc1 h ⟨by linarith, le_rfl⟩
    have h2 := hftc1 (-h) ⟨le_rfl, by linarith⟩
    have hi1 : IntervalIntegrable (fun x => g1 x h) volume (-h) h :=
      ((hg1_cont h (hsub ⟨by linarith, le_rfl⟩)).mono hsub).intervalIntegrable_of_Icc (by linarith)
    have hi2 : IntervalIntegrable (fun x => g1 x (-h)) volume (-h) h :=
      ((hg1_cont (-h) (hsub ⟨le_rfl, by linarith⟩)).mono hsub).intervalIntegrable_of_Icc (by linarith)
    rw [show D = (g h h - g (-h) h) - (g h (-h) - g (-h) (-h)) from rfl, h1, h2,
      ← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact hftc2 x hx
  have hconst : (4 * h ^ 2) • g12 0 0 = ∫ _x in (-h)..h, (2 * h) • g12 0 0 := by
    rw [intervalIntegral.integral_const, show h - -h = 2 * h by ring, smul_smul]
    congr 1; ring
  have hdiff_norm : ‖D - (4 * h ^ 2) • g12 0 0‖ ≤ (4 * h ^ 2) * (2 * M * h) := by
    rw [hD_int, hconst, ← intervalIntegral.integral_sub
      (hg12_cont_x.intervalIntegrable_of_Icc (by linarith))
      (continuous_const.intervalIntegrable (-h) h)]
    have hpt_x : ∀ x ∈ Set.uIoc (-h) h,
        ‖(∫ y in (-h)..h, g12 x y) - (2 * h) • g12 0 0‖ ≤ (2 * h) * (2 * M * h) := by
      intro x hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      have hxI : x ∈ Set.Icc (-h) h := ⟨hx.1.le, hx.2⟩
      have hc2 : (2 * h) • g12 0 0 = ∫ _y in (-h)..h, g12 0 0 := by
        rw [intervalIntegral.integral_const, show h - -h = 2 * h by ring]
      rw [hc2, ← intervalIntegral.integral_sub
        (((hg12_cont_y x (hsub hxI)).mono hsub).intervalIntegrable_of_Icc (by linarith))
        (continuous_const.intervalIntegrable (-h) h)]
      have hpt_y : ∀ y ∈ Set.uIoc (-h) h, ‖g12 x y - g12 0 0‖ ≤ 2 * M * h := by
        intro y hy
        rw [Set.uIoc_of_le (by linarith)] at hy
        have hyI : y ∈ Set.Icc (-h) h := ⟨hy.1.le, hy.2⟩
        have hstep1 : ‖g12 x y - g12 0 y‖ ≤ M * h :=
          norm_sub_le_of_deriv_le hh0.le hM
            (fun u hu => (hder_x u (hsub hu) y (hsub hyI)).1)
            (fun u hu => (hder_x u (hsub hu) y (hsub hyI)).2) hxI
        have hstep2 : ‖g12 0 y - g12 0 0‖ ≤ M * h :=
          norm_sub_le_of_deriv_le hh0.le hM
            (fun v hv => (hder_y v (hsub hv)).1)
            (fun v hv => (hder_y v (hsub hv)).2) hyI
        have htri : g12 x y - g12 0 0 = (g12 x y - g12 0 y) + (g12 0 y - g12 0 0) := by abel
        rw [htri]
        exact (norm_add_le _ _).trans (by linarith)
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt_y
      rw [abs_of_nonneg (by linarith : 0 ≤ h - -h)] at hle
      exact hle.trans (le_of_eq (by ring))
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt_x
    refine hle.trans (le_of_eq ?_)
    rw [abs_of_nonneg (by linarith : 0 ≤ h - -h)]
    ring
  have hD_bound : ‖D‖ ≤ 4 * δ := by
    have h1 := hval h (hsub ⟨by linarith, le_rfl⟩) h (hsub ⟨by linarith, le_rfl⟩)
    have h2 := hval (-h) (hsub ⟨le_rfl, by linarith⟩) h (hsub ⟨by linarith, le_rfl⟩)
    have h3 := hval h (hsub ⟨by linarith, le_rfl⟩) (-h) (hsub ⟨le_rfl, by linarith⟩)
    have h4 := hval (-h) (hsub ⟨le_rfl, by linarith⟩) (-h) (hsub ⟨le_rfl, by linarith⟩)
    calc ‖D‖ ≤ ‖g h h - g (-h) h‖ + ‖g h (-h) - g (-h) (-h)‖ := norm_sub_le _ _
      _ ≤ (‖g h h‖ + ‖g (-h) h‖) + (‖g h (-h)‖ + ‖g (-h) (-h)‖) :=
          add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
      _ ≤ (δ + δ) + (δ + δ) := add_le_add (add_le_add h1 h2) (add_le_add h3 h4)
      _ = 4 * δ := by ring
  have htri : ‖(4 * h ^ 2) • g12 0 0‖ ≤ 4 * δ + (4 * h ^ 2) * (2 * M * h) := by
    have heq : (4 * h ^ 2) • g12 0 0 = D - (D - (4 * h ^ 2) • g12 0 0) := by abel
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add hD_bound hdiff_norm)
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 4 * h ^ 2)] at htri
  have h4h : 0 < 4 * h ^ 2 := by positivity
  have hdiv := (le_div_iff₀' h4h).mpr htri
  refine hdiv.trans (le_of_eq ?_)
  field_simp [hh0.ne']

/-- 3-variable symmetric finite-difference bound on mixed partial `∂₃ ∂₂ ∂₁ g (0, 0, 0)`. -/
theorem deriv3_of_bound {g : ℝ → ℝ → ℝ → E} {ρ δ M h : ℝ}
    (hh0 : 0 < h) (hhρ : h ≤ ρ) (hM : 0 ≤ M)
    (hg1_diff : ∀ y ∈ Set.Icc (-ρ) ρ, ∀ z ∈ Set.Icc (-ρ) ρ, ∀ x ∈ Set.Icc (-ρ) ρ,
      HasDerivAt (fun u => g u y z) (deriv (fun u => g u y z) x) x)
    (hg1_cont : ∀ y ∈ Set.Icc (-ρ) ρ, ∀ z ∈ Set.Icc (-ρ) ρ,
      ContinuousOn (fun u => deriv (fun w => g w y z) u) (Set.Icc (-ρ) ρ))
    (hg12_diff : ∀ x ∈ Set.Icc (-ρ) ρ, ∀ z ∈ Set.Icc (-ρ) ρ, ∀ y ∈ Set.Icc (-ρ) ρ,
      HasDerivAt (fun v => deriv (fun u => g u v z) x)
        (deriv (fun v => deriv (fun u => g u v z) x) y) y)
    (hg12_cont_y : ∀ x ∈ Set.Icc (-ρ) ρ, ∀ z ∈ Set.Icc (-ρ) ρ,
      ContinuousOn (fun v => deriv (fun w => deriv (fun u => g u w z) x) v) (Set.Icc (-ρ) ρ))
    (hg123_diff : ∀ x ∈ Set.Icc (-ρ) ρ, ∀ y ∈ Set.Icc (-ρ) ρ, ∀ z ∈ Set.Icc (-ρ) ρ,
      HasDerivAt (fun s => deriv (fun v => deriv (fun u => g u v s) x) y)
        (deriv (fun s => deriv (fun v => deriv (fun u => g u v s) x) y) z) z)
    (hg123_cont_z : ∀ x ∈ Set.Icc (-ρ) ρ, ∀ y ∈ Set.Icc (-ρ) ρ,
      ContinuousOn (fun s => deriv (fun r => deriv (fun v => deriv (fun u => g u v r) x) y) s) (Set.Icc (-ρ) ρ))
    (hg123_cont_y : ∀ x ∈ Set.Icc (-h) h,
      ContinuousOn (fun y => ∫ z in (-h)..h,
        deriv (fun r => deriv (fun v => deriv (fun u => g u v r) x) y) z) (Set.Icc (-h) h))
    (hg123_cont_x : ContinuousOn (fun x => ∫ y in (-h)..h, ∫ z in (-h)..h,
        deriv (fun r => deriv (fun v => deriv (fun u => g u v r) x) y) z) (Set.Icc (-h) h))
    (hval : ∀ x ∈ Set.Icc (-ρ) ρ, ∀ y ∈ Set.Icc (-ρ) ρ, ∀ z ∈ Set.Icc (-ρ) ρ, ‖g x y z‖ ≤ δ)
    (hder_x : ∀ x ∈ Set.Icc (-ρ) ρ, ∀ y ∈ Set.Icc (-ρ) ρ, ∀ z ∈ Set.Icc (-ρ) ρ,
      DifferentiableAt ℝ (fun u => deriv (fun r => deriv (fun v => deriv (fun w => g w v r) u) y) z) x ∧
      ‖deriv (fun u => deriv (fun r => deriv (fun v => deriv (fun w => g w v r) u) y) z) x‖ ≤ M)
    (hder_y : ∀ y ∈ Set.Icc (-ρ) ρ, ∀ z ∈ Set.Icc (-ρ) ρ,
      DifferentiableAt ℝ (fun v => deriv (fun r => deriv (fun w => deriv (fun u => g u w r) 0) v) z) y ∧
      ‖deriv (fun v => deriv (fun r => deriv (fun w => deriv (fun u => g u w r) 0) v) z) y‖ ≤ M)
    (hder_z : ∀ z ∈ Set.Icc (-ρ) ρ,
      DifferentiableAt ℝ (fun r => deriv (fun s => deriv (fun v => deriv (fun u => g u v s) 0) 0) r) z ∧
      ‖deriv (fun r => deriv (fun s => deriv (fun v => deriv (fun u => g u v s) 0) 0) r) z‖ ≤ M) :
    ‖deriv (fun s => deriv (fun v => deriv (fun u => g u v s) 0) 0) 0‖ ≤
      δ / h ^ 3 + 3 * M * h := by
  let g1 : ℝ → ℝ → ℝ → E := fun x y z => deriv (fun u => g u y z) x
  let g12 : ℝ → ℝ → ℝ → E := fun x y z => deriv (fun v => g1 x v z) y
  let g123 : ℝ → ℝ → ℝ → E := fun x y z => deriv (fun s => g12 x y s) z
  have hsub : Set.Icc (-h) h ⊆ Set.Icc (-ρ) ρ := Set.Icc_subset_Icc (by linarith) hhρ
  have hhI : h ∈ Set.Icc (-h) h := ⟨by linarith, le_rfl⟩
  have hnhI : (-h) ∈ Set.Icc (-h) h := ⟨le_rfl, by linarith⟩
  have hftc1 : ∀ y ∈ Set.Icc (-h) h, ∀ z ∈ Set.Icc (-h) h,
      g h y z - g (-h) y z = ∫ x in (-h)..h, g1 x y z := by
    intro y hy z hz
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hg1_diff y (hsub hy) z (hsub hz) x (hsub (by rwa [Set.uIcc_of_le (by linarith)] at hx)))
      ((hg1_cont y (hsub hy) z (hsub hz)).mono hsub |>.intervalIntegrable_of_Icc (by linarith))).symm
  have hftc2 : ∀ x ∈ Set.Icc (-h) h, ∀ z ∈ Set.Icc (-h) h,
      g1 x h z - g1 x (-h) z = ∫ y in (-h)..h, g12 x y z := by
    intro x hx z hz
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy => hg12_diff x (hsub hx) z (hsub hz) y (hsub (by rwa [Set.uIcc_of_le (by linarith)] at hy)))
      ((hg12_cont_y x (hsub hx) z (hsub hz)).mono hsub |>.intervalIntegrable_of_Icc (by linarith))).symm
  have hftc3 : ∀ x ∈ Set.Icc (-h) h, ∀ y ∈ Set.Icc (-h) h,
      g12 x y h - g12 x y (-h) = ∫ z in (-h)..h, g123 x y z := by
    intro x hx y hy
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z hz => hg123_diff x (hsub hx) y (hsub hy) z (hsub (by rwa [Set.uIcc_of_le (by linarith)] at hz)))
      ((hg123_cont_z x (hsub hx) y (hsub hy)).mono hsub |>.intervalIntegrable_of_Icc (by linarith))).symm
  let D2 : ℝ → E := fun z => (g h h z - g (-h) h z) - (g h (-h) z - g (-h) (-h) z)
  let D : E := D2 h - D2 (-h)
  have hD2_int : ∀ z ∈ Set.Icc (-h) h, D2 z = ∫ x in (-h)..h, (g1 x h z - g1 x (-h) z) := by
    intro z hz
    have hi1 : IntervalIntegrable (fun x => g1 x h z) volume (-h) h :=
      ((hg1_cont h (hsub hhI) z (hsub hz)).mono hsub).intervalIntegrable_of_Icc (by linarith)
    have hi2 : IntervalIntegrable (fun x => g1 x (-h) z) volume (-h) h :=
      ((hg1_cont (-h) (hsub hnhI) z (hsub hz)).mono hsub).intervalIntegrable_of_Icc (by linarith)
    rw [show D2 z = (g h h z - g (-h) h z) - (g h (-h) z - g (-h) (-h) z) from rfl,
      hftc1 h hhI z hz, hftc1 (-h) hnhI z hz, ← intervalIntegral.integral_sub hi1 hi2]
  have hD_int : D = ∫ x in (-h)..h, ∫ y in (-h)..h, ∫ z in (-h)..h, g123 x y z := by
    have hiA : IntervalIntegrable (fun x => g1 x h h - g1 x (-h) h) volume (-h) h :=
      (((hg1_cont h (hsub hhI) h (hsub hhI)).mono hsub).intervalIntegrable_of_Icc (by linarith)).sub
        (((hg1_cont (-h) (hsub hnhI) h (hsub hhI)).mono hsub).intervalIntegrable_of_Icc (by linarith))
    have hiB : IntervalIntegrable (fun x => g1 x h (-h) - g1 x (-h) (-h)) volume (-h) h :=
      (((hg1_cont h (hsub hhI) (-h) (hsub hnhI)).mono hsub).intervalIntegrable_of_Icc (by linarith)).sub
        (((hg1_cont (-h) (hsub hnhI) (-h) (hsub hnhI)).mono hsub).intervalIntegrable_of_Icc (by linarith))
    rw [show D = D2 h - D2 (-h) from rfl, hD2_int h hhI, hD2_int (-h) hnhI,
      ← intervalIntegral.integral_sub hiA hiB]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [hftc2 x hx h hhI, hftc2 x hx (-h) hnhI]
    have hi1 : IntervalIntegrable (fun y => g12 x y h) volume (-h) h :=
      ((hg12_cont_y x (hsub hx) h (hsub hhI)).mono hsub).intervalIntegrable_of_Icc (by linarith)
    have hi2 : IntervalIntegrable (fun y => g12 x y (-h)) volume (-h) h :=
      ((hg12_cont_y x (hsub hx) (-h) (hsub hnhI)).mono hsub).intervalIntegrable_of_Icc (by linarith)
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by linarith)] at hy
    exact hftc3 x hx y hy
  have hconst : (8 * h ^ 3) • g123 0 0 0 = ∫ _x in (-h)..h, (4 * h ^ 2) • g123 0 0 0 := by
    rw [intervalIntegral.integral_const, show h - -h = 2 * h by ring, smul_smul]
    congr 1; ring
  have hdiff_norm : ‖D - (8 * h ^ 3) • g123 0 0 0‖ ≤ (8 * h ^ 3) * (3 * M * h) := by
    rw [hD_int, hconst, ← intervalIntegral.integral_sub
      (hg123_cont_x.intervalIntegrable_of_Icc (by linarith))
      (continuous_const.intervalIntegrable (-h) h)]
    have hpt_x : ∀ x ∈ Set.uIoc (-h) h,
        ‖(∫ y in (-h)..h, ∫ z in (-h)..h, g123 x y z) - (4 * h ^ 2) • g123 0 0 0‖ ≤
          (4 * h ^ 2) * (3 * M * h) := by
      intro x hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      have hxI : x ∈ Set.Icc (-h) h := ⟨hx.1.le, hx.2⟩
      have hc2 : (4 * h ^ 2) • g123 0 0 0 = ∫ _y in (-h)..h, (2 * h) • g123 0 0 0 := by
        rw [intervalIntegral.integral_const, show h - -h = 2 * h by ring, smul_smul]
        congr 1; ring
      rw [hc2, ← intervalIntegral.integral_sub
        ((hg123_cont_y x hxI).intervalIntegrable_of_Icc (by linarith))
        (continuous_const.intervalIntegrable (-h) h)]
      have hpt_y : ∀ y ∈ Set.uIoc (-h) h,
          ‖(∫ z in (-h)..h, g123 x y z) - (2 * h) • g123 0 0 0‖ ≤ (2 * h) * (3 * M * h) := by
        intro y hy
        rw [Set.uIoc_of_le (by linarith)] at hy
        have hyI : y ∈ Set.Icc (-h) h := ⟨hy.1.le, hy.2⟩
        have hc3 : (2 * h) • g123 0 0 0 = ∫ _z in (-h)..h, g123 0 0 0 := by
          rw [intervalIntegral.integral_const, show h - -h = 2 * h by ring]
        rw [hc3, ← intervalIntegral.integral_sub
          (((hg123_cont_z x (hsub hxI) y (hsub hyI)).mono hsub).intervalIntegrable_of_Icc (by linarith))
          (continuous_const.intervalIntegrable (-h) h)]
        have hpt_z : ∀ z ∈ Set.uIoc (-h) h, ‖g123 x y z - g123 0 0 0‖ ≤ 3 * M * h := by
          intro z hz
          rw [Set.uIoc_of_le (by linarith)] at hz
          have hzI : z ∈ Set.Icc (-h) h := ⟨hz.1.le, hz.2⟩
          have h1 : ‖g123 x y z - g123 0 y z‖ ≤ M * h :=
            norm_sub_le_of_deriv_le hh0.le hM
              (fun u hu => (hder_x u (hsub hu) y (hsub hyI) z (hsub hzI)).1)
              (fun u hu => (hder_x u (hsub hu) y (hsub hyI) z (hsub hzI)).2) hxI
          have h2 : ‖g123 0 y z - g123 0 0 z‖ ≤ M * h :=
            norm_sub_le_of_deriv_le hh0.le hM
              (fun v hv => (hder_y v (hsub hv) z (hsub hzI)).1)
              (fun v hv => (hder_y v (hsub hv) z (hsub hzI)).2) hyI
          have h3 : ‖g123 0 0 z - g123 0 0 0‖ ≤ M * h :=
            norm_sub_le_of_deriv_le hh0.le hM
              (fun s hs => (hder_z s (hsub hs)).1)
              (fun s hs => (hder_z s (hsub hs)).2) hzI
          have htri : g123 x y z - g123 0 0 0 =
              ((g123 x y z - g123 0 y z) + (g123 0 y z - g123 0 0 z)) + (g123 0 0 z - g123 0 0 0) := by
            abel
          rw [htri]
          exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt_z
        rw [abs_of_nonneg (by linarith : 0 ≤ h - -h)] at hle
        exact hle.trans (le_of_eq (by ring))
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt_y
      refine hle.trans (le_of_eq ?_)
      rw [abs_of_nonneg (by linarith : 0 ≤ h - -h)]; ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt_x
    refine hle.trans (le_of_eq ?_)
    rw [abs_of_nonneg (by linarith : 0 ≤ h - -h)]; ring
  have hD2_bound : ∀ z ∈ Set.Icc (-h) h, ‖D2 z‖ ≤ 4 * δ := by
    intro z hz
    have h1 := hval h (hsub hhI) h (hsub hhI) z (hsub hz)
    have h2 := hval (-h) (hsub hnhI) h (hsub hhI) z (hsub hz)
    have h3 := hval h (hsub hhI) (-h) (hsub hnhI) z (hsub hz)
    have h4 := hval (-h) (hsub hnhI) (-h) (hsub hnhI) z (hsub hz)
    calc ‖D2 z‖ ≤ ‖g h h z - g (-h) h z‖ + ‖g h (-h) z - g (-h) (-h) z‖ := norm_sub_le _ _
      _ ≤ (‖g h h z‖ + ‖g (-h) h z‖) + (‖g h (-h) z‖ + ‖g (-h) (-h) z‖) :=
          add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
      _ ≤ (δ + δ) + (δ + δ) := add_le_add (add_le_add h1 h2) (add_le_add h3 h4)
      _ = 4 * δ := by ring
  have hD_bound : ‖D‖ ≤ 8 * δ := by
    calc ‖D‖ ≤ ‖D2 h‖ + ‖D2 (-h)‖ := norm_sub_le _ _
      _ ≤ 4 * δ + 4 * δ := add_le_add (hD2_bound h hhI) (hD2_bound (-h) hnhI)
      _ = 8 * δ := by ring
  have htri : ‖(8 * h ^ 3) • g123 0 0 0‖ ≤ 8 * δ + (8 * h ^ 3) * (3 * M * h) := by
    have heq : (8 * h ^ 3) • g123 0 0 0 = D - (D - (8 * h ^ 3) • g123 0 0 0) := by abel
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add hD_bound hdiff_norm)
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 8 * h ^ 3)] at htri
  have h8h : 0 < 8 * h ^ 3 := by positivity
  have hdiv := (le_div_iff₀' h8h).mpr htri
  refine hdiv.trans (le_of_eq ?_)
  field_simp [hh0.ne']

/-- Exponential optimization for finite-difference interpolation: eliminates fractional
powers by taking `h = min ρ (exp (-(c / (m + 1)) * r))`. -/
theorem interp_exp {a ρ C₀ c M : ℝ} {m r : ℕ}
    (hρ : 0 < ρ) (hC₀ : 0 ≤ C₀) (hc : 0 < c) (hM : 0 ≤ M)
    (hb : ∀ h : ℝ, 0 < h → h ≤ ρ →
      a ≤ (C₀ * Real.exp (-c * (r : ℝ))) / h ^ m + M * h) :
    a ≤ (C₀ / ρ ^ m + C₀ + M) * Real.exp (-(c / ((m : ℝ) + 1)) * (r : ℝ)) := by
  let e : ℝ := Real.exp (-(c / ((m : ℝ) + 1)) * (r : ℝ))
  let h : ℝ := min ρ e
  have he_pos : 0 < e := Real.exp_pos _
  have hh0 : 0 < h := lt_min hρ he_pos
  have hhρ : h ≤ ρ := min_le_left _ _
  have hhe : h ≤ e := min_le_right _ _
  have h1 := hb h hh0 hhρ
  have hMterm : M * h ≤ M * e := mul_le_mul_of_nonneg_left hhe hM
  have hCterm : (C₀ * Real.exp (-c * (r : ℝ))) / h ^ m ≤ (C₀ / ρ ^ m + C₀) * e := by
    rcases le_total ρ e with hle | hle
    · have hh_eq : h = ρ := min_eq_left hle
      rw [hh_eq]
      have hexp_le : Real.exp (-c * (r : ℝ)) ≤ e := by
        apply Real.exp_le_exp.mpr
        have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hdiv : c / ((m : ℝ) + 1) ≤ c := div_le_self hc.le hm1
        nlinarith [Nat.cast_nonneg (α := ℝ) r]
      have hnonneg : 0 ≤ C₀ * e := mul_nonneg hC₀ he_pos.le
      calc (C₀ * Real.exp (-c * (r : ℝ))) / ρ ^ m
          = (C₀ / ρ ^ m) * Real.exp (-c * (r : ℝ)) := by ring
        _ ≤ (C₀ / ρ ^ m) * e := mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ ≤ (C₀ / ρ ^ m) * e + C₀ * e := le_add_of_nonneg_right hnonneg
        _ = (C₀ / ρ ^ m + C₀) * e := by ring
    · have hh_eq : h = e := min_eq_right hle
      rw [hh_eq]
      have hpow : e ^ m * e = Real.exp (-c * (r : ℝ)) := by
        unfold e
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        congr 1
        have hmpos : ((m : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hmpos]
        ring
      have hdiv_eq : (C₀ * Real.exp (-c * (r : ℝ))) / e ^ m = C₀ * e := by
        rw [← hpow]
        have hne : e ^ m ≠ 0 := pow_ne_zero m he_pos.ne'
        field_simp [hne]
      rw [hdiv_eq]
      have hnonneg : 0 ≤ (C₀ / ρ ^ m) * e := by positivity
      linarith
  linarith

end FiniteDifference

section ComplexCauchy

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Complex `j`-th coordinate partial derivative on `Fin n → ℂ`. -/
def cpart {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (j : Fin n) (f : (Fin n → ℂ) → F) (z : Fin n → ℂ) : F :=
  fderiv ℂ f z (Pi.single j 1)

theorem contDiff_cpart {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : (Fin n → ℂ) → F} (hf : ContDiff ℂ ∞ f) (j : Fin n) :
    ContDiff ℂ ∞ (cpart j f) := by
  let v : Fin n → ℂ := Pi.single j 1
  have hv : ContDiff ℂ ∞ (fun _ : Fin n → ℂ => v) := contDiff_const
  exact (hf.contDiff_fderiv_apply (m := ∞) (by simp)).comp (contDiff_id.prodMk hv)

/-- 1-step polydisc Cauchy estimate: shrinking every coordinate radius by `δ`
bounds every complex partial derivative by `M / δ`. -/
theorem norm_cpart_le_of_polydisc {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : (Fin n → ℂ) → F} (hf : ContDiff ℂ ∞ f)
    {R δ M : ℝ} (hδ : 0 < δ)
    (hbound : ∀ w : Fin n → ℂ, (∀ i, ‖w i‖ ≤ R + δ) → ‖f w‖ ≤ M)
    (j : Fin n) {z : Fin n → ℂ} (hz : ∀ i, ‖z i‖ ≤ R) :
    ‖cpart j f z‖ ≤ M / δ := by
  let φ : ℂ → F := fun ζ => f (z + ζ • Pi.single j (1 : ℂ))
  have hφ_diff : Differentiable ℂ φ := by
    refine (hf.differentiable (by simp)).comp ?_
    exact differentiable_const z |>.add (differentiable_id.smul_const _)
  have hderiv : deriv φ 0 = cpart j f z := by
    have hline : HasDerivAt (fun ζ : ℂ => z + ζ • Pi.single j (1 : ℂ)) (Pi.single j (1 : ℂ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single j (1 : ℂ))).const_add z
    have hcomp := (hf.differentiable (by simp) (z + (0 : ℂ) • Pi.single j 1)).hasFDerivAt.comp_hasDerivAt 0 hline
    have hd : deriv φ 0 = fderiv ℂ f (z + (0 : ℂ) • Pi.single j (1 : ℂ)) (Pi.single j (1 : ℂ)) :=
      hcomp.deriv
    simpa [cpart] using hd
  rw [← hderiv]
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hφ_diff.diffContOnCl fun ζ hζ => ?_
  have hζnorm : ‖ζ‖ = δ := by simpa [Metric.mem_sphere] using hζ
  apply hbound
  intro i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i = j
  · subst hi
    simp only [Pi.single_eq_same, mul_one]
    exact (norm_add_le _ _).trans (by rw [hζnorm]; linarith [hz i])
  · simp only [Pi.single_eq_of_ne hi, mul_zero, add_zero]
    exact (hz i).trans (by linarith)

/-- Real embedding of `Fin n → ℝ` into `Fin n → ℂ`. -/
def ofRealVec {n : ℕ} (x : Fin n → ℝ) : Fin n → ℂ := fun i => (x i : ℂ)

theorem ofRealVec_add {n : ℕ} (x y : Fin n → ℝ) :
    ofRealVec (x + y) = ofRealVec x + ofRealVec y := by
  funext i; simp [ofRealVec]

theorem ofRealVec_smul {n : ℕ} (s : ℝ) (x : Fin n → ℝ) :
    ofRealVec (s • x) = (s : ℂ) • ofRealVec x := by
  funext i; simp [ofRealVec]

theorem ofRealVec_single {n : ℕ} (j : Fin n) :
    ofRealVec (Pi.single j (1 : ℝ)) = Pi.single j (1 : ℂ) := by
  funext i
  by_cases h : i = j
  · subst h; simp [ofRealVec]
  · simp [ofRealVec, Pi.single_eq_of_ne h]

/-- Real `j`-th coordinate partial derivative of a `ℂ`-differentiable slice agrees with `cpart`. -/
theorem hasDerivAt_ofRealVec_slice {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : (Fin n → ℂ) → F} (hf : ContDiff ℂ ∞ f)
    (j : Fin n) (x : Fin n → ℝ) (s : ℝ) :
    HasDerivAt (fun u : ℝ => f (ofRealVec (x + u • Pi.single j 1)))
      (cpart j f (ofRealVec (x + s • Pi.single j 1))) s := by
  have h1 : HasDerivAt (fun u : ℝ => ofRealVec x + (u : ℂ) • Pi.single j (1 : ℂ))
      (Pi.single j (1 : ℂ)) s := by
    have hc : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) s :=
      Complex.ofRealCLM.hasDerivAt
    have hsm : HasDerivAt (fun u : ℝ => (u : ℂ) • Pi.single j (1 : ℂ))
        ((1 : ℂ) • Pi.single j (1 : ℂ)) s := hc.smul_const _
    have hadd := hsm.const_add (ofRealVec x)
    rwa [one_smul] at hadd
  have h2 : HasDerivAt (fun u : ℝ => f (ofRealVec x + (u : ℂ) • Pi.single j (1 : ℂ)))
      (fderiv ℂ f (ofRealVec x + (s : ℂ) • Pi.single j (1 : ℂ)) (Pi.single j (1 : ℂ))) s :=
    ((hf.differentiable (by simp) _).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s h1
  have hfun : (fun u : ℝ => f (ofRealVec (x + u • Pi.single j 1))) =
      fun u : ℝ => f (ofRealVec x + (u : ℂ) • Pi.single j (1 : ℂ)) := by
    funext u
    rw [ofRealVec_add, ofRealVec_smul, ofRealVec_single]
  rw [hfun]
  simpa only [cpart, ofRealVec_add, ofRealVec_smul, ofRealVec_single] using h2

/-- Differentiating `x ↦ ∫ t, qbpKernel(t) • G(ofReal x, t)` along a real coordinate `j`
under a uniform exponential-moment bound `M' * exp((π/2) |t|)`. -/
theorem hasDerivAt_qbp_integral_coord {n : ℕ}
    {G : (Fin n → ℂ) → ℝ → Op ι}
    (hG_holo : ∀ t : ℝ, ContDiff ℂ ∞ (fun z => G z t))
    (hG_cont : ∀ z : Fin n → ℂ, Continuous (fun t => G z t))
    (hG'_cont : ∀ j : Fin n, ∀ z : Fin n → ℂ, Continuous (fun t => cpart j (fun w => G w t) z))
    {R M M' : ℝ} (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (hG_bound : ∀ t : ℝ, ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
      ‖G z t‖ ≤ M * Real.exp ((Real.pi / 2) * |t|))
    (hG'_bound : ∀ j : Fin n, ∀ t : ℝ, ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
      ‖cpart j (fun w => G w t) z‖ ≤ M' * Real.exp ((Real.pi / 2) * |t|))
    (j : Fin n) {x : Fin n → ℝ} (hx : ∀ i, |x i| < R) :
    HasDerivAt
      (fun s : ℝ => ∫ t : ℝ, (qbpKernel t : ℂ) • G (ofRealVec (x + s • Pi.single j 1)) t)
      (∫ t : ℝ, (qbpKernel t : ℂ) • cpart j (fun w => G w t) (ofRealVec x)) 0 := by
  have hpi2 : Real.pi / 2 < Real.pi := half_lt_self Real.pi_pos
  have hpi2_nn : 0 ≤ Real.pi / 2 := (half_pos Real.pi_pos).le
  have hε : 0 < R - |x j| := sub_pos.mpr (hx j)
  let bound : ℝ → ℝ := fun t => qbpKernel t * (M' * Real.exp ((Real.pi / 2) * |t|))
  have hbound_int : Integrable bound := by
    have h1 := (qbpKernel_mul_exp_integrable hpi2_nn hpi2).mul_const M'
    refine h1.congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp [bound]; ring
  have hball_in : ∀ s ∈ Metric.ball (0 : ℝ) (R - |x j|),
      ∀ i : Fin n, ‖ofRealVec (x + s • Pi.single j 1) i‖ ≤ R := by
    intro s hs i
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    simp only [ofRealVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hi : i = j
    · subst hi
      simp only [Pi.single_eq_same, mul_one]
      have := abs_add_le (x i) s
      linarith
    · simp only [Pi.single_eq_of_ne hi, mul_zero, add_zero]
      exact (hx i).le
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (F := fun s t => (qbpKernel t : ℂ) • G (ofRealVec (x + s • Pi.single j 1)) t)
    (F' := fun s t => (qbpKernel t : ℂ) • cpart j (fun w => G w t) (ofRealVec (x + s • Pi.single j 1)))
    (x₀ := (0 : ℝ)) (s := Metric.ball (0 : ℝ) (R - |x j|)) (bound := bound)
    (Metric.ball_mem_nhds (0 : ℝ) hε) ?_ ?_ ?_ ?_ hbound_int ?_).2
  · simpa only [zero_smul, add_zero] using hres
  · refine Filter.Eventually.of_forall fun s => ?_
    exact ((Complex.continuous_ofReal.measurable.comp qbpKernel_measurable).aestronglyMeasurable).smul
      (hG_cont _).aestronglyMeasurable
  · have hmeas : AEStronglyMeasurable
        (fun t : ℝ => (qbpKernel t : ℂ) • G (ofRealVec (x + (0 : ℝ) • Pi.single j 1)) t) volume :=
      ((Complex.continuous_ofReal.measurable.comp qbpKernel_measurable).aestronglyMeasurable).smul
        (hG_cont _).aestronglyMeasurable
    refine ((qbpKernel_mul_exp_integrable hpi2_nn hpi2).mul_const M).mono' hmeas ?_
    filter_upwards with t
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (qbpKernel_nonneg t)]
    have hle := hG_bound t (ofRealVec (x + (0 : ℝ) • Pi.single j 1))
      (hball_in 0 (Metric.mem_ball_self hε))
    calc qbpKernel t * ‖G (ofRealVec (x + (0 : ℝ) • Pi.single j 1)) t‖
        ≤ qbpKernel t * (M * Real.exp ((Real.pi / 2) * |t|)) :=
          mul_le_mul_of_nonneg_left hle (qbpKernel_nonneg t)
      _ = qbpKernel t * Real.exp ((Real.pi / 2) * |t|) * M := by ring
  · exact ((Complex.continuous_ofReal.measurable.comp qbpKernel_measurable).aestronglyMeasurable).smul
      (hG'_cont j _).aestronglyMeasurable
  · filter_upwards with t
    intro s hs
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (qbpKernel_nonneg t)]
    exact mul_le_mul_of_nonneg_left (hG'_bound j t _ (hball_in s hs)) (qbpKernel_nonneg t)
  · filter_upwards with t
    intro s _
    exact (hasDerivAt_ofRealVec_slice (hG_holo t) j x s).const_smul (qbpKernel t : ℂ)

/-- Norm bound for a `qbpKernel` integral dominated by `M * exp((π/2) |t|)`. -/
theorem norm_qbp_integral_le {f : ℝ → Op ι} {M : ℝ} (_hM : 0 ≤ M)
    (hf_cont : Continuous f)
    (hf_bound : ∀ t : ℝ, ‖f t‖ ≤ M * Real.exp ((Real.pi / 2) * |t|)) :
    ‖∫ t : ℝ, (qbpKernel t : ℂ) • f t‖ ≤ M * qbpExpMoment := by
  have hpi2 : Real.pi / 2 < Real.pi := half_lt_self Real.pi_pos
  have hpi2_nn : 0 ≤ Real.pi / 2 := (half_pos Real.pi_pos).le
  have hint : Integrable (fun t : ℝ => (qbpKernel t : ℂ) • f t) := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ => (qbpKernel t : ℂ) • f t) volume :=
      ((Complex.continuous_ofReal.measurable.comp qbpKernel_measurable).aestronglyMeasurable).smul
        hf_cont.aestronglyMeasurable
    refine ((qbpKernel_mul_exp_integrable hpi2_nn hpi2).mul_const M).mono' hmeas ?_
    filter_upwards with t
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (qbpKernel_nonneg t)]
    calc qbpKernel t * ‖f t‖ ≤ qbpKernel t * (M * Real.exp ((Real.pi / 2) * |t|)) :=
          mul_le_mul_of_nonneg_left (hf_bound t) (qbpKernel_nonneg t)
      _ = qbpKernel t * Real.exp ((Real.pi / 2) * |t|) * M := by ring
  calc ‖∫ t : ℝ, (qbpKernel t : ℂ) • f t‖
      ≤ ∫ t : ℝ, ‖(qbpKernel t : ℂ) • f t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, (qbpKernel t * Real.exp ((Real.pi / 2) * |t|)) * M := by
        refine integral_mono hint.norm ((qbpKernel_mul_exp_integrable hpi2_nn hpi2).mul_const M) fun t => ?_
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (qbpKernel_nonneg t)]
        calc qbpKernel t * ‖f t‖ ≤ qbpKernel t * (M * Real.exp ((Real.pi / 2) * |t|)) :=
              mul_le_mul_of_nonneg_left (hf_bound t) (qbpKernel_nonneg t)
          _ = qbpKernel t * Real.exp ((Real.pi / 2) * |t|) * M := by ring
    _ = M * qbpExpMoment := by
        rw [integral_mul_const, mul_comm, qbpExpMoment]

/-- Joint smoothness of `heis (K₀ + V z) t (B z)` gives continuity in `t` of every
iterated complex partial derivative `cpart`. -/
theorem heis_holo_in_z {n : ℕ} (K₀ : Op ι) {V B : (Fin n → ℂ) → Op ι}
    (hV : ContDiff ℂ ∞ V) (hB : ContDiff ℂ ∞ B) (t : ℝ) :
    ContDiff ℂ ∞ (fun z => heis (K₀ + V z) t (B z)) := by
  have hKV : ContDiff ℂ ∞ (fun z => K₀ + V z) := contDiff_const.add hV
  have h1 : ContDiff ℂ ∞ (fun z => ((t : ℂ) * Complex.I) • (K₀ + V z)) :=
    (LinearMap.lsmul ℂ (Op ι) ((t : ℂ) * Complex.I)).toContinuousLinearMap.contDiff.comp hKV
  have h2 : ContDiff ℂ ∞ (fun z => -(((t : ℂ) * Complex.I) • (K₀ + V z))) := h1.neg
  have hexp : ContDiff ℂ ∞ (exp : Op ι → Op ι) :=
    contDiff_iff_contDiffAt.mpr fun X => (exp_analytic (𝕂 := ℂ) X).contDiffAt
  have heq : (fun z => heis (K₀ + V z) t (B z)) =
      fun z => exp (((t : ℂ) * Complex.I) • (K₀ + V z)) * B z *
        exp (-(((t : ℂ) * Complex.I) • (K₀ + V z))) := by
    funext z
    simp only [heis, mul_smul, Complex.coe_smul]
  rw [heq]
  exact ((hexp.comp h1).mul hB).mul (hexp.comp h2)

theorem heis_joint_smooth {n : ℕ} (K₀ : Op ι) {V B : (Fin n → ℂ) → Op ι}
    (hV : ContDiff ℂ ∞ V) (hB : ContDiff ℂ ∞ B) :
    ContDiff ℝ ∞ (fun p : (Fin n → ℂ) × ℝ => heis (K₀ + V p.1) p.2 (B p.1)) := by
  have hVR : ContDiff ℝ ∞ (fun p : (Fin n → ℂ) × ℝ => K₀ + V p.1) :=
    contDiff_const.add ((hV.restrict_scalars ℝ).comp contDiff_fst)
  have hBR : ContDiff ℝ ∞ (fun p : (Fin n → ℂ) × ℝ => B p.1) :=
    (hB.restrict_scalars ℝ).comp contDiff_fst
  have hI : ContDiff ℝ ∞ (fun p : (Fin n → ℂ) × ℝ => Complex.I • (K₀ + V p.1)) :=
    ((LinearMap.lsmul ℂ (Op ι) Complex.I).toContinuousLinearMap.restrictScalars ℝ).contDiff.comp hVR
  have h1 : ContDiff ℝ ∞ (fun p : (Fin n → ℂ) × ℝ => p.2 • (Complex.I • (K₀ + V p.1))) :=
    contDiff_snd.smul hI
  have hexp : ContDiff ℝ ∞ (exp : Op ι → Op ι) :=
    contDiff_iff_contDiffAt.mpr fun X => (exp_analytic (𝕂 := ℝ) X).contDiffAt
  exact ((hexp.comp h1).mul hBR).mul (hexp.comp h1.neg)

/-- If `(z, t) ↦ G z t` is jointly `ℝ`-smooth and `ℂ`-smooth in `z`, then
`(z, t) ↦ cpart j (G · t) z` is ALSO jointly `ℝ`-smooth. -/
theorem cpart_joint_smooth {n : ℕ} {G : (Fin n → ℂ) → ℝ → Op ι}
    (hG_holo : ∀ t : ℝ, ContDiff ℂ ∞ (fun z => G z t))
    (hG_joint : ContDiff ℝ ∞ (fun p : (Fin n → ℂ) × ℝ => G p.1 p.2))
    (j : Fin n) :
    ContDiff ℝ ∞
      (fun p : (Fin n → ℂ) × ℝ => cpart j (fun w => G w p.2) p.1) := by
  have heq : (fun p : (Fin n → ℂ) × ℝ => cpart j (fun w => G w p.2) p.1) =
      fun p : (Fin n → ℂ) × ℝ =>
        fderiv ℝ (fun q : (Fin n → ℂ) × ℝ => G q.1 q.2) p (Pi.single j (1 : ℂ), (0 : ℝ)) := by
    funext ⟨z, t⟩
    have hslice : HasFDerivAt (fun w : Fin n → ℂ => G w t)
        ((fderiv ℂ (fun w => G w t) z).restrictScalars ℝ) z :=
      ((hG_holo t).differentiable (by simp) z).hasFDerivAt.restrictScalars ℝ
    have hprod : HasFDerivAt (fun w : Fin n → ℂ => (w, t))
        (ContinuousLinearMap.inl ℝ (Fin n → ℂ) ℝ) z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const t z)
    have hcomp := (hG_joint.differentiable (by simp) (z, t)).hasFDerivAt.comp z hprod
    have huniq := hslice.unique hcomp
    have happ := congrArg (fun L : (Fin n → ℂ) →L[ℝ] Op ι => L (Pi.single j (1 : ℂ))) huniq
    simpa [cpart] using happ
  have heq2 : (fun p : (Fin n → ℂ) × ℝ =>
        fderiv ℝ (fun q : (Fin n → ℂ) × ℝ => G q.1 q.2) p (Pi.single j (1 : ℂ), (0 : ℝ))) =
      (fun p : ((Fin n → ℂ) × ℝ) × ((Fin n → ℂ) × ℝ) =>
        fderiv ℝ (fun q : (Fin n → ℂ) × ℝ => G q.1 q.2) p.1 p.2) ∘
      fun p => (p, (Pi.single j (1 : ℂ), (0 : ℝ))) := rfl
  rw [heq, heq2]
  exact (hG_joint.contDiff_fderiv_apply (m := ∞) (by simp)).comp
    (contDiff_id.prodMk contDiff_const)

/-- Volume-independent bound on all real partial derivatives up to order 4 of
`x ↦ qbpInt (K₀ + V(ofReal x)) (B(ofReal x))` when `‖V(z)‖ ≤ π/4` and `‖B(z)‖ ≤ M_B`
on the polydisc `∀ i, ‖z i‖ ≤ ρ`. -/
theorem qbp_polydisc_deriv4_bounds {n : ℕ} {K₀ : Op ι} (hK₀ : K₀.IsHermitian)
    {V B : (Fin n → ℂ) → Op ι}
    (hV : ContDiff ℂ ∞ V) (hB : ContDiff ℂ ∞ B)
    {ρ M_B : ℝ} (hρ : 0 < ρ) (hMB : 0 ≤ M_B)
    (hV_bound : ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ ρ) → ‖V z‖ ≤ Real.pi / 4)
    (hB_bound : ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ ρ) → ‖B z‖ ≤ M_B) :
    let G0 : (Fin n → ℂ) → ℝ → Op ι := fun z t => heis (K₀ + V z) t (B z)
    let G1 : Fin n → (Fin n → ℂ) → ℝ → Op ι := fun j₁ z t => cpart j₁ (fun w => G0 w t) z
    let G2 : Fin n → Fin n → (Fin n → ℂ) → ℝ → Op ι :=
      fun j₁ j₂ z t => cpart j₂ (fun w => G1 j₁ w t) z
    let G3 : Fin n → Fin n → Fin n → (Fin n → ℂ) → ℝ → Op ι :=
      fun j₁ j₂ j₃ z t => cpart j₃ (fun w => G2 j₁ j₂ w t) z
    let G4 : Fin n → Fin n → Fin n → Fin n → (Fin n → ℂ) → ℝ → Op ι :=
      fun j₁ j₂ j₃ j₄ z t => cpart j₄ (fun w => G3 j₁ j₂ j₃ w t) z
    (∀ t z, (∀ i, ‖z i‖ ≤ ρ) → ‖G0 z t‖ ≤ M_B * Real.exp ((Real.pi / 2) * |t|)) ∧
    (∀ j₁ t z, (∀ i, ‖z i‖ ≤ 4 * ρ / 5) →
      ‖G1 j₁ z t‖ ≤ (5 / ρ) * M_B * Real.exp ((Real.pi / 2) * |t|)) ∧
    (∀ j₁ j₂ t z, (∀ i, ‖z i‖ ≤ 3 * ρ / 5) →
      ‖G2 j₁ j₂ z t‖ ≤ (5 / ρ) ^ 2 * M_B * Real.exp ((Real.pi / 2) * |t|)) ∧
    (∀ j₁ j₂ j₃ t z, (∀ i, ‖z i‖ ≤ 2 * ρ / 5) →
      ‖G3 j₁ j₂ j₃ z t‖ ≤ (5 / ρ) ^ 3 * M_B * Real.exp ((Real.pi / 2) * |t|)) ∧
    (∀ j₁ j₂ j₃ j₄ t z, (∀ i, ‖z i‖ ≤ ρ / 5) →
      ‖G4 j₁ j₂ j₃ j₄ z t‖ ≤ (5 / ρ) ^ 4 * M_B * Real.exp ((Real.pi / 2) * |t|)) := by
  intro G0 G1 G2 G3 G4
  have hδ : 0 < ρ / 5 := by positivity
  have h0_holo : ∀ t, ContDiff ℂ ∞ (fun z => G0 z t) := heis_holo_in_z K₀ hV hB
  have h1_holo : ∀ j₁ t, ContDiff ℂ ∞ (fun z => G1 j₁ z t) :=
    fun j₁ t => contDiff_cpart (h0_holo t) j₁
  have h2_holo : ∀ j₁ j₂ t, ContDiff ℂ ∞ (fun z => G2 j₁ j₂ z t) :=
    fun j₁ j₂ t => contDiff_cpart (h1_holo j₁ t) j₂
  have h3_holo : ∀ j₁ j₂ j₃ t, ContDiff ℂ ∞ (fun z => G3 j₁ j₂ j₃ z t) :=
    fun j₁ j₂ j₃ t => contDiff_cpart (h2_holo j₁ j₂ t) j₃
  have hb0 : ∀ t z, (∀ i, ‖z i‖ ≤ ρ) → ‖G0 z t‖ ≤ M_B * Real.exp ((Real.pi / 2) * |t|) := by
    intro t z hz
    have hp := heis_perturb_norm_le hK₀ (V z) (B z) t
    have hVle := hV_bound z hz
    have hBle := hB_bound z hz
    have hexp : Real.exp (2 * ‖V z‖ * |t|) ≤ Real.exp ((Real.pi / 2) * |t|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t))
    exact hp.trans (mul_le_mul hBle hexp (Real.exp_pos _).le hMB)
  have hb1 : ∀ j₁ t z, (∀ i, ‖z i‖ ≤ 4 * ρ / 5) →
      ‖G1 j₁ z t‖ ≤ (5 / ρ) * M_B * Real.exp ((Real.pi / 2) * |t|) := by
    intro j₁ t z hz
    have h := norm_cpart_le_of_polydisc (h0_holo t) (R := 4 * ρ / 5) hδ
      (fun w hw => hb0 t w fun i => (hw i).trans (by linarith)) j₁ hz
    exact h.trans (le_of_eq (by field_simp [hρ.ne']))
  have hb2 : ∀ j₁ j₂ t z, (∀ i, ‖z i‖ ≤ 3 * ρ / 5) →
      ‖G2 j₁ j₂ z t‖ ≤ (5 / ρ) ^ 2 * M_B * Real.exp ((Real.pi / 2) * |t|) := by
    intro j₁ j₂ t z hz
    have h := norm_cpart_le_of_polydisc (h1_holo j₁ t) (R := 3 * ρ / 5) hδ
      (fun w hw => hb1 j₁ t w fun i => (hw i).trans (by linarith)) j₂ hz
    exact h.trans (le_of_eq (by field_simp [hρ.ne']))
  have hb3 : ∀ j₁ j₂ j₃ t z, (∀ i, ‖z i‖ ≤ 2 * ρ / 5) →
      ‖G3 j₁ j₂ j₃ z t‖ ≤ (5 / ρ) ^ 3 * M_B * Real.exp ((Real.pi / 2) * |t|) := by
    intro j₁ j₂ j₃ t z hz
    have h := norm_cpart_le_of_polydisc (h2_holo j₁ j₂ t) (R := 2 * ρ / 5) hδ
      (fun w hw => hb2 j₁ j₂ t w fun i => (hw i).trans (by linarith)) j₃ hz
    exact h.trans (le_of_eq (by field_simp [hρ.ne']))
  have hb4 : ∀ j₁ j₂ j₃ j₄ t z, (∀ i, ‖z i‖ ≤ ρ / 5) →
      ‖G4 j₁ j₂ j₃ j₄ z t‖ ≤ (5 / ρ) ^ 4 * M_B * Real.exp ((Real.pi / 2) * |t|) := by
    intro j₁ j₂ j₃ j₄ t z hz
    have h := norm_cpart_le_of_polydisc (h3_holo j₁ j₂ j₃ t) (R := ρ / 5) hδ
      (fun w hw => hb3 j₁ j₂ j₃ t w fun i => (hw i).trans (by linarith)) j₄ hz
    exact h.trans (le_of_eq (by field_simp [hρ.ne']))
  exact ⟨hb0, hb1, hb2, hb3, hb4⟩

end ComplexCauchy

#print axioms deriv1_of_bound
#print axioms deriv2_of_bound
#print axioms deriv3_of_bound
#print axioms interp_exp
#print axioms qbp_polydisc_deriv4_bounds

end Hubbard.Ward.Locality
