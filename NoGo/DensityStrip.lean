module

public import NoGo.DensitySecant
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

/-!
# KMS analytic strip uniqueness and strict convexity of thermodynamic pressure (§6)

This module proves boundary uniqueness for bounded holomorphic functions on
the horizontal KMS strip `{z : ℂ | 0 < Im z < β}` using Phragmén–Lindelöf
on the conjugate-reflected product together with the identity theorem on the
midline. From this we deduce the full-CAR KMS chemical-potential
incompatibility theorem and strict convexity of the finite-temperature
thermodynamic pressure from the Araki–Moriya variational/KMS equivalence.
-/

noncomputable section
namespace Hubbard.Density
open Complex Filter Set Topology

section StripUniqueness

/-- Open horizontal KMS strip `{z : ℂ | 0 < Im z < β}`. -/
def openStrip (β : ℝ) : Set ℂ := Complex.im ⁻¹' Ioo 0 β

/-- Closed horizontal KMS strip `{z : ℂ | 0 ≤ Im z ≤ β}`. -/
def closedStrip (β : ℝ) : Set ℂ := Complex.im ⁻¹' Icc 0 β

/-- Antiholomorphic reflection across the midline `Im z = β / 2`. -/
def reflectStrip (β : ℝ) (z : ℂ) : ℂ :=
  starRingEnd ℂ z + (β : ℂ) * I

/-- Holomorphic conjugate-reflection `z ↦ conj(g(conj(z) + i β))` on the strip. -/
def conjReflect (β : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  starRingEnd ℂ (g (reflectStrip β z))

lemma isOpen_openStrip (β : ℝ) : IsOpen (openStrip β) :=
  isOpen_Ioo.preimage Complex.continuous_im

lemma isClosed_closedStrip (β : ℝ) : IsClosed (closedStrip β) :=
  isClosed_Icc.preimage Complex.continuous_im

lemma openStrip_subset_closedStrip (β : ℝ) : openStrip β ⊆ closedStrip β :=
  fun _ hz => ⟨hz.1.le, hz.2.le⟩

lemma closure_openStrip {β : ℝ} (hβ : 0 < β) :
    closure (openStrip β) = closedStrip β := by
  apply Subset.antisymm
  · exact (isClosed_closedStrip β).closure_subset_iff.mpr (openStrip_subset_closedStrip β)
  · intro z hz
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (1 / 2) (ε / (β + 1))
    have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
    have hδlt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let w : ℂ := z + ((δ * (β / 2 - z.im) : ℝ) : ℂ) * I
    have hw_im : w.im = (1 - δ) * z.im + δ * (β / 2) := by
      simp [w]; ring
    have hw_mem : w ∈ openStrip β := by
      change 0 < w.im ∧ w.im < β
      rw [hw_im]
      constructor <;> nlinarith [hz.1, hz.2]
    refine ⟨w, hw_mem, ?_⟩
    rw [dist_eq_norm]
    have hsub : z - w = -(((δ * (β / 2 - z.im) : ℝ) : ℂ) * I) := by simp [w]
    rw [hsub, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos hδpos]
    have habs : |β / 2 - z.im| ≤ β / 2 := abs_le.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
    calc δ * |β / 2 - z.im| ≤ (ε / (β + 1)) * (β / 2) :=
          mul_le_mul (min_le_right _ _) habs (abs_nonneg _) (div_nonneg hε.le (by linarith))
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
          nlinarith

lemma convex_openStrip (β : ℝ) : Convex ℝ (openStrip β) := by
  intro x hx y hy a b ha hb hab
  change 0 < (a • x + b • y).im ∧ (a • x + b • y).im < β
  have him : (a • x + b • y).im = a * x.im + b * y.im := by
    simp [Complex.real_smul]
  rw [him]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp only [zero_mul, one_mul, zero_add]
    exact ⟨hy.1, hy.2⟩
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · have ha1 : a = 1 := by linarith
      subst ha1
      simp only [zero_mul, one_mul, add_zero]
      exact ⟨hx.1, hx.2⟩
    · constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]

lemma isPreconnected_openStrip (β : ℝ) : IsPreconnected (openStrip β) :=
  (convex_openStrip β).isPreconnected

lemma reflectStrip_im (β : ℝ) (z : ℂ) : (reflectStrip β z).im = β - z.im := by
  simp [reflectStrip]; ring

lemma reflectStrip_re (β : ℝ) (z : ℂ) : (reflectStrip β z).re = z.re := by
  simp [reflectStrip]

lemma reflectStrip_invol (β : ℝ) (z : ℂ) : reflectStrip β (reflectStrip β z) = z := by
  apply Complex.ext
  · simp [reflectStrip]
  · simp [reflectStrip]

lemma reflectStrip_mem_openStrip {β : ℝ} {z : ℂ} (hz : z ∈ openStrip β) :
    reflectStrip β z ∈ openStrip β := by
  change 0 < (reflectStrip β z).im ∧ (reflectStrip β z).im < β
  rw [reflectStrip_im]
  exact ⟨by linarith [hz.2], by linarith [hz.1]⟩

lemma reflectStrip_mem_closedStrip {β : ℝ} {z : ℂ} (hz : z ∈ closedStrip β) :
    reflectStrip β z ∈ closedStrip β := by
  change 0 ≤ (reflectStrip β z).im ∧ (reflectStrip β z).im ≤ β
  rw [reflectStrip_im]
  exact ⟨by linarith [hz.2], by linarith [hz.1]⟩

lemma reflectStrip_add (β : ℝ) (z h : ℂ) :
    reflectStrip β (z + h) = reflectStrip β z + starRingEnd ℂ h := by
  simp [reflectStrip]; ring

lemma hasDerivAt_conjReflect {β : ℝ} {g : ℂ → ℂ} {g' z : ℂ}
    (hg : HasDerivAt g g' (reflectStrip β z)) :
    HasDerivAt (conjReflect β g) (starRingEnd ℂ g') z := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hg ⊢
  have hconj_ne : Tendsto (starRingEnd ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Complex.continuous_conj.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      simpa using hh
  have hcomp := (Complex.continuous_conj.tendsto g').comp (hg.comp hconj_ne)
  refine hcomp.congr' (Eventually.of_forall fun h => ?_)
  simp only [Function.comp_apply, conjReflect, reflectStrip_add, smul_eq_mul,
    map_mul, map_inv₀, map_sub, RingHomCompTriple.comp_apply, RingHom.id_apply]

lemma diffContOnCl_conjReflect {β : ℝ} (hβ : 0 < β) {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (openStrip β)) :
    DiffContOnCl ℂ (conjReflect β g) (openStrip β) := by
  refine ⟨?_, ?_⟩
  · intro z hz
    have hda : DifferentiableAt ℂ g (reflectStrip β z) :=
      hg.differentiableAt (isOpen_openStrip β) (reflectStrip_mem_openStrip hz)
    exact (hasDerivAt_conjReflect hda.hasDerivAt).differentiableAt.differentiableWithinAt
  · rw [closure_openStrip hβ]
    have hcont_ref : Continuous (reflectStrip β) :=
      Complex.continuous_conj.add continuous_const
    have hmaps : MapsTo (reflectStrip β) (closedStrip β) (closedStrip β) :=
      fun _ hz => reflectStrip_mem_closedStrip hz
    have hgc : ContinuousOn g (closedStrip β) := by
      simpa [closure_openStrip hβ] using hg.continuousOn
    exact Complex.continuous_conj.comp_continuousOn (hgc.comp hcont_ref.continuousOn hmaps)

/-- Boundedness on the open strip implies the Phragmén–Lindelöf sub-double-exponential
growth condition with `c = 0, B = 0`. -/
lemma growth_of_bounded {β M : ℝ} (hβ : 0 < β) {f : ℂ → ℂ}
    (hM : ∀ z ∈ openStrip β, ‖f z‖ ≤ M) :
    ∃ c < Real.pi / (β - 0), ∃ B,
      f =O[comap (abs ∘ Complex.re) atTop ⊓ 𝓟 (openStrip β)]
        fun z => Real.exp (B * Real.exp (c * |z.re|)) := by
  refine ⟨0, by rw [sub_zero]; positivity, 0, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨max M 0, ?_⟩
  filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self (openStrip β))] with z hz
  simp only [zero_mul, Real.exp_zero, Real.norm_eq_abs, abs_one, mul_one]
  exact (hM z hz).trans (le_max_left M 0)

/-- Boundary uniqueness on the closed KMS strip: a bounded continuous function
on `0 ≤ Im z ≤ β` that is holomorphic on `0 < Im z < β` and vanishes on the
lower boundary `Im z = 0` is identically zero on the closed strip. -/
theorem strip_eq_zero_of_lower {β : ℝ} (hβ : 0 < β) {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (openStrip β))
    (hbdd : ∃ M, ∀ z ∈ closedStrip β, ‖g z‖ ≤ M)
    (hzero : ∀ t : ℝ, g (t : ℂ) = 0) :
    ∀ z ∈ closedStrip β, g z = 0 := by
  obtain ⟨M, hM⟩ := hbdd
  have hM0 : 0 ≤ M := by
    have h0 : (0 : ℂ) ∈ closedStrip β := by
      change 0 ≤ (0 : ℂ).im ∧ (0 : ℂ).im ≤ β; simp [hβ.le]
    exact (norm_nonneg _).trans (hM 0 h0)
  let H : ℂ → ℂ := fun z => g z * conjReflect β g z
  have hH_diff : DiffContOnCl ℂ H (openStrip β) :=
    ⟨hg.1.mul (diffContOnCl_conjReflect hβ hg).1, hg.2.mul (diffContOnCl_conjReflect hβ hg).2⟩
  have hH_bdd : ∀ z ∈ openStrip β, ‖H z‖ ≤ M * M := by
    intro z hz
    have hz' : z ∈ closedStrip β := openStrip_subset_closedStrip β hz
    have hr' : reflectStrip β z ∈ closedStrip β := reflectStrip_mem_closedStrip hz'
    simp only [H, conjReflect, norm_mul, Complex.norm_conj]
    exact mul_le_mul (hM z hz') (hM _ hr') (norm_nonneg _) hM0
  have hH_lo : ∀ z : ℂ, z.im = 0 → H z = 0 := by
    intro z hz
    have hzre : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz])
    change g z * conjReflect β g z = 0
    rw [hzre, hzero z.re, zero_mul]
  have hH_hi : ∀ z : ℂ, z.im = β → H z = 0 := by
    intro z hz
    have href : reflectStrip β z = (z.re : ℂ) := by
      apply Complex.ext
      · simp [reflectStrip]
      · simp [reflectStrip, hz]
    change g z * starRingEnd ℂ (g (reflectStrip β z)) = 0
    rw [href, hzero z.re, map_zero, mul_zero]
  have hH_zero : EqOn H 0 (closedStrip β) :=
    PhragmenLindelof.eq_zero_on_horizontal_strip hH_diff (growth_of_bounded hβ hH_bdd) hH_lo hH_hi
  have hmid_zero : ∀ x : ℝ, g ((x : ℂ) + ((β / 2 : ℝ) : ℂ) * I) = 0 := by
    intro x
    let z : ℂ := (x : ℂ) + ((β / 2 : ℝ) : ℂ) * I
    have hz_mem : z ∈ closedStrip β := by
      change 0 ≤ z.im ∧ z.im ≤ β
      simp only [z, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]
      constructor <;> linarith
    have href : reflectStrip β z = z := by
      apply Complex.ext
      · simp only [reflectStrip, z, add_re, conj_re, ofReal_re, mul_re, I_re, mul_zero,
          ofReal_im, I_im, mul_one, sub_zero, add_zero]
      · simp only [reflectStrip, z, add_im, conj_im, ofReal_im, mul_im, ofReal_re, I_im,
          mul_one, I_re, mul_zero, add_zero, zero_add]
        ring
    have hHz : H z = 0 := hH_zero hz_mem
    simp only [H, conjReflect, href] at hHz
    rcases mul_eq_zero.mp hHz with h | h
    · exact h
    · exact (map_eq_zero (starRingEnd ℂ)).mp h
  let z₀ : ℂ := ((β / 2 : ℝ) : ℂ) * I
  have hz₀_mem : z₀ ∈ openStrip β := by
    change 0 < z₀.im ∧ z₀.im < β
    simp only [z₀, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    constructor <;> linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, g z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [Metric.mem_nhdsWithin_iff] at hU
    rcases hU with ⟨r, hr, hsub⟩
    let x : ℝ := r / 2
    let z : ℂ := (x : ℂ) + ((β / 2 : ℝ) : ℂ) * I
    have hdist : dist z z₀ < r := by
      rw [dist_eq_norm]
      have hdiff : z - z₀ = (x : ℂ) := by simp [z, z₀]
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      dsimp [x]; linarith
    have hne : z ≠ z₀ := by
      intro heq
      have hre := congrArg Complex.re heq
      simp only [z, z₀, x, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_zero, add_zero] at hre
      linarith
    exact ⟨z, hsub ⟨hdist, hne⟩, hmid_zero x⟩
  have han : AnalyticOnNhd ℂ g (openStrip β) :=
    hg.differentiableOn.analyticOnNhd (isOpen_openStrip β)
  have hopen_zero : EqOn g 0 (openStrip β) :=
    han.eqOn_zero_of_preconnected_of_frequently_eq_zero (isPreconnected_openStrip β) hz₀_mem hfreq
  have hcont : ContinuousOn g (closedStrip β) := by
    simpa [closure_openStrip hβ] using hg.continuousOn
  intro z hz
  have hcl_mem : z ∈ closure (openStrip β) := by rwa [closure_openStrip hβ]
  have hnebot : (𝓝[openStrip β] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl_mem
  have ht1 : Tendsto g (𝓝[openStrip β] z) (𝓝 (g z)) :=
    (hcont z hz).mono_left (nhdsWithin_mono z (openStrip_subset_closedStrip β))
  have ht2 : Tendsto g (𝓝[openStrip β] z) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun w hw => (hopen_zero hw).symm)
  exact tendsto_nhds_unique ht1 ht2

/-- Boundary uniqueness from vanishing on the upper boundary `Im z = β`. -/
theorem strip_eq_zero_of_upper {β : ℝ} (hβ : 0 < β) {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (openStrip β))
    (hbdd : ∃ M, ∀ z ∈ closedStrip β, ‖g z‖ ≤ M)
    (hzero : ∀ t : ℝ, g ((t : ℂ) + (β : ℂ) * I) = 0) :
    ∀ z ∈ closedStrip β, g z = 0 := by
  obtain ⟨M, hM⟩ := hbdd
  have href_zero : ∀ z ∈ closedStrip β, conjReflect β g z = 0 := by
    refine strip_eq_zero_of_lower hβ (diffContOnCl_conjReflect hβ hg)
      ⟨M, fun z hz => ?_⟩ (fun t => ?_)
    · simp only [conjReflect, Complex.norm_conj]
      exact hM _ (reflectStrip_mem_closedStrip hz)
    · have ht : reflectStrip β (t : ℂ) = (t : ℂ) + (β : ℂ) * I := by
        simp [reflectStrip]
      simp [conjReflect, ht, hzero t]
  intro z hz
  have h1 := href_zero (reflectStrip β z) (reflectStrip_mem_closedStrip hz)
  simp only [conjReflect, reflectStrip_invol] at h1
  exact (map_eq_zero (starRingEnd ℂ)).mp h1

/-- Two bounded holomorphic strip functions agreeing on `ℝ` agree on the closed strip. -/
theorem strip_eq_of_lower {β : ℝ} (hβ : 0 < β) {F₁ F₂ : ℂ → ℂ}
    (hF₁ : DiffContOnCl ℂ F₁ (openStrip β))
    (hF₂ : DiffContOnCl ℂ F₂ (openStrip β))
    (hb₁ : ∃ M, ∀ z ∈ closedStrip β, ‖F₁ z‖ ≤ M)
    (hb₂ : ∃ M, ∀ z ∈ closedStrip β, ‖F₂ z‖ ≤ M)
    (heq : ∀ t : ℝ, F₁ (t : ℂ) = F₂ (t : ℂ)) :
    ∀ z ∈ closedStrip β, F₁ z = F₂ z := by
  obtain ⟨M₁, hM₁⟩ := hb₁
  obtain ⟨M₂, hM₂⟩ := hb₂
  have hsub := strip_eq_zero_of_lower hβ (hF₁.sub hF₂)
    ⟨M₁ + M₂, fun z hz => (norm_sub_le _ _).trans (add_le_add (hM₁ z hz) (hM₂ z hz))⟩
    (fun t => sub_eq_zero.mpr (heq t))
  intro z hz
  exact sub_eq_zero.mp (hsub z hz)

end StripUniqueness

section KmsIncompatibility

/-- Ordinary (ungraded) `β`-KMS analytic strip condition for a state `ω` and
dynamics `τ` on an operator pair `(c, cstar)`. -/
def IsKMS {A : Type*} [Ring A] [Algebra ℂ A]
    (β : ℝ) (ω : A →ₗ[ℂ] ℂ) (τ : ℝ → A → A) (c cstar : A) : Prop :=
  ∃ F : ℂ → ℂ,
    DiffContOnCl ℂ F (openStrip β) ∧
    (∃ M, ∀ z ∈ closedStrip β, ‖F z‖ ≤ M) ∧
    (∀ t : ℝ, F (t : ℂ) = ω (cstar * τ t c)) ∧
    (∀ t : ℝ, F ((t : ℂ) + (β : ℂ) * I) = ω (τ t c * cstar))

/-- Full-CAR KMS incompatibility at distinct chemical potentials (§6):
no normalized linear functional `ω` can be simultaneously `β`-KMS for two
dynamics whose action on a CAR annihilator `c` (`c* c + c c* = 1`) differs
by a nonzero chemical-potential phase `exp(i Δμ t)`. -/
theorem kms_inconsistent_of_shift {A : Type*} [Ring A] [Algebra ℂ A]
    {β Δμ : ℝ} (hβ : 0 < β) (hΔ : Δμ ≠ 0)
    {ω : A →ₗ[ℂ] ℂ} (hω1 : ω 1 = 1)
    {c cstar : A} (hcar : cstar * c + c * cstar = 1)
    {τ₁ τ₂ : ℝ → A → A} (hτ0 : τ₁ 0 c = c)
    (hshift : ∀ t : ℝ, τ₂ t c = Complex.exp (I * (Δμ : ℂ) * (t : ℂ)) • τ₁ t c)
    (hKMS₁ : IsKMS β ω τ₁ c cstar) (hKMS₂ : IsKMS β ω τ₂ c cstar) :
    False := by
  obtain ⟨F₁, hF₁_diff, ⟨M₁, hM₁⟩, hF₁_lo, hF₁_hi⟩ := hKMS₁
  obtain ⟨F₂, hF₂_diff, ⟨M₂, hM₂⟩, hF₂_lo, hF₂_hi⟩ := hKMS₂
  let E : ℂ → ℂ := fun z => Complex.exp (I * (Δμ : ℂ) * z)
  have hE_diff : DiffContOnCl ℂ E (openStrip β) :=
    (Complex.differentiable_exp.comp
      ((differentiable_const _).mul differentiable_id)).diffContOnCl
  have hE_bdd : ∀ z ∈ closedStrip β, ‖E z‖ ≤ max 1 (Real.exp (-(Δμ * β))) := by
    intro z hz
    have hre : (I * (Δμ : ℂ) * z).re = -(Δμ * z.im) := by
      simp [mul_assoc]
    rw [show ‖E z‖ = Real.exp (-(Δμ * z.im)) by rw [Complex.norm_exp, hre]]
    by_cases hsign : 0 ≤ Δμ
    · refine le_trans ?_ (le_max_left _ _)
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [hz.1])
    · refine le_trans ?_ (le_max_right _ _)
      exact Real.exp_le_exp.mpr (by nlinarith [hz.2])
  have hM₁_nn : 0 ≤ M₁ := by
    have h0 : (0 : ℂ) ∈ closedStrip β := by
      change 0 ≤ (0 : ℂ).im ∧ (0 : ℂ).im ≤ β; simp [hβ.le]
    exact (norm_nonneg _).trans (hM₁ 0 h0)
  have hEF₁_bdd : ∃ M, ∀ z ∈ closedStrip β, ‖E z * F₁ z‖ ≤ M := by
    refine ⟨max 1 (Real.exp (-(Δμ * β))) * M₁, fun z hz => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (hE_bdd z hz) (hM₁ z hz) (norm_nonneg _)
      (le_trans zero_le_one (le_max_left _ _))
  have hlo_eq : ∀ t : ℝ, F₂ (t : ℂ) = E (t : ℂ) * F₁ (t : ℂ) := by
    intro t
    rw [hF₂_lo t, hF₁_lo t, hshift t, mul_smul_comm, map_smul, smul_eq_mul]
  have hEF₁_diff : DiffContOnCl ℂ (fun z => E z * F₁ z) (openStrip β) :=
    ⟨hE_diff.1.mul hF₁_diff.1, hE_diff.2.mul hF₁_diff.2⟩
  have hstrip_eq : ∀ z ∈ closedStrip β, F₂ z = E z * F₁ z :=
    strip_eq_of_lower hβ hF₂_diff hEF₁_diff ⟨M₂, hM₂⟩ hEF₁_bdd hlo_eq
  have hF₁_upper_zero : ∀ t : ℝ, F₁ ((t : ℂ) + (β : ℂ) * I) = 0 := by
    intro t
    let z : ℂ := (t : ℂ) + (β : ℂ) * I
    have hz_mem : z ∈ closedStrip β := by
      change 0 ≤ z.im ∧ z.im ≤ β
      simp [z, hβ.le]
    have h1 := hstrip_eq z hz_mem
    have h2 : F₂ z = E (t : ℂ) * F₁ z := by
      rw [hF₂_hi t, hF₁_hi t, hshift t, smul_mul_assoc, map_smul, smul_eq_mul]
    have hE_split : E z = E (t : ℂ) * ((Real.exp (-(β * Δμ)) : ℝ) : ℂ) := by
      simp only [E, z, Complex.ofReal_exp]
      rw [← Complex.exp_add]
      congr 1
      have hI2 : I * I = -1 := I_mul_I
      push_cast
      linear_combination (Δμ : ℂ) * (β : ℂ) * hI2
    rw [h2, hE_split, mul_assoc] at h1
    have hEt_ne : E (t : ℂ) ≠ 0 := Complex.exp_ne_zero _
    have h3 : F₁ z = ((Real.exp (-(β * Δμ)) : ℝ) : ℂ) * F₁ z :=
      mul_left_cancel₀ hEt_ne h1
    have hexp_ne : ((Real.exp (-(β * Δμ)) : ℝ) : ℂ) ≠ 1 := by
      intro heq
      have hre : Real.exp (-(β * Δμ)) = 1 := by exact_mod_cast heq
      have h0 : -(β * Δμ) = 0 := Real.exp_injective (by simpa [Real.exp_zero] using hre)
      have hprod : β * Δμ = 0 := by linarith
      rcases mul_eq_zero.mp hprod with h | h
      · exact hβ.ne' h
      · exact hΔ h
    have h4 : (1 - ((Real.exp (-(β * Δμ)) : ℝ) : ℂ)) * F₁ z = 0 := by
      linear_combination h3
    exact (mul_eq_zero.mp h4).resolve_left (sub_ne_zero.mpr hexp_ne.symm)
  have hF₁_all_zero : ∀ z ∈ closedStrip β, F₁ z = 0 :=
    strip_eq_zero_of_upper hβ hF₁_diff ⟨M₁, hM₁⟩ hF₁_upper_zero
  have h0_mem : (0 : ℂ) ∈ closedStrip β := by
    change 0 ≤ (0 : ℂ).im ∧ (0 : ℂ).im ≤ β; simp [hβ.le]
  have hiβ_mem : ((0 : ℝ) : ℂ) + (β : ℂ) * I ∈ closedStrip β := by
    change 0 ≤ (((0 : ℝ) : ℂ) + (β : ℂ) * I).im ∧ (((0 : ℝ) : ℂ) + (β : ℂ) * I).im ≤ β
    simp [hβ.le]
  have hz0 : F₁ ((0 : ℝ) : ℂ) = 0 := by simpa using hF₁_all_zero 0 h0_mem
  have hzi : F₁ (((0 : ℝ) : ℂ) + (β : ℂ) * I) = 0 := hF₁_all_zero _ hiβ_mem
  rw [hF₁_lo 0, hτ0] at hz0
  rw [hF₁_hi 0, hτ0] at hzi
  have hsum : ω (cstar * c + c * cstar) = 0 := by
    rw [map_add, hz0, hzi, add_zero]
  rw [hcar, hω1] at hsum
  exact one_ne_zero hsum

end KmsIncompatibility

section VariationalStrictConvexity

/-- Abstract Araki–Moriya Theorem B variational-KMS interface for a
grand-canonical thermodynamic pressure `p(μ)` at fixed inverse temperature
`β > 0`. Neither differentiability of `p` nor uniqueness of equilibrium states
is assumed. -/
structure VariationalKMS (A : Type*) [Ring A] [Algebra ℂ A] (β : ℝ) (p : ℝ → ℝ) where
  State : Type*
  eval : State → (A →ₗ[ℂ] ℂ)
  eval_one : ∀ ω, eval ω 1 = 1
  /-- Affine free-energy functional `μ ↦ intercept ω + μ * slope ω`. -/
  intercept : State → ℝ
  slope : State → ℝ
  le_pressure : ∀ ω μ, intercept ω + μ * slope ω ≤ p μ
  attains : ∀ μ, ∃ ω, intercept ω + μ * slope ω = p μ
  /-- Local CAR annihilator pair `{c*, c} = 1` and chemical-potential dynamics. -/
  c : A
  cstar : A
  car : cstar * c + c * cstar = 1
  τ : ℝ → ℝ → A → A
  τ_zero : ∀ μ, τ μ 0 c = c
  τ_shift : ∀ μ₁ μ₂ t, τ μ₂ t c =
    Complex.exp (I * ((μ₂ - μ₁ : ℝ) : ℂ) * (t : ℂ)) • τ μ₁ t c
  /-- Araki–Moriya Theorem B: every variational maximizer is `β`-KMS. -/
  variational_implies_kms : ∀ ω μ,
    intercept ω + μ * slope ω = p μ → IsKMS β (eval ω) (τ μ) c cstar

/-- Convexity of the variational pressure follows directly from attainment as
a supremum of affine functionals. -/
theorem VariationalKMS.convexOn {A : Type*} [Ring A] [Algebra ℂ A] {β : ℝ} {p : ℝ → ℝ}
    (V : VariationalKMS A β p) : ConvexOn ℝ Set.univ p := by
  refine ⟨convex_univ, fun μ₁ _ μ₂ _ a b ha hb hab => ?_⟩
  obtain ⟨ω, hω⟩ := V.attains (a • μ₁ + b • μ₂)
  have h1 := V.le_pressure ω μ₁
  have h2 := V.le_pressure ω μ₂
  simp only [smul_eq_mul] at hω ⊢
  have haff : V.intercept ω + (a * μ₁ + b * μ₂) * V.slope ω =
      a * (V.intercept ω + μ₁ * V.slope ω) + b * (V.intercept ω + μ₂ * V.slope ω) := by
    calc V.intercept ω + (a * μ₁ + b * μ₂) * V.slope ω
        = (a + b) * V.intercept ω + (a * μ₁ + b * μ₂) * V.slope ω := by rw [hab, one_mul]
      _ = a * (V.intercept ω + μ₁ * V.slope ω) + b * (V.intercept ω + μ₂ * V.slope ω) := by ring
  rw [← hω, haff]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- Strict convexity of the thermodynamic pressure `p` at `β > 0` via the
Araki–Moriya variational/KMS equivalence and full-CAR KMS incompatibility. -/
theorem VariationalKMS.strictConvexOn {A : Type*} [Ring A] [Algebra ℂ A] {β : ℝ} {p : ℝ → ℝ}
    (hβ : 0 < β) (V : VariationalKMS A β p) : StrictConvexOn ℝ Set.univ p := by
  refine ⟨convex_univ, fun μ₁ _ μ₂ _ hne a b ha hb hab => ?_⟩
  have hle := V.convexOn.2 (mem_univ μ₁) (mem_univ μ₂) ha.le hb.le hab
  refine lt_of_le_of_ne hle fun heq => ?_
  obtain ⟨ω, hω⟩ := V.attains (a • μ₁ + b • μ₂)
  have h1 : 0 ≤ p μ₁ - (V.intercept ω + μ₁ * V.slope ω) := sub_nonneg.mpr (V.le_pressure ω μ₁)
  have h2 : 0 ≤ p μ₂ - (V.intercept ω + μ₂ * V.slope ω) := sub_nonneg.mpr (V.le_pressure ω μ₂)
  simp only [smul_eq_mul] at heq hω
  have hcomb : a * (p μ₁ - (V.intercept ω + μ₁ * V.slope ω)) +
      b * (p μ₂ - (V.intercept ω + μ₂ * V.slope ω)) = 0 := by
    have haff : (a + b) * V.intercept ω = V.intercept ω := by rw [hab, one_mul]
    linarith
  have hd1 : p μ₁ - (V.intercept ω + μ₁ * V.slope ω) = 0 := by
    have hmul : a * (p μ₁ - (V.intercept ω + μ₁ * V.slope ω)) = 0 := by nlinarith
    exact (mul_eq_zero.mp hmul).resolve_left ha.ne'
  have hd2 : p μ₂ - (V.intercept ω + μ₂ * V.slope ω) = 0 := by
    have hmul : b * (p μ₂ - (V.intercept ω + μ₂ * V.slope ω)) = 0 := by nlinarith
    exact (mul_eq_zero.mp hmul).resolve_left hb.ne'
  have hmax1 : V.intercept ω + μ₁ * V.slope ω = p μ₁ := by linarith
  have hmax2 : V.intercept ω + μ₂ * V.slope ω = p μ₂ := by linarith
  exact kms_inconsistent_of_shift hβ (sub_ne_zero.mpr hne.symm)
    (V.eval_one ω) V.car (V.τ_zero μ₁) (V.τ_shift μ₁ μ₂)
    (V.variational_implies_kms ω μ₁ hmax1) (V.variational_implies_kms ω μ₂ hmax2)

/-- Eq. (12) of PR #108 §6: at `β > 0`, an even variational-KMS pressure has
strictly positive gap `p(μ₀) - p(0) > 0` for every `μ₀ > 0`. -/
theorem VariationalKMS.even_gap_pos {A : Type*} [Ring A] [Algebra ℂ A] {β : ℝ} {p : ℝ → ℝ}
    (hβ : 0 < β) (V : VariationalKMS A β p) (heven : ∀ μ, p (-μ) = p μ)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    0 < p μ₀ - p 0 :=
  even_strictConvex_gap_pos (V.strictConvexOn hβ) heven hμ₀

end VariationalStrictConvexity

#print axioms strip_eq_zero_of_lower
#print axioms strip_eq_zero_of_upper
#print axioms kms_inconsistent_of_shift
#print axioms VariationalKMS.strictConvexOn
#print axioms VariationalKMS.even_gap_pos

end Hubbard.Density
