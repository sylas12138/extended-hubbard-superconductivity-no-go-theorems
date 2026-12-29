module
public import NoGo.DensityFiniteSecant

@[expose] public section

/-! Direct finite-volume strong convexity route to the actual existing
mean-density BKT theorem, omitting infinite-volume KMS/pressure inputs.
Only the genuinely microscopic variance/strong-convexity and Ward bounds
remain hypotheses, not a claim of unconditional no-go. -/
noncomputable section
namespace Hubbard.Density
open Filter Set Topology Hubbard.Ward Hubbard.Ward.Weak
theorem mean_density_stiffness_lt_finite
    {t U J : ℝ} (hJ : 0 < J)
    (HQ : UniformQuadraticConvexity t U) (W : MicroscopicWardBound t U J)
    {T₀ Tmax B : ℝ} (hT₀ : 0 < T₀) (hT : T₀ ≤ Tmax) (hB : 0 < B) :
    ∃ δ₀ > 0, ∃ t'₀ > 0, δ₀ ≤ 1 ∧
      ∃ B' < B, ∀ T ∈ Icc T₀ Tmax, ∀ δ t', |δ| < δ₀ → |t'| ≤ t'₀ →
        stiffnessDensity W T δ t' ≤ (B' : EReal) := by
  obtain ⟨K, hK, hlog⟩ := compact_logBound hJ W hT₀ hT
  obtain ⟨γ₀, hγ₀, hγ16, hB'⟩ := exists_gamma_lt_threshold hK hB
  let μ₀ : ℝ := J * γ₀ ^ 4
  have hμ₀ : 0 < μ₀ := by positivity
  have hμ₀_le_J : μ₀ ≤ J := by
    have hpow : γ₀ ^ 4 ≤ 1 := by
      have h1 : γ₀ ≤ 1 := by linarith
      exact pow_le_one₀ hγ₀.le h1
    dsimp [μ₀]; nlinarith
  obtain ⟨δ₀, hδ₀, hδ₀1, t'₁, ht'₁, k₀, hloc⟩ :=
    uniform_mu_localization_of_quadratic_convex HQ hT₀ hT hμ₀
  let t'₀ : ℝ := min t'₁ μ₀
  have ht'₀ : 0 < t'₀ := lt_min ht'₁ hμ₀
  refine ⟨δ₀, hδ₀, t'₀, ht'₀, hδ₀1, K / (1 + Real.log (1 / γ₀)), hB', ?_⟩
  intro T hTm δ t' hδ ht'
  have hTpos : 0 < T := lt_of_lt_of_le hT₀ hTm.1
  have hδ1 : |δ| < 1 := lt_of_lt_of_le hδ hδ₀1
  have ht'1 : |t'| ≤ t'₁ := ht'.trans (min_le_left _ _)
  have ht'μ : |t'| ≤ μ₀ := ht'.trans (min_le_right _ _)
  have ht'J : |t'| ≤ J := ht'μ.trans hμ₀_le_J
  have hdef : stiffnessDensity W T δ t' =
      limsup (fun q : ℝ => limsup
        (fun k : ℕ =>
          (2 * W.curvature (evenSize k) (allowedMode q k) T
            (muOfDensity (evenSize k) t U T t' δ hTpos hδ1) t' : EReal)) atTop)
        (𝓝[>] (0 : ℝ)) := by
    simp [stiffnessDensity, hTpos, hδ1]
  rw [hdef]
  have hpi : 0 < 2 * Real.pi := by positivity
  refine iterated_weak_limsup_le (l := 𝓝[>] (0 : ℝ)) (m := atTop)
    (q := fun q : ℝ => q / (2 * Real.pi))
    (L := fun _ k => evenSize k)
    (n := fun q k => allowedMode q k)
    (γ := fun _ k => gammaBreak J (muOfDensity (evenSize k) t U T t' δ hTpos hδ1) t')
    (r := fun q k => 2 * W.curvature (evenSize k) (allowedMode q k) T
      (muOfDensity (evenSize k) t U T t' δ hTpos hδ1) t')
    hK hγ₀ hγ16 tendsto_div_two_pi_nhdsGT ?_ ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact div_nonneg (le_of_lt hq) hpi.le
  · exact Eventually.of_forall fun _ => tendsto_evenSize
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact tendsto_allowedMode_div (le_of_lt hq)
  · refine Eventually.of_forall fun _ => Filter.eventually_atTop.mpr ⟨k₀, fun k hk => ?_⟩
    have hμlt : |muOfDensity (evenSize k) t U T t' δ hTpos hδ1| < μ₀ :=
      hloc k hk T hTm t' δ ht'1 hδ
    exact gammaBreak_le_of_bounds hJ hγ₀.le hμlt.le ht'μ
  · refine Eventually.of_forall fun q => Filter.eventually_atTop.mpr ⟨k₀, fun k hk => ?_⟩
    have hμlt : |muOfDensity (evenSize k) t U T t' δ hTpos hδ1| < μ₀ :=
      hloc k hk T hTm t' δ ht'1 hδ
    exact hlog k (allowedMode q k) T hTm _ t' (hμlt.le.trans hμ₀_le_J) ht'J

/-- Uniform twist (`q = 0`, `n = 0`) stiffness bound in the grand-canonical
mean-density `1 - δ` ensemble on a compact interval `[T₀, Tmax]`. -/
theorem mean_density_twist_stiffness_lt_finite
    {t U J : ℝ} (hJ : 0 < J)
    (HQ : UniformQuadraticConvexity t U) (W : MicroscopicWardBound t U J)
    {T₀ Tmax B : ℝ} (hT₀ : 0 < T₀) (hT : T₀ ≤ Tmax) (hB : 0 < B) :
    ∃ δ₀ > 0, ∃ hδ₀1 : δ₀ ≤ 1, ∃ t'₀ > 0,
      ∃ B' < B, ∀ T (hTm : T ∈ Icc T₀ Tmax), ∀ δ t',
        (hδ : |δ| < δ₀) → |t'| ≤ t'₀ →
        limsup (fun k : ℕ =>
          (2 * W.curvature (evenSize k) 0 T
            (muOfDensity (evenSize k) t U T t' δ (lt_of_lt_of_le hT₀ hTm.1)
              (lt_of_lt_of_le hδ hδ₀1)) t' : EReal)) atTop ≤ (B' : EReal) := by
  obtain ⟨K, hK, hlog⟩ := compact_logBound hJ W hT₀ hT
  obtain ⟨γ₀, hγ₀, hγ16, hB'⟩ := exists_gamma_lt_threshold hK hB
  let μ₀ : ℝ := J * γ₀ ^ 4
  have hμ₀ : 0 < μ₀ := by positivity
  have hμ₀_le_J : μ₀ ≤ J := by
    have hpow : γ₀ ^ 4 ≤ 1 := pow_le_one₀ hγ₀.le (by linarith)
    dsimp [μ₀]; nlinarith
  obtain ⟨δ₀, hδ₀, hδ₀1, t'₁, ht'₁, k₀, hloc⟩ :=
    uniform_mu_localization_of_quadratic_convex HQ hT₀ hT hμ₀
  let t'₀ : ℝ := min t'₁ μ₀
  have ht'₀ : 0 < t'₀ := lt_min ht'₁ hμ₀
  refine ⟨δ₀, hδ₀, hδ₀1, t'₀, ht'₀, K / (1 + Real.log (1 / γ₀)), hB', ?_⟩
  intro T hTm δ t' hδ ht'
  have hTpos : 0 < T := lt_of_lt_of_le hT₀ hTm.1
  have hδ1 : |δ| < 1 := lt_of_lt_of_le hδ hδ₀1
  have ht'1 : |t'| ≤ t'₁ := ht'.trans (min_le_left _ _)
  have ht'μ : |t'| ≤ μ₀ := ht'.trans (min_le_right _ _)
  have ht'J : |t'| ≤ J := ht'μ.trans hμ₀_le_J
  refine single_weak_limsup_le (m := atTop) (L := evenSize) (n := fun _ => 0)
    (γ := fun k => gammaBreak J (muOfDensity (evenSize k) t U T t' δ hTpos hδ1) t')
    (r := fun k => 2 * W.curvature (evenSize k) 0 T
      (muOfDensity (evenSize k) t U T t' δ hTpos hδ1) t')
    hK hγ₀ hγ16 tendsto_evenSize ?_ ?_ ?_
  · simp
  · refine Filter.eventually_atTop.mpr ⟨k₀, fun k hk => ?_⟩
    have hμlt : |muOfDensity (evenSize k) t U T t' δ hTpos hδ1| < μ₀ :=
      hloc k hk T hTm t' δ ht'1 hδ
    exact gammaBreak_le_of_bounds hJ hγ₀.le hμlt.le ht'μ
  · refine Filter.eventually_atTop.mpr ⟨k₀, fun k hk => ?_⟩
    have hμlt : |muOfDensity (evenSize k) t U T t' δ hTpos hδ1| < μ₀ :=
      hloc k hk T hTm t' δ ht'1 hδ
    exact hlog k 0 T hTm _ t' (hμlt.le.trans hμ₀_le_J) ht'J

/-- **Conventional BKT open-neighborhood corollary (§1)**:
for any `T₀ > 0`, there exists `ε₀ ∈ (0, 1]` such that whenever
`max(|μ|, |t'|) / J ≤ ε₀`, no conventional homogeneous charge-`m` BKT phase
(isotropic or anisotropic) occurs at any `T ≥ T₀`. -/
theorem mean_density_excludes_bkt_finite
    {t U J m Dmax T₀ : ℝ} (ht : 0 < t) (hJ : 0 < J) (hm : 0 < m)
    (hD : 0 < Dmax) (hT₀ : 0 < T₀)
    (HQ : UniformQuadraticConvexity t U) (W : MicroscopicWardBound t U J) :
    ∃ η₀ > 0, η₀ ≤ 1 ∧ ∀ δ t', |δ| + |t'| / t < η₀ →
      ∀ T ≥ T₀, ¬ ConventionalBKT m Dmax T (stiffnessDensity W T δ t') := by
  let Tmax : ℝ := max T₀ (bktCutoffTemp m Dmax)
  have hTle : T₀ ≤ Tmax := le_max_left _ _
  obtain ⟨δ₀, hδ₀, t'₀, ht'₀, hδ₀1, B', hB'lt, hstiff⟩ :=
    mean_density_stiffness_lt_finite hJ HQ W hT₀ hTle (bktLower_pos hm hD hT₀)
  let η₀ : ℝ := min δ₀ (t'₀ / t)
  have hη₀ : 0 < η₀ := lt_min hδ₀ (div_pos ht'₀ ht)
  have hη₀1 : η₀ ≤ 1 := (min_le_left _ _).trans hδ₀1
  refine ⟨η₀, hη₀, hη₀1, fun δ t' hsmall T hTge => ?_⟩
  by_cases hTmax : T ≤ Tmax
  · have hTm : T ∈ Icc T₀ Tmax := ⟨hTge, hTmax⟩
    have hTpos : 0 < T := lt_of_lt_of_le hT₀ hTge
    have hδ : |δ| < δ₀ := by
      have h1 : |δ| ≤ |δ| + |t'| / t := le_add_of_nonneg_right (div_nonneg (abs_nonneg _) ht.le)
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le hsmall (min_le_left _ _))
    have ht' : |t'| ≤ t'₀ := by
      have h1 : |t'| / t ≤ |δ| + |t'| / t := le_add_of_nonneg_left (abs_nonneg _)
      have h2 : |t'| / t < t'₀ / t := lt_of_le_of_lt h1 (lt_of_lt_of_le hsmall (min_le_right _ _))
      exact ((div_lt_div_iff_of_pos_right ht).mp h2).le
    have hDc := hstiff T hTm δ t' hδ ht'
    have hB_lt_T : B' < bktLower m Dmax T :=
      lt_of_lt_of_le hB'lt (bktLower_mono hm hD hT₀.le hTge)
    exact not_conventionalBKT_of_lt hm hD hTpos hDc hB_lt_T
  · intro hBKT
    have hle := hBKT.temp_le hm
    have hcut : bktCutoffTemp m Dmax ≤ Tmax := le_max_right _ _
    linarith

theorem mean_density_tBKT_tendsto_zero_finite
    {t U J m Dmax : ℝ} (ht : 0 < t) (hJ : 0 < J) (hm : 0 < m) (hD : 0 < Dmax)
    (HQ : UniformQuadraticConvexity t U) (W : MicroscopicWardBound t U J) :
    Tendsto (fun p : ℝ × ℝ => hubbardTBKT W m Dmax p.1 p.2)
      (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 0) := by
  refine tBKT_tendsto_zero (Tmax := bktCutoffTemp m Dmax) ht ?_ ?_
  · intro δ t' T ⟨_, _, hBKT⟩
    exact hBKT.temp_le hm
  · intro T₀ hT₀
    obtain ⟨η₀, hη₀, _, hexcl⟩ := mean_density_excludes_bkt_finite ht hJ hm hD hT₀ HQ W
    exact ⟨η₀, hη₀, fun δ t' hsmall T hTge ⟨_, _, hBKT⟩ => hexcl δ t' hsmall T hTge hBKT⟩

/-- Specialization to conventional charge-`2e` BKT superconductivity (`m = 2`). -/
theorem charge2e_tBKT_tendsto_zero_finite
    {t U J Dmax : ℝ} (ht : 0 < t) (hJ : 0 < J) (hD : 0 < Dmax)
    (HQ : UniformQuadraticConvexity t U) (W : MicroscopicWardBound t U J) :
    Tendsto (fun p : ℝ × ℝ => hubbardTBKT W 2 Dmax p.1 p.2)
      (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 0) :=
  mean_density_tBKT_tendsto_zero_finite ht hJ (by norm_num) hD HQ W

/-- Specialization to conventional charge-`4e` BKT superconductivity (`m = 4`). -/
theorem charge4e_tBKT_tendsto_zero_finite
    {t U J Dmax : ℝ} (ht : 0 < t) (hJ : 0 < J) (hD : 0 < Dmax)
    (HQ : UniformQuadraticConvexity t U) (W : MicroscopicWardBound t U J) :
    Tendsto (fun p : ℝ × ℝ => hubbardTBKT W 4 Dmax p.1 p.2)
      (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 0) :=
  mean_density_tBKT_tendsto_zero_finite ht hJ (by norm_num) hD HQ W



#print axioms mean_density_stiffness_lt_finite
#print axioms mean_density_excludes_bkt_finite
#print axioms mean_density_tBKT_tendsto_zero_finite
#print axioms charge2e_tBKT_tendsto_zero_finite
#print axioms charge4e_tBKT_tendsto_zero_finite
end Hubbard.Density
