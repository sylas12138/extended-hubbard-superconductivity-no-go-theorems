module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Convex secant bounds and compact temperature uniformity (§6)

This module proves the analytic conversion from a strictly positive
even pressure gap at `t' = 0` to uniform finite-volume secant lower bounds
and uniform chemical-potential localization `|μ_L| < μ₀` on compact
positive-temperature intervals. No compressibility lower bound, single-phase
assumption, or differentiability of the limiting pressure is used.
-/

noncomputable section
namespace Hubbard.Density
open Filter Set Topology

section ConvexSecants

/-- A strictly convex even function has a strictly positive gap above zero. -/
theorem even_strictConvex_gap_pos {p : ℝ → ℝ} (hsc : StrictConvexOn ℝ Set.univ p)
    (heven : ∀ μ, p (-μ) = p μ) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    0 < p μ₀ - p 0 := by
  have hne : (-μ₀ : ℝ) ≠ μ₀ := by linarith
  have hmid : (1 / 2 : ℝ) • (-μ₀) + (1 / 2 : ℝ) • μ₀ = 0 := by
    simp only [smul_eq_mul]; ring
  have hlt := hsc.2 (mem_univ (-μ₀)) (mem_univ μ₀) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [hmid, smul_eq_mul, smul_eq_mul, heven μ₀] at hlt
  linarith

/-- For a convex function on `ℝ`, any derivative at `μ ≥ μ₀ > 0` bounds the
secant from `0` to `μ₀` from above. -/
theorem convex_right_deriv_ge_secant {f : ℝ → ℝ} (hfc : ConvexOn ℝ Set.univ f)
    {μ₀ μ d : ℝ} (hμ₀ : 0 < μ₀) (hμ : μ₀ ≤ μ) (hd : HasDerivAt f d μ) :
    (f μ₀ - f 0) / μ₀ ≤ d := by
  have hsec : slope f 0 μ₀ ≤ slope f 0 μ :=
    ConvexOn.slope_mono hfc (mem_univ 0) ⟨mem_univ μ₀, hμ₀.ne'⟩
      ⟨mem_univ μ, (lt_of_lt_of_le hμ₀ hμ).ne'⟩ hμ
  have hder : slope f 0 μ ≤ d :=
    ConvexOn.slope_le_of_hasDerivAt hfc (mem_univ 0) (mem_univ μ) (lt_of_lt_of_le hμ₀ hμ) hd
  have h0 : slope f 0 μ₀ = (f μ₀ - f 0) / μ₀ := by
    rw [slope_def_field, sub_zero]
  linarith

/-- For a convex function on `ℝ`, any derivative at `μ ≤ -μ₀ < 0` bounds the
negated left secant from `0` to `-μ₀` from below. -/
theorem convex_left_deriv_le_secant {f : ℝ → ℝ} (hfc : ConvexOn ℝ Set.univ f)
    {μ₀ μ d : ℝ} (hμ₀ : 0 < μ₀) (hμ : μ ≤ -μ₀) (hd : HasDerivAt f d μ) :
    d ≤ -((f (-μ₀) - f 0) / μ₀) := by
  have hlt : μ < 0 := lt_of_le_of_lt hμ (neg_lt_zero.mpr hμ₀)
  have hsec : slope f 0 μ ≤ slope f 0 (-μ₀) :=
    ConvexOn.slope_mono hfc (mem_univ 0) ⟨mem_univ μ, hlt.ne⟩
      ⟨mem_univ (-μ₀), neg_ne_zero.mpr hμ₀.ne'⟩ hμ
  have hder : d ≤ slope f μ 0 :=
    ConvexOn.le_slope_of_hasDerivAt hfc (mem_univ μ) (mem_univ 0) hlt hd
  rw [slope_comm f μ 0] at hder
  have h0 : slope f 0 (-μ₀) = -((f (-μ₀) - f 0) / μ₀) := by
    rw [slope_def_field, sub_zero, div_neg]
  linarith

/-- Two-sided secant lower bounds force `|μ| < μ₀` whenever the mean density
offset `|δ|` is strictly below the secant threshold `s`. -/
theorem abs_lt_of_secants {f : ℝ → ℝ} (hfc : ConvexOn ℝ Set.univ f)
    {μ₀ s δ μ : ℝ} (hμ₀ : 0 < μ₀)
    (hpos : s ≤ (f μ₀ - f 0) / μ₀)
    (hneg : s ≤ (f (-μ₀) - f 0) / μ₀)
    (hd : HasDerivAt f (-δ) μ) (hδ : |δ| < s) :
    |μ| < μ₀ := by
  rw [abs_lt] at hδ ⊢
  constructor
  · by_contra hle
    have h1 := convex_left_deriv_le_secant hfc hμ₀ (le_of_not_gt hle) hd
    linarith
  · by_contra hge
    have h1 := convex_right_deriv_ge_secant hfc hμ₀ (le_of_not_gt hge) hd
    linarith

end ConvexSecants

section CompactUniformity

/-- Pointwise limits of uniformly `K`-Lipschitz functions on a set `S` remain
`K`-Lipschitz on `S`. -/
theorem lipschitz_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {S : Set ℝ} {K : ℝ} {fn : ι → ℝ → ℝ} {f : ℝ → ℝ}
    (hlip : ∀ᶠ i in l, ∀ x ∈ S, ∀ y ∈ S, |fn i x - fn i y| ≤ K * |x - y|)
    (hlim : ∀ x ∈ S, Tendsto (fun i => fn i x) l (𝓝 (f x))) :
    ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ K * |x - y| := by
  intro x hx y hy
  have ht : Tendsto (fun i => |fn i x - fn i y|) l (𝓝 |f x - f y|) :=
    ((hlim x hx).sub (hlim y hy)).abs
  exact le_of_tendsto ht (hlip.mono fun i hi => hi x hx y hy)

/-- A `K`-Lipschitz function on `S` is continuous on `S`. -/
theorem continuousOn_of_lipschitz {S : Set ℝ} {K : ℝ} (hK : 0 ≤ K) {f : ℝ → ℝ}
    (hlip : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ K * |x - y|) :
    ContinuousOn f S := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε / (K + 1), div_pos hε (by linarith), fun y hy hxy => ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  calc |f y - f x| ≤ K * |y - x| := hlip y hy x hx
    _ < (K + 1) * (ε / (K + 1)) := by
        have h1 : K * |y - x| ≤ (K + 1) * |y - x| := by
          nlinarith [abs_nonneg (y - x)]
        exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left hxy (by linarith))
    _ = ε := by field_simp

/-- Pointwise convergence of uniformly `K`-Lipschitz functions on a compact set
upgrades to uniform convergence on that compact set. -/
theorem uniform_tendsto_of_lipschitz_compact {ι : Type*} {l : Filter ι} [l.NeBot]
    {S : Set ℝ} (hS : IsCompact S) {K : ℝ} (hK : 0 ≤ K)
    {fn : ι → ℝ → ℝ} {f : ℝ → ℝ}
    (hlip : ∀ᶠ i in l, ∀ x ∈ S, ∀ y ∈ S, |fn i x - fn i y| ≤ K * |x - y|)
    (hlim : ∀ x ∈ S, Tendsto (fun i => fn i x) l (𝓝 (f x))) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ x ∈ S, |fn i x - f x| < ε := by
  intro ε hε
  have hflip : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ K * |x - y| :=
    lipschitz_of_tendsto hlip hlim
  set r : ℝ := ε / (3 * (K + 1))
  have hr : 0 < r := div_pos hε (by linarith)
  have hcov : S ⊆ ⋃ c ∈ S, Metric.ball c r := fun x hx =>
    mem_biUnion hx (Metric.mem_ball_self hr)
  obtain ⟨F, hFS, hFfin, hFcov⟩ := hS.elim_finite_subcover_image
    (fun c _ => Metric.isOpen_ball) hcov
  have hfin : ∀ᶠ i in l, ∀ c ∈ F, |fn i c - f c| < ε / 3 := by
    rw [hFfin.eventually_all]
    intro c hc
    have ht := hlim c (hFS hc)
    rw [Metric.tendsto_nhds] at ht
    filter_upwards [ht (ε / 3) (by linarith)] with i hi
    simpa [Real.dist_eq] using hi
  filter_upwards [hlip, hfin] with i hi hfc x hx
  have hxF : x ∈ ⋃ c ∈ F, Metric.ball c r := hFcov hx
  rcases mem_iUnion₂.mp hxF with ⟨c, hcF, hxc⟩
  have hcx : |x - c| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hxc
  have hKr : K * |x - c| < ε / 3 := by
    calc K * |x - c| ≤ (K + 1) * |x - c| := by nlinarith [abs_nonneg (x - c)]
      _ < (K + 1) * r := mul_lt_mul_of_pos_left hcx (by linarith)
      _ = ε / 3 := by dsimp [r]; field_simp
  have h1 : |fn i x - fn i c| ≤ K * |x - c| := hi x hx c (hFS hcF)
  have h2 : |fn i c - f c| < ε / 3 := hfc c hcF
  have h3 : |f c - f x| ≤ K * |c - x| := hflip c (hFS hcF) x hx
  rw [abs_sub_comm c x] at h3
  have htri1 := abs_add_le (fn i x - fn i c + (fn i c - f c)) (f c - f x)
  have htri2 := abs_add_le (fn i x - fn i c) (fn i c - f c)
  have heq : fn i x - fn i c + (fn i c - f c) + (f c - f x) = fn i x - f x := by ring
  rw [heq] at htri1
  linarith

/-- A continuous strictly positive pressure gap on a nonempty compact interval
`[T₀, Tmax]` has a strictly positive uniform minimum `g₀ > 0`. -/
theorem compact_gap_pos {T₀ Tmax μ₀ : ℝ} (hT : T₀ ≤ Tmax)
    {pInf : ℝ → ℝ → ℝ}
    (hc0 : ContinuousOn (fun T => pInf T 0) (Icc T₀ Tmax))
    (hcμ : ContinuousOn (fun T => pInf T μ₀) (Icc T₀ Tmax))
    (hpos : ∀ T ∈ Icc T₀ Tmax, 0 < pInf T μ₀ - pInf T 0) :
    ∃ g₀ > 0, ∀ T ∈ Icc T₀ Tmax, g₀ ≤ pInf T μ₀ - pInf T 0 := by
  have hne : (Icc T₀ Tmax).Nonempty := nonempty_Icc.mpr hT
  obtain ⟨Tstar, hTstar, hmin⟩ := isCompact_Icc.exists_isMinOn hne (hcμ.sub hc0)
  exact ⟨pInf Tstar μ₀ - pInf Tstar 0, hpos Tstar hTstar, fun T hTmem => hmin hTmem⟩

end CompactUniformity

section UniformSecants

/-- Eq. (13) of PR #108 §6 uniformly on a compact temperature interval
`[T₀, Tmax]`: from pointwise convergence of equi-Lipschitz even `t' = 0`
pressures to a limit with strictly positive gap `Δp(T, μ₀) > 0`, and uniform
`t'`-Lipschitz control, both finite-volume secants at `±μ₀` are uniformly
bounded below by `g₀ / (2 μ₀) > 0` for small `|t'|` and large volume. -/
theorem uniform_secants_compact {ι : Type*} {l : Filter ι} [l.NeBot]
    {T₀ Tmax μ₀ K Ct : ℝ} (hT : T₀ ≤ Tmax) (hμ₀ : 0 < μ₀)
    (hK : 0 ≤ K) (hCt : 0 ≤ Ct)
    {p : ι → ℝ → ℝ → ℝ → ℝ} {pInf : ℝ → ℝ → ℝ}
    (hlip0 : ∀ᶠ i in l, ∀ T₁ ∈ Icc T₀ Tmax, ∀ T₂ ∈ Icc T₀ Tmax,
      |p i T₁ 0 0 - p i T₂ 0 0| ≤ K * |T₁ - T₂|)
    (hlipμ : ∀ᶠ i in l, ∀ T₁ ∈ Icc T₀ Tmax, ∀ T₂ ∈ Icc T₀ Tmax,
      |p i T₁ μ₀ 0 - p i T₂ μ₀ 0| ≤ K * |T₁ - T₂|)
    (heven : ∀ᶠ i in l, ∀ T ∈ Icc T₀ Tmax, p i T (-μ₀) 0 = p i T μ₀ 0)
    (hlim0 : ∀ T ∈ Icc T₀ Tmax, Tendsto (fun i => p i T 0 0) l (𝓝 (pInf T 0)))
    (hlimμ : ∀ T ∈ Icc T₀ Tmax, Tendsto (fun i => p i T μ₀ 0) l (𝓝 (pInf T μ₀)))
    (hpos : ∀ T ∈ Icc T₀ Tmax, 0 < pInf T μ₀ - pInf T 0)
    (hpert : ∀ᶠ i in l, ∀ T ∈ Icc T₀ Tmax, ∀ μ ∈ ({-μ₀, 0, μ₀} : Set ℝ), ∀ t',
      |p i T μ t' - p i T μ 0| ≤ Ct * |t'|) :
    ∃ g₀ > 0, ∃ t'₀ > 0, ∀ᶠ i in l, ∀ T ∈ Icc T₀ Tmax, ∀ t', |t'| ≤ t'₀ →
      g₀ / (2 * μ₀) ≤ (p i T μ₀ t' - p i T 0 t') / μ₀ ∧
      g₀ / (2 * μ₀) ≤ (p i T (-μ₀) t' - p i T 0 t') / μ₀ := by
  have hc0 : ContinuousOn (fun T => pInf T 0) (Icc T₀ Tmax) :=
    continuousOn_of_lipschitz hK (lipschitz_of_tendsto hlip0 hlim0)
  have hcμ : ContinuousOn (fun T => pInf T μ₀) (Icc T₀ Tmax) :=
    continuousOn_of_lipschitz hK (lipschitz_of_tendsto hlipμ hlimμ)
  obtain ⟨g₀, hg₀, hgap⟩ := compact_gap_pos hT hc0 hcμ hpos
  have hu0 := uniform_tendsto_of_lipschitz_compact isCompact_Icc hK hlip0 hlim0 (g₀ / 8) (by linarith)
  have huμ := uniform_tendsto_of_lipschitz_compact isCompact_Icc hK hlipμ hlimμ (g₀ / 8) (by linarith)
  set t'₀ : ℝ := g₀ / (8 * (Ct + 1))
  have ht'₀ : 0 < t'₀ := div_pos hg₀ (by linarith)
  refine ⟨g₀, hg₀, t'₀, ht'₀, ?_⟩
  filter_upwards [heven, hpert, hu0, huμ] with i hieven hipert hi0 hiμ T hTmem t' ht'
  have hCt_bd : Ct * |t'| ≤ g₀ / 8 := by
    calc Ct * |t'| ≤ (Ct + 1) * |t'| := by nlinarith [abs_nonneg t']
      _ ≤ (Ct + 1) * t'₀ := mul_le_mul_of_nonneg_left ht' (by linarith)
      _ = g₀ / 8 := by dsimp [t'₀]; field_simp
  have h0err : |p i T 0 0 - pInf T 0| < g₀ / 8 := hi0 T hTmem
  have hμerr : |p i T μ₀ 0 - pInf T μ₀| < g₀ / 8 := hiμ T hTmem
  have h0p : |p i T 0 t' - p i T 0 0| ≤ Ct * |t'| := hipert T hTmem 0 (by simp) t'
  have hμp : |p i T μ₀ t' - p i T μ₀ 0| ≤ Ct * |t'| := hipert T hTmem μ₀ (by simp) t'
  have hmμp : |p i T (-μ₀) t' - p i T (-μ₀) 0| ≤ Ct * |t'| := hipert T hTmem (-μ₀) (by simp) t'
  have hgT : g₀ ≤ pInf T μ₀ - pInf T 0 := hgap T hTmem
  have h0e := abs_lt.mp h0err
  have hμe := abs_lt.mp hμerr
  have h0pe := abs_le.mp h0p
  have hμpe := abs_le.mp hμp
  have hmμpe := abs_le.mp hmμp
  have hpos_num : g₀ / 2 ≤ p i T μ₀ t' - p i T 0 t' := by linarith
  have hneg_num : g₀ / 2 ≤ p i T (-μ₀) t' - p i T 0 t' := by
    rw [hieven T hTmem] at hmμpe
    linarith
  constructor
  · rw [show g₀ / (2 * μ₀) = (g₀ / 2) / μ₀ by ring]
    exact div_le_div_of_nonneg_right hpos_num hμ₀.le
  · rw [show g₀ / (2 * μ₀) = (g₀ / 2) / μ₀ by ring]
    exact div_le_div_of_nonneg_right hneg_num hμ₀.le

/-- Uniform chemical-potential localization on a compact temperature interval
`[T₀, Tmax]`: small `|δ|` and small `|t'|` force `|μ_L| < μ₀` uniformly in
temperature and large volume, for any finite-volume `μ_L` realizing mean
density `1 - δ`. -/
theorem uniform_mu_localization {ι : Type*} {l : Filter ι} [l.NeBot]
    {T₀ Tmax μ₀ K Ct : ℝ} (hT : T₀ ≤ Tmax) (hμ₀ : 0 < μ₀)
    (hK : 0 ≤ K) (hCt : 0 ≤ Ct)
    {p : ι → ℝ → ℝ → ℝ → ℝ} {pInf : ℝ → ℝ → ℝ}
    (hconv : ∀ᶠ i in l, ∀ T ∈ Icc T₀ Tmax, ∀ t', ConvexOn ℝ Set.univ (fun μ => p i T μ t'))
    (hlip0 : ∀ᶠ i in l, ∀ T₁ ∈ Icc T₀ Tmax, ∀ T₂ ∈ Icc T₀ Tmax,
      |p i T₁ 0 0 - p i T₂ 0 0| ≤ K * |T₁ - T₂|)
    (hlipμ : ∀ᶠ i in l, ∀ T₁ ∈ Icc T₀ Tmax, ∀ T₂ ∈ Icc T₀ Tmax,
      |p i T₁ μ₀ 0 - p i T₂ μ₀ 0| ≤ K * |T₁ - T₂|)
    (heven : ∀ᶠ i in l, ∀ T ∈ Icc T₀ Tmax, p i T (-μ₀) 0 = p i T μ₀ 0)
    (hlim0 : ∀ T ∈ Icc T₀ Tmax, Tendsto (fun i => p i T 0 0) l (𝓝 (pInf T 0)))
    (hlimμ : ∀ T ∈ Icc T₀ Tmax, Tendsto (fun i => p i T μ₀ 0) l (𝓝 (pInf T μ₀)))
    (hpos : ∀ T ∈ Icc T₀ Tmax, 0 < pInf T μ₀ - pInf T 0)
    (hpert : ∀ᶠ i in l, ∀ T ∈ Icc T₀ Tmax, ∀ μ ∈ ({-μ₀, 0, μ₀} : Set ℝ), ∀ t',
      |p i T μ t' - p i T μ 0| ≤ Ct * |t'|) :
    ∃ δ₀ > 0, ∃ t'₀ > 0, ∀ᶠ i in l, ∀ T ∈ Icc T₀ Tmax, ∀ t' δ μ,
      |t'| ≤ t'₀ → |δ| < δ₀ → HasDerivAt (fun x => p i T x t') (-δ) μ →
      |μ| < μ₀ := by
  obtain ⟨g₀, hg₀, t'₀, ht'₀, hsec⟩ :=
    uniform_secants_compact hT hμ₀ hK hCt hlip0 hlipμ heven hlim0 hlimμ hpos hpert
  refine ⟨g₀ / (2 * μ₀), by positivity, t'₀, ht'₀, ?_⟩
  filter_upwards [hconv, hsec] with i hicon hisec T hTmem t' δ μ ht' hδ hd
  obtain ⟨hspos, hsneg⟩ := hisec T hTmem t' ht'
  exact abs_lt_of_secants (hicon T hTmem t') hμ₀ hspos hsneg hd hδ

end UniformSecants

#print axioms even_strictConvex_gap_pos
#print axioms abs_lt_of_secants
#print axioms uniform_tendsto_of_lipschitz_compact
#print axioms uniform_secants_compact
#print axioms uniform_mu_localization

end Hubbard.Density
