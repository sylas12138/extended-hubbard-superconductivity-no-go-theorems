module

public import NoGo.DensityHubbard
public import NoGo.DensityBKT

@[expose] public section

/-!
# End-to-end §6 mean-density conversion and uniform `T_BKT(δ, t') → 0` limit

This module assembles the full §6 pipeline for the concrete 2D even-torus
full-Fock square-lattice Hubbard model (`NoGo.DensityHubbard`), combining:
* exact finite-volume thermodynamics (`NoGo.DensityThermo` + `NoGo.DensityHubbard`);
* full-CAR KMS analytic strip strict convexity (`NoGo.DensityStrip`);
* uniform compact-temperature secants and `|μ_L| < μ₀` localization (`NoGo.DensitySecant`);
* the microscopic weak-breaking Ward stiffness bound (`NoGo.WeakBound.Volume`);
* explicit isotropic and anisotropic conventional BKT criteria (`NoGo.DensityBKT`).

The only conditional inputs are kept completely explicit as structure fields:
1. `HubbardThermoLimit`: pointwise existence of the `t' = 0` thermodynamic
   pressure limit and the Araki–Moriya Theorem B variational/KMS equivalence.
2. `MicroscopicWardBound`: the §§1–5 uniform compact-temperature `Weak.Volume`
   stiffness bound.
3. `ConventionalBKT`: the explicit isotropic/anisotropic Nelson–Kosterlitz +
   ordinary diamagnetic rigidity criterion.
-/

noncomputable section
namespace Hubbard.Density
open Filter Set Topology Hubbard.Ward Hubbard.Ward.Weak

section EvenTorusAndSelection

/-- Sequence of positive even torus linear sizes `L_k = 2 (k + 1)`. -/
def evenSize (k : ℕ) : ℕ := 2 * (k + 1)

instance (k : ℕ) : NeZero (evenSize k) := ⟨by unfold evenSize; omega⟩

lemma evenSize_even (k : ℕ) : Even (evenSize k) := ⟨k + 1, by unfold evenSize; ring⟩

lemma tendsto_evenSize : Tendsto evenSize atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  exact ⟨b, fun k hk => by unfold evenSize; omega⟩

/-- Concrete allowed discrete wavevector index `n_L = ⌊q L / (2 π)⌋₊`
satisfying `2 π n_L / L → q` for every `q ≥ 0`. -/
def allowedMode (q : ℝ) (k : ℕ) : ℕ :=
  ⌊q * (evenSize k : ℝ) / (2 * Real.pi)⌋₊

lemma tendsto_allowedMode_div {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun k : ℕ => (allowedMode q k : ℝ) / (evenSize k : ℝ)) atTop
      (𝓝 (q / (2 * Real.pi))) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hL_atTop : Tendsto (fun k : ℕ => (evenSize k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_evenSize
  have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / (evenSize k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hL_atTop
  have hlow : Tendsto (fun k : ℕ => q / (2 * Real.pi) - 1 / (evenSize k : ℝ)) atTop
      (𝓝 (q / (2 * Real.pi))) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
  · intro k
    have hLpos : (0 : ℝ) < evenSize k := by exact_mod_cast NeZero.pos (evenSize k)
    have hlt := Nat.lt_floor_add_one (q * (evenSize k : ℝ) / (2 * Real.pi))
    have hdiv := div_le_div_of_nonneg_right hlt.le hLpos.le
    have hlhs : q * (evenSize k : ℝ) / (2 * Real.pi) / (evenSize k : ℝ) =
        q / (2 * Real.pi) := by field_simp [hLpos.ne', hpi.ne']
    have hrhs : ((allowedMode q k : ℝ) + 1) / (evenSize k : ℝ) =
        (allowedMode q k : ℝ) / (evenSize k : ℝ) + 1 / (evenSize k : ℝ) := by ring
    change q / (2 * Real.pi) - 1 / (evenSize k : ℝ) ≤ (allowedMode q k : ℝ) / (evenSize k : ℝ)
    change _ ≤ ((allowedMode q k : ℝ) + 1) / (evenSize k : ℝ) at hdiv
    linarith
  · intro k
    have hLpos : (0 : ℝ) < evenSize k := by exact_mod_cast NeZero.pos (evenSize k)
    have hle := Nat.floor_le (show 0 ≤ q * (evenSize k : ℝ) / (2 * Real.pi) by positivity)
    have hdiv := div_le_div_of_nonneg_right hle hLpos.le
    have hrhs : q * (evenSize k : ℝ) / (2 * Real.pi) / (evenSize k : ℝ) =
        q / (2 * Real.pi) := by field_simp [hLpos.ne', hpi.ne']
    change (allowedMode q k : ℝ) / (evenSize k : ℝ) ≤ q / (2 * Real.pi)
    change (allowedMode q k : ℝ) / (evenSize k : ℝ) ≤ _ at hdiv
    linarith

/-- Unique finite-volume chemical potential `μ_L` realizing mean density `1 - δ`
(i.e. `∂_μ p_L = -δ`) on an `L × L` full-Fock Hubbard torus, for `T > 0` and
`|δ| < 1`. -/
def muOfDensity (L : ℕ) [NeZero L] (t U T t' δ : ℝ) (hT : 0 < T) (hδ : |δ| < 1) : ℝ :=
  (hubbard_existsUnique_mu (L := L) t U hT t' hδ).choose

lemma muOfDensity_hasDerivAt (L : ℕ) [NeZero L] (t U T t' δ : ℝ) (hT : 0 < T) (hδ : |δ| < 1) :
    HasDerivAt (fun x => hubbardPressure L t U T x t') (-δ)
      (muOfDensity L t U T t' δ hT hδ) :=
  (hubbard_existsUnique_mu (L := L) t U hT t' hδ).choose_spec.1

lemma muOfDensity_unique (L : ℕ) [NeZero L] (t U T t' δ : ℝ) (hT : 0 < T) (hδ : |δ| < 1)
    {μ : ℝ} (hμ : HasDerivAt (fun x => hubbardPressure L t U T x t') (-δ) μ) :
    μ = muOfDensity L t U T t' δ hT hδ :=
  (hubbard_existsUnique_mu (L := L) t U hT t' hδ).choose_spec.2 μ hμ

end EvenTorusAndSelection

section ThermoLimitInterface

/-- Infinite-volume thermodynamic pressure limit at `t' = 0` for fixed `(t, U)`
together with the Araki–Moriya Theorem B variational/KMS characterization at
each `T > 0`. Evenness, `log 4` temperature Lipschitz continuity, strict
convexity in `μ`, positive compact-`T` pressure gaps, uniform finite-volume
secants, and uniform `|μ_L| < μ₀` localization are all DERIVED below. -/
structure HubbardThermoLimit (t U : ℝ) where
  pInf : ℝ → ℝ → ℝ
  tendsto_pressure : ∀ T > 0, ∀ μ : ℝ,
    Tendsto (fun k : ℕ => hubbardPressure (evenSize k) t U T μ 0) atTop (𝓝 (pInf T μ))
  alg : Type
  ring : Ring alg
  algebra : Algebra ℂ alg
  kms : ∀ T > 0, @VariationalKMS alg ring algebra (1 / T) (pInf T)

namespace HubbardThermoLimit

/-- Derived evenness of `p_∞^0(T, μ)` from finite-volume bipartite particle-hole
unitary invariance (`hubbard_pressure_even`). -/
theorem even {t U : ℝ} (TL : HubbardThermoLimit t U) {T : ℝ} (hT : 0 < T) (μ : ℝ) :
    TL.pInf T (-μ) = TL.pInf T μ := by
  have h1 := TL.tendsto_pressure T hT (-μ)
  have h2 := TL.tendsto_pressure T hT μ
  have heq : (fun k : ℕ => hubbardPressure (evenSize k) t U T (-μ) 0) =
      (fun k : ℕ => hubbardPressure (evenSize k) t U T μ 0) :=
    funext fun k => hubbard_pressure_even (evenSize_even k) t U T μ
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- Derived `log 4` temperature Lipschitz continuity of the thermodynamic
pressure `p_∞^0(T, μ)` on `(0, ∞)`. -/
theorem lip_temp {t U : ℝ} (TL : HubbardThermoLimit t U) (μ : ℝ)
    {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    |TL.pInf T₁ μ - TL.pInf T₂ μ| ≤ Real.log 4 * |T₁ - T₂| :=
  lipschitz_of_tendsto (l := atTop) (S := Ioi (0 : ℝ)) (K := Real.log 4)
    (fn := fun k T => hubbardPressure (evenSize k) t U T μ 0)
    (f := fun T => TL.pInf T μ)
    (Eventually.of_forall fun k _ h1 _ h2 =>
      hubbard_pressure_lip_temp (L := evenSize k) t U μ 0 h1 h2)
    (fun T hT => TL.tendsto_pressure T hT μ) T₁ hT₁ T₂ hT₂

/-- Derived uniform convergence of `p_L(T, μ, 0) → p_∞^0(T, μ)` on every
compact positive-temperature interval `[T₀, Tmax]`. -/
theorem uniform_tendsto_compact {t U : ℝ} (TL : HubbardThermoLimit t U)
    {T₀ Tmax : ℝ} (hT₀ : 0 < T₀) (μ : ℝ) :
    ∀ ε > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ T ∈ Icc T₀ Tmax,
      |hubbardPressure (evenSize k) t U T μ 0 - TL.pInf T μ| < ε := by
  intro ε hε
  have hK : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hu := uniform_tendsto_of_lipschitz_compact (l := atTop) (S := Icc T₀ Tmax)
    (fn := fun k T => hubbardPressure (evenSize k) t U T μ 0)
    (f := fun T => TL.pInf T μ)
    isCompact_Icc hK
    (Eventually.of_forall fun k T₁ h1 T₂ h2 =>
      hubbard_pressure_lip_temp (L := evenSize k) t U μ 0
        (lt_of_lt_of_le hT₀ h1.1) (lt_of_lt_of_le hT₀ h2.1))
    (fun T hTm => TL.tendsto_pressure T (lt_of_lt_of_le hT₀ hTm.1) μ) ε hε
  exact Filter.eventually_atTop.mp hu

/-- Derived strict convexity of `p_∞^0(T, ·)` at every `T > 0` via full-CAR
KMS analytic strip uniqueness (`VariationalKMS.strictConvexOn`). -/
theorem strictConvex_mu {t U : ℝ} (TL : HubbardThermoLimit t U) {T : ℝ} (hT : 0 < T) :
    StrictConvexOn ℝ Set.univ (TL.pInf T) := by
  let _ : Ring TL.alg := TL.ring
  let _ : Algebra ℂ TL.alg := TL.algebra
  exact (TL.kms T hT).strictConvexOn (div_pos one_pos hT)

/-- Derived Eq. (12) of PR #108 §6: strictly positive even pressure gap
`Δp(T, μ₀) = p_∞^0(T, μ₀) - p_∞^0(T, 0) > 0` for every `T > 0, μ₀ > 0`. -/
theorem gap_pos {t U : ℝ} (TL : HubbardThermoLimit t U) {T μ₀ : ℝ}
    (hT : 0 < T) (hμ₀ : 0 < μ₀) :
    0 < TL.pInf T μ₀ - TL.pInf T 0 :=
  even_strictConvex_gap_pos (TL.strictConvex_mu hT) (TL.even hT) hμ₀

/-- Derived Eq. (13) of PR #108 §6: uniform finite-volume secant lower bounds
on every compact positive-temperature interval `[T₀, Tmax]`. -/
theorem uniform_secants {t U : ℝ} (TL : HubbardThermoLimit t U)
    {T₀ Tmax μ₀ : ℝ} (hT₀ : 0 < T₀) (hT : T₀ ≤ Tmax) (hμ₀ : 0 < μ₀) :
    ∃ g₀ > 0, ∃ t'₀ > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ T ∈ Icc T₀ Tmax, ∀ t', |t'| ≤ t'₀ →
      g₀ / (2 * μ₀) ≤
        (hubbardPressure (evenSize k) t U T μ₀ t' -
          hubbardPressure (evenSize k) t U T 0 t') / μ₀ ∧
      g₀ / (2 * μ₀) ≤
        (hubbardPressure (evenSize k) t U T (-μ₀) t' -
          hubbardPressure (evenSize k) t U T 0 t') / μ₀ := by
  have hK : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hsec := uniform_secants_compact (l := atTop) (p := fun k T μ t' =>
      hubbardPressure (evenSize k) t U T μ t') (pInf := TL.pInf)
    hT hμ₀ hK (by norm_num : (0 : ℝ) ≤ 8)
    (Eventually.of_forall fun k T₁ h1 T₂ h2 =>
      hubbard_pressure_lip_temp t U 0 0 (lt_of_lt_of_le hT₀ h1.1) (lt_of_lt_of_le hT₀ h2.1))
    (Eventually.of_forall fun k T₁ h1 T₂ h2 =>
      hubbard_pressure_lip_temp t U μ₀ 0 (lt_of_lt_of_le hT₀ h1.1) (lt_of_lt_of_le hT₀ h2.1))
    (Eventually.of_forall fun k T _ => hubbard_pressure_even (evenSize_even k) t U T μ₀)
    (fun T hTm => TL.tendsto_pressure T (lt_of_lt_of_le hT₀ hTm.1) 0)
    (fun T hTm => TL.tendsto_pressure T (lt_of_lt_of_le hT₀ hTm.1) μ₀)
    (fun T hTm => TL.gap_pos (lt_of_lt_of_le hT₀ hTm.1) hμ₀)
    (Eventually.of_forall fun k T hTm μ _ t' => by
      simpa [sub_zero] using
        hubbard_pressure_lip_t' (L := evenSize k) t U (lt_of_lt_of_le hT₀ hTm.1) μ t' 0)
  obtain ⟨g₀, hg₀, t'₀, ht'₀, hev⟩ := hsec
  rw [Filter.eventually_atTop] at hev
  obtain ⟨k₀, hk₀⟩ := hev
  exact ⟨g₀, hg₀, t'₀, ht'₀, k₀, hk₀⟩

/-- Derived uniform chemical-potential localization on `[T₀, Tmax]` for the
exact unique finite-volume `muOfDensity`: small `|δ|` and `|t'|` force
`|μ_L| < μ₀` uniformly in `T ∈ [T₀, Tmax]` and large even torus size `L_k`. -/
theorem uniform_mu_localization {t U : ℝ} (TL : HubbardThermoLimit t U)
    {T₀ Tmax μ₀ : ℝ} (hT₀ : 0 < T₀) (hT : T₀ ≤ Tmax) (hμ₀ : 0 < μ₀) :
    ∃ δ₀ > 0, ∃ hδ₀1 : δ₀ ≤ 1, ∃ t'₀ > 0, ∃ k₀ : ℕ,
      ∀ k ≥ k₀, ∀ T (hTm : T ∈ Icc T₀ Tmax), ∀ t' δ,
        |t'| ≤ t'₀ → (hδ : |δ| < δ₀) →
        |muOfDensity (evenSize k) t U T t' δ (lt_of_lt_of_le hT₀ hTm.1) (lt_of_lt_of_le hδ hδ₀1)| <
          μ₀ := by
  have hK : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hloc := Hubbard.Density.uniform_mu_localization (l := atTop)
    (p := fun k T μ t' => hubbardPressure (evenSize k) t U T μ t') (pInf := TL.pInf)
    hT hμ₀ hK (by norm_num : (0 : ℝ) ≤ 8)
    (Eventually.of_forall fun k T hTm t' =>
      hubbard_pressure_convex_mu (L := evenSize k) t U (lt_of_lt_of_le hT₀ hTm.1) t')
    (Eventually.of_forall fun k T₁ h1 T₂ h2 =>
      hubbard_pressure_lip_temp t U 0 0 (lt_of_lt_of_le hT₀ h1.1) (lt_of_lt_of_le hT₀ h2.1))
    (Eventually.of_forall fun k T₁ h1 T₂ h2 =>
      hubbard_pressure_lip_temp t U μ₀ 0 (lt_of_lt_of_le hT₀ h1.1) (lt_of_lt_of_le hT₀ h2.1))
    (Eventually.of_forall fun k T _ => hubbard_pressure_even (evenSize_even k) t U T μ₀)
    (fun T hTm => TL.tendsto_pressure T (lt_of_lt_of_le hT₀ hTm.1) 0)
    (fun T hTm => TL.tendsto_pressure T (lt_of_lt_of_le hT₀ hTm.1) μ₀)
    (fun T hTm => TL.gap_pos (lt_of_lt_of_le hT₀ hTm.1) hμ₀)
    (Eventually.of_forall fun k T hTm μ _ t' => by
      simpa [sub_zero] using
        hubbard_pressure_lip_t' (L := evenSize k) t U (lt_of_lt_of_le hT₀ hTm.1) μ t' 0)
  obtain ⟨δ₁, hδ₁, t'₀, ht'₀, hev⟩ := hloc
  rw [Filter.eventually_atTop] at hev
  obtain ⟨k₀, hk₀⟩ := hev
  refine ⟨min δ₁ 1, lt_min hδ₁ one_pos, min_le_right _ _, t'₀, ht'₀, k₀, ?_⟩
  intro k hk T hTm t' δ ht' hδ
  have hδlt1 : |δ| < 1 := lt_of_lt_of_le hδ (min_le_right _ _)
  have hδltδ₁ : |δ| < δ₁ := lt_of_lt_of_le hδ (min_le_left _ _)
  have hTpos : 0 < T := lt_of_lt_of_le hT₀ hTm.1
  exact hk₀ k hk T hTm t' δ (muOfDensity (evenSize k) t U T t' δ hTpos hδlt1)
    ht' hδltδ₁ (muOfDensity_hasDerivAt (evenSize k) t U T t' δ hTpos hδlt1)

end HubbardThermoLimit

end ThermoLimitInterface

section MicroscopicWardInterface

/-- Symmetry-breaking parameter `ε = max(|μ|, |t'|) / J` and `γ = ε^(1/4)`
from PR #108 §1. -/
def epsBreak (J μ t' : ℝ) : ℝ := max |μ| |t'| / J
def gammaBreak (J μ t' : ℝ) : ℝ := (epsBreak J μ t') ^ (1 / 4 : ℝ)

lemma epsBreak_nonneg {J : ℝ} (hJ : 0 < J) (μ t' : ℝ) : 0 ≤ epsBreak J μ t' :=
  div_nonneg (le_trans (abs_nonneg μ) (le_max_left _ _)) hJ.le

lemma gammaBreak_nonneg {J : ℝ} (hJ : 0 < J) (μ t' : ℝ) : 0 ≤ gammaBreak J μ t' :=
  Real.rpow_nonneg (epsBreak_nonneg hJ μ t') _

lemma gammaBreak_le_of_bounds {J γ₀ μ t' : ℝ} (hJ : 0 < J) (hγ₀ : 0 ≤ γ₀)
    (hμ : |μ| ≤ J * γ₀ ^ 4) (ht' : |t'| ≤ J * γ₀ ^ 4) :
    gammaBreak J μ t' ≤ γ₀ := by
  apply rpow_quarter_le (epsBreak_nonneg hJ μ t') hγ₀
  unfold epsBreak
  rw [div_le_iff₀ hJ]
  have hmax : max |μ| |t'| ≤ J * γ₀ ^ 4 := max_le hμ ht'
  linarith

/-- Microscopic weak-breaking Ward stiffness bound from PR #108 §§1–5,
expressed directly in terms of `Hubbard.Ward.Weak.Volume` with constants
uniform on every compact positive-temperature interval `[T₀, Tmax]`. -/
structure MicroscopicWardBound (t U J : ℝ) where
  /-- Finite-volume charge curvature `F_c''(0)` on an `L × L` torus at
  wavevector index `n`, temperature `T`, chemical potential `μ`, diagonal
  hopping `t'`. -/
  curvature : ∀ (L : ℕ) [NeZero L], ℕ → ℝ → ℝ → ℝ → ℝ
  /-- Uniform compact-`T` finite-volume `Weak.Volume` realization whenever
  `|μ| ≤ J` and `|t'| ≤ J`. -/
  compact_volume : ∀ T₀ Tmax : ℝ, 0 < T₀ → T₀ ≤ Tmax →
    ∃ C ≥ 0, ∃ D ≥ 0, ∀ (k : ℕ) (n : ℕ) (T : ℝ),
      T ∈ Icc T₀ Tmax → ∀ μ t' : ℝ, |μ| ≤ J → |t'| ≤ J →
        Nonempty (Volume (1 / T) (gammaBreak J μ t') C D (evenSize k) n (curvature (evenSize k) n T μ t'))

/-- Normalized thermodynamic transverse rigidity `D_c^⊥ = limsup_{q→0+} limsup_{L→∞} 2 F_c''(0)`
at fixed `(T, μ, t')`. -/
def stiffnessGC {t U J : ℝ} (W : MicroscopicWardBound t U J) (T μ t' : ℝ) : EReal :=
  limsup
    (fun q : ℝ => limsup
      (fun k : ℕ => (2 * W.curvature (evenSize k) (allowedMode q k) T μ t' : EReal)) atTop)
    (𝓝[>] (0 : ℝ))

/-- Normalized thermodynamic transverse rigidity `D_c^⊥` in the grand-canonical
mean-density `1 - δ` ensemble, selecting the unique finite-volume chemical
potential `μ_L = muOfDensity (evenSize k) t U T t' δ` at each even torus size. -/
def stiffnessDensity {t U J : ℝ} (W : MicroscopicWardBound t U J) (T δ t' : ℝ) : EReal :=
  if h : 0 < T ∧ |δ| < 1 then
    limsup
      (fun q : ℝ => limsup
        (fun k : ℕ =>
          (2 * W.curvature (evenSize k) (allowedMode q k) T
            (muOfDensity (evenSize k) t U T t' δ h.1 h.2) t' : EReal)) atTop)
      (𝓝[>] (0 : ℝ))
  else 0

/-- Uniform `LogBound` on a compact temperature interval `[T₀, Tmax]` derived
from `MicroscopicWardBound` via `Weak.charge_log`. -/
lemma compact_logBound {t U J : ℝ} (hJ : 0 < J) (W : MicroscopicWardBound t U J)
    {T₀ Tmax : ℝ} (hT₀ : 0 < T₀) (hT : T₀ ≤ Tmax) :
    ∃ K ≥ 0, ∀ (k : ℕ) (n : ℕ) (T : ℝ),
      T ∈ Icc T₀ Tmax → ∀ μ t' : ℝ, |μ| ≤ J → |t'| ≤ J →
        LogBound K (cut (evenSize k) n (gammaBreak J μ t')) (2 * W.curvature (evenSize k) n T μ t') := by
  obtain ⟨C, hC, D, hD, hvol⟩ := W.compact_volume T₀ Tmax hT₀ hT
  let K : ℝ := 2 * (4 * boundConst C D * Tmax)
  have hbc : 0 ≤ boundConst C D := boundConst_nn hC hD
  have hK : 0 ≤ K := by
    have hTm : 0 < Tmax := lt_of_lt_of_le hT₀ hT
    dsimp [K]; positivity
  refine ⟨K, hK, fun k n T hTm μ t' hμ ht' => ?_⟩
  have hTpos : 0 < T := lt_of_lt_of_le hT₀ hTm.1
  have hβpos : 0 < 1 / T := div_pos one_pos hTpos
  obtain ⟨vol⟩ := hvol k n T hTm μ t' hμ ht'
  have hcl := charge_log (L := evenSize k) hβpos hD (gammaBreak_nonneg hJ μ t') vol
  have hcc_le : chargeConst (1 / T) C D ≤ 4 * boundConst C D * Tmax := by
    rw [chargeConst, one_div, div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_left hTm.2 (by positivity)
  have hcl' : LogBound (4 * boundConst C D * Tmax) (cut (evenSize k) n (gammaBreak J μ t'))
      (W.curvature (evenSize k) n T μ t') := by
    refine ⟨hcl.1, fun hx => (hcl.2 hx).trans ?_⟩
    have hlog : 0 ≤ Real.log (1 / cut (evenSize k) n (gammaBreak J μ t')) :=
      Real.log_nonneg ((one_le_div hcl.1).mpr (by linarith))
    exact div_le_div_of_nonneg_right hcc_le (by linarith)
  exact logBound_mul_left (by norm_num : (0 : ℝ) ≤ 2) hcl'

end MicroscopicWardInterface

section MainTheorems

/-- Helper: `q ↦ q / (2 π)` tends to `0` along `𝓝[>] 0` and is eventually `≥ 0`. -/
lemma tendsto_div_two_pi_nhdsGT :
    Tendsto (fun q : ℝ => q / (2 * Real.pi)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h : Tendsto (fun q : ℝ => q / (2 * Real.pi)) (𝓝 (0 : ℝ)) (𝓝 (0 / (2 * Real.pi))) :=
    (continuous_id.div_const (2 * Real.pi)).tendsto 0
  rw [zero_div] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- **Pure stiffness theorem (no BKT phenomenology needed)**:
for every compact temperature interval `[T₀, Tmax]` and every positive target
bound `B > 0`, sufficiently small `|δ|` and `|t'|` force the grand-canonical
mean-density transverse stiffness `stiffnessDensity W T δ t' < B` uniformly
for all `T ∈ [T₀, Tmax]`. -/
theorem mean_density_stiffness_lt
    {t U J : ℝ} (hJ : 0 < J)
    (TL : HubbardThermoLimit t U) (W : MicroscopicWardBound t U J)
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
    TL.uniform_mu_localization hT₀ hT hμ₀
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
theorem mean_density_twist_stiffness_lt
    {t U J : ℝ} (hJ : 0 < J)
    (TL : HubbardThermoLimit t U) (W : MicroscopicWardBound t U J)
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
    TL.uniform_mu_localization hT₀ hT hμ₀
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
theorem open_neighborhood_excludes_bkt
    {t U J m Dmax T₀ : ℝ} (hJ : 0 < J) (hm : 0 < m) (hD : 0 < Dmax) (hT₀ : 0 < T₀)
    (W : MicroscopicWardBound t U J) :
    ∃ ε₀ > 0, ε₀ ≤ 1 ∧ ∀ T ≥ T₀, ∀ μ t' : ℝ, max |μ| |t'| / J ≤ ε₀ →
      ¬ ConventionalBKT m Dmax T (stiffnessGC W T μ t') := by
  let Tmax : ℝ := max T₀ (bktCutoffTemp m Dmax)
  have hTle : T₀ ≤ Tmax := le_max_left _ _
  obtain ⟨K, hK, hlog⟩ := compact_logBound hJ W hT₀ hTle
  obtain ⟨γ₀, hγ₀, hγ16, hB'⟩ := exists_gamma_lt_threshold hK (bktLower_pos hm hD hT₀)
  let ε₀ : ℝ := min 1 (γ₀ ^ 4)
  have hε₀ : 0 < ε₀ := lt_min one_pos (pow_pos hγ₀ 4)
  refine ⟨ε₀, hε₀, min_le_left _ _, fun T hTge μ t' hε => ?_⟩
  by_cases hTmax : T ≤ Tmax
  · have hTm : T ∈ Icc T₀ Tmax := ⟨hTge, hTmax⟩
    have hTpos : 0 < T := lt_of_lt_of_le hT₀ hTge
    have hε_le1 : max |μ| |t'| / J ≤ 1 := hε.trans (min_le_left _ _)
    have hε_leγ : max |μ| |t'| / J ≤ γ₀ ^ 4 := hε.trans (min_le_right _ _)
    have hmax_le_J : max |μ| |t'| ≤ J := (div_le_one hJ).mp hε_le1
    have hμJ : |μ| ≤ J := (le_max_left _ _).trans hmax_le_J
    have ht'J : |t'| ≤ J := (le_max_right _ _).trans hmax_le_J
    have hγ_le : gammaBreak J μ t' ≤ γ₀ :=
      rpow_quarter_le (epsBreak_nonneg hJ μ t') hγ₀.le hε_leγ
    have hpi : 0 < 2 * Real.pi := by positivity
    have hDc : stiffnessGC W T μ t' ≤ ((K / (1 + Real.log (1 / γ₀)) : ℝ) : EReal) := by
      refine iterated_weak_limsup_le (l := 𝓝[>] (0 : ℝ)) (m := atTop)
        (q := fun q : ℝ => q / (2 * Real.pi))
        (L := fun _ k => evenSize k)
        (n := fun q k => allowedMode q k)
        (γ := fun _ _ => gammaBreak J μ t')
        (r := fun q k => 2 * W.curvature (evenSize k) (allowedMode q k) T μ t')
        hK hγ₀ hγ16 tendsto_div_two_pi_nhdsGT ?_ ?_ ?_ ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with q hq
        exact div_nonneg (le_of_lt hq) hpi.le
      · exact Eventually.of_forall fun _ => tendsto_evenSize
      · filter_upwards [self_mem_nhdsWithin] with q hq
        exact tendsto_allowedMode_div (le_of_lt hq)
      · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => hγ_le
      · exact Eventually.of_forall fun q => Eventually.of_forall fun k =>
          hlog k (allowedMode q k) T hTm μ t' hμJ ht'J
    have hB_lt_T : K / (1 + Real.log (1 / γ₀)) < bktLower m Dmax T :=
      lt_of_lt_of_le hB' (bktLower_mono hm hD hT₀.le hTge)
    exact not_conventionalBKT_of_lt hm hD hTpos hDc hB_lt_T
  · intro hBKT
    have hle := hBKT.temp_le hm
    have hcut : bktCutoffTemp m Dmax ≤ Tmax := le_max_right _ _
    linarith

/-- **Mean-density exclusion corollary (§1 & §6)**:
for fixed `t > 0, U` and every `T₀ > 0`, there exists `η₀ ∈ (0, 1]` such that
`|δ| + |t'| / t < η₀` excludes any conventional homogeneous charge-`m` BKT
phase (isotropic or anisotropic) at ALL `T ≥ T₀` in the thermodynamic limit of
the grand-canonical mean-density `1 - δ` ensembles. -/
theorem mean_density_excludes_bkt
    {t U J m Dmax T₀ : ℝ} (ht : 0 < t) (hJ : 0 < J) (hm : 0 < m)
    (hD : 0 < Dmax) (hT₀ : 0 < T₀)
    (TL : HubbardThermoLimit t U) (W : MicroscopicWardBound t U J) :
    ∃ η₀ > 0, η₀ ≤ 1 ∧ ∀ δ t', |δ| + |t'| / t < η₀ →
      ∀ T ≥ T₀, ¬ ConventionalBKT m Dmax T (stiffnessDensity W T δ t') := by
  let Tmax : ℝ := max T₀ (bktCutoffTemp m Dmax)
  have hTle : T₀ ≤ Tmax := le_max_left _ _
  obtain ⟨δ₀, hδ₀, t'₀, ht'₀, hδ₀1, B', hB'lt, hstiff⟩ :=
    mean_density_stiffness_lt hJ TL W hT₀ hTle (bktLower_pos hm hD hT₀)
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

/-- Critical temperature supremum `T_BKT(δ, t')` for conventional homogeneous
charge-`m` BKT order in the grand-canonical mean-density `1 - δ` ensemble
(taken as `0` if no such phase exists). -/
def hubbardTBKT {t U J : ℝ} (W : MicroscopicWardBound t U J) (m Dmax : ℝ) (δ t' : ℝ) : ℝ :=
  tBKT (fun d tp T => 0 < T ∧ |d| < 1 ∧ ConventionalBKT m Dmax T (stiffnessDensity W T d tp)) δ t'

/-- **Main §6 Dome-Suppression Limit Theorem**:
In the grand-canonical mean-density `1 - δ` ensemble of the 2D square-lattice
Hubbard model at fixed `t > 0` and finite `U`, the conventional charge-`m` BKT
critical temperature satisfies `T_BKT(δ, t') → 0` as `(δ, t') → (0, 0)`. -/
theorem mean_density_tBKT_tendsto_zero
    {t U J m Dmax : ℝ} (ht : 0 < t) (hJ : 0 < J) (hm : 0 < m) (hD : 0 < Dmax)
    (TL : HubbardThermoLimit t U) (W : MicroscopicWardBound t U J) :
    Tendsto (fun p : ℝ × ℝ => hubbardTBKT W m Dmax p.1 p.2)
      (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 0) := by
  refine tBKT_tendsto_zero (Tmax := bktCutoffTemp m Dmax) ht ?_ ?_
  · intro δ t' T ⟨_, _, hBKT⟩
    exact hBKT.temp_le hm
  · intro T₀ hT₀
    obtain ⟨η₀, hη₀, _, hexcl⟩ := mean_density_excludes_bkt ht hJ hm hD hT₀ TL W
    exact ⟨η₀, hη₀, fun δ t' hsmall T hTge ⟨_, _, hBKT⟩ => hexcl δ t' hsmall T hTge hBKT⟩

/-- Specialization to conventional charge-`2e` BKT superconductivity (`m = 2`). -/
theorem charge2e_tBKT_tendsto_zero
    {t U J Dmax : ℝ} (ht : 0 < t) (hJ : 0 < J) (hD : 0 < Dmax)
    (TL : HubbardThermoLimit t U) (W : MicroscopicWardBound t U J) :
    Tendsto (fun p : ℝ × ℝ => hubbardTBKT W 2 Dmax p.1 p.2)
      (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 0) :=
  mean_density_tBKT_tendsto_zero ht hJ (by norm_num) hD TL W

/-- Specialization to conventional charge-`4e` BKT superconductivity (`m = 4`). -/
theorem charge4e_tBKT_tendsto_zero
    {t U J Dmax : ℝ} (ht : 0 < t) (hJ : 0 < J) (hD : 0 < Dmax)
    (TL : HubbardThermoLimit t U) (W : MicroscopicWardBound t U J) :
    Tendsto (fun p : ℝ × ℝ => hubbardTBKT W 4 Dmax p.1 p.2)
      (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 0) :=
  mean_density_tBKT_tendsto_zero ht hJ (by norm_num) hD TL W

end MainTheorems

#print axioms HubbardThermoLimit.even
#print axioms HubbardThermoLimit.lip_temp
#print axioms HubbardThermoLimit.uniform_tendsto_compact
#print axioms HubbardThermoLimit.strictConvex_mu
#print axioms HubbardThermoLimit.gap_pos
#print axioms HubbardThermoLimit.uniform_secants
#print axioms HubbardThermoLimit.uniform_mu_localization
#print axioms mean_density_stiffness_lt
#print axioms mean_density_twist_stiffness_lt
#print axioms open_neighborhood_excludes_bkt
#print axioms mean_density_excludes_bkt
#print axioms mean_density_tBKT_tendsto_zero
#print axioms charge2e_tBKT_tendsto_zero
#print axioms charge4e_tBKT_tendsto_zero

end Hubbard.Density
