module

public import NoGo.WeakBound
public import NoGo.DensitySecant
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Conventional BKT lower bounds and the uniform `T_BKT(δ, t') → 0` limit (§1, §6)

This module proves:
* monotonicity and `EReal` iterated thermodynamic-then-IR limsup bounds for
  the weak-breaking logarithmic stiffness bound `Weak.LogBound`;
* explicit isotropic and anisotropic/nematic conventional homogeneous BKT
  criteria, including the exact `2 × 2` stiffness-tensor eigenvalue and Schur
  complement inequalities and the high-temperature diamagnetic cutoff
  `Tmax = π Dmax / (2 m^2)`;
* uniform exclusion of conventional BKT phases on `T ≥ T₀` for small
  `(|μ|, |t'|)` and for small `|δ| + |t'| / t`, yielding
  `T_BKT(δ, t') → 0` as `(δ, t') → (0, 0)`.

All conventional BKT assumptions are kept completely explicit per PR #108 §1 and §6.
-/

noncomputable section
namespace Hubbard.Density
open Filter Set Topology Hubbard.Ward Hubbard.Ward.Weak

section WeakLogLimit

/-- Monotonicity of `LogBound` in the infrared cutoff `x`. -/
theorem logBound_mono_cut {C x y r : ℝ} (hC : 0 ≤ C) (hb : LogBound C x r) (hxy : x ≤ y) :
    LogBound C y r := by
  refine ⟨lt_of_lt_of_le hb.1 hxy, fun hy => ?_⟩
  have hx16 : x ≤ 1 / 16 := hxy.trans hy
  have hypos : 0 < y := lt_of_lt_of_le hb.1 hxy
  have h1y : 1 ≤ 1 / y := (one_le_div hypos).mpr (by linarith)
  have hinv : 1 / y ≤ 1 / x := one_div_le_one_div_of_le hb.1 hxy
  have hlog_le : Real.log (1 / y) ≤ Real.log (1 / x) :=
    Real.log_le_log (by positivity) hinv
  have hlog_nn : 0 ≤ Real.log (1 / y) := Real.log_nonneg h1y
  have hden_pos : 0 < 1 + Real.log (1 / y) := by linarith
  exact (hb.2 hx16).trans (div_le_div_of_nonneg_left hC hden_pos (by linarith))

/-- Scaling `LogBound` by a nonnegative constant (e.g. cosine RMS factor `2`). -/
theorem logBound_mul_left {C x r s : ℝ} (hs : 0 ≤ s) (hb : LogBound C x r) :
    LogBound (s * C) x (s * r) := by
  refine ⟨hb.1, fun hx => ?_⟩
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hb.2 hx) hs

lemma cut_le_of_le {L n : ℕ} [NeZero L] {γ₁ γ₂ : ℝ} (h : γ₁ ≤ γ₂) :
    cut L n γ₁ ≤ cut L n γ₂ :=
  max_le_max_right (finiteCut L n) h

/-- Choosing a small positive cutoff `γ₀ < 1 / 16` forces
`C / (1 + log (1 / γ₀)) < B` for any `C ≥ 0` and `B > 0`. -/
theorem exists_gamma_lt_threshold {C B : ℝ} (hC : 0 ≤ C) (hB : 0 < B) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 16 ∧ C / (1 + Real.log (1 / γ₀)) < B := by
  let γ₀ : ℝ := min (1 / 16) (Real.exp (-(C / B))) / 2
  have hγpos : 0 < γ₀ := by
    have h1 : 0 < min (1 / 16) (Real.exp (-(C / B))) :=
      lt_min (by norm_num) (Real.exp_pos _)
    dsimp [γ₀]; linarith
  have hγ16 : γ₀ ≤ 1 / 16 := by
    have h1 : min (1 / 16) (Real.exp (-(C / B))) ≤ 1 / 16 := min_le_left _ _
    dsimp [γ₀]; linarith
  have hγexp : γ₀ < Real.exp (-(C / B)) := by
    have h1 : min (1 / 16) (Real.exp (-(C / B))) ≤ Real.exp (-(C / B)) := min_le_right _ _
    have h2 : 0 < Real.exp (-(C / B)) := Real.exp_pos _
    dsimp [γ₀]; linarith
  have hlog : Real.log γ₀ < -(C / B) := by
    have h := Real.log_lt_log hγpos hγexp
    rwa [Real.log_exp] at h
  have hlog_inv : C / B < Real.log (1 / γ₀) := by
    rw [one_div, Real.log_inv]; linarith
  have hden : 0 < 1 + Real.log (1 / γ₀) := by
    have hCB : 0 ≤ C / B := div_nonneg hC hB.le
    linarith
  refine ⟨γ₀, hγpos, hγ16, ?_⟩
  rw [div_lt_iff₀ hden]
  have hmul := (div_lt_iff₀ hB).mp hlog_inv
  nlinarith

/-- Iterated thermodynamic (`L → ∞`) then infrared (`q → 0`) `EReal` limsup
bound under a uniform finite-volume symmetry-breaking cutoff `γ ≤ γ₀`.
Neither convergence of `γ_L` nor convergence/nonnegativity of `r_L` is assumed. -/
theorem iterated_weak_limsup_le {α κ : Type*} {l : Filter α} [l.NeBot]
    {m : Filter κ} [m.NeBot] {C γ₀ : ℝ} (hC : 0 ≤ C) (hγ₀ : 0 < γ₀) (hγ16 : γ₀ ≤ 1 / 16)
    {q : α → ℝ} {L n : α → κ → ℕ} [∀ i k, NeZero (L i k)]
    {γ r : α → κ → ℝ}
    (hq : Tendsto q l (𝓝 0))
    (hq_nn : ∀ᶠ i in l, 0 ≤ q i)
    (hL : ∀ᶠ i in l, Tendsto (L i) m atTop)
    (hn : ∀ᶠ i in l, Tendsto (fun k => (n i k : ℝ) / (L i k : ℝ)) m (𝓝 (q i)))
    (hγ_le : ∀ᶠ i in l, ∀ᶠ k in m, γ i k ≤ γ₀)
    (hlog : ∀ᶠ i in l, ∀ᶠ k in m, LogBound C (cut (L i k) (n i k) (γ i k)) (r i k)) :
    limsup (fun i => limsup (fun k => (r i k : EReal)) m) l ≤
      ((C / (1 + Real.log (1 / γ₀)) : ℝ) : EReal) := by
  apply limsup_le_of_le (by isBoundedDefault)
  filter_upwards [hq.eventually (gt_mem_nhds hγ₀), hq_nn, hL, hn, hγ_le, hlog] with
    i hqi hqnn hLi hni hγi hlogi
  have hfc : Tendsto (fun k => finiteCut (L i k) (n i k)) m (𝓝 (q i)) :=
    finiteCut_tendsto hqnn hLi hni
  apply limsup_le_of_le (by isBoundedDefault)
  filter_upwards [hfc.eventually (gt_mem_nhds hqi), hγi, hlogi] with k hfk hγk hlogk
  have hcut_le : cut (L i k) (n i k) (γ i k) ≤ γ₀ :=
    max_le hγk hfk.le
  have hb : LogBound C γ₀ (r i k) := logBound_mono_cut hC hlogk hcut_le
  exact EReal.coe_le_coe (hb.2 hγ16)

/-- Single-limit thermodynamic/IR `EReal` limsup bound (covers uniform twist
`q = 0` with `n k = 0` as well as any diagonal sequence `n_k / L_k → 0`). -/
theorem single_weak_limsup_le {κ : Type*} {m : Filter κ} [m.NeBot]
    {C γ₀ : ℝ} (hC : 0 ≤ C) (hγ₀ : 0 < γ₀) (hγ16 : γ₀ ≤ 1 / 16)
    {L n : κ → ℕ} [∀ k, NeZero (L k)] {γ r : κ → ℝ}
    (hL : Tendsto L m atTop)
    (hn : Tendsto (fun k => (n k : ℝ) / (L k : ℝ)) m (𝓝 0))
    (hγ_le : ∀ᶠ k in m, γ k ≤ γ₀)
    (hlog : ∀ᶠ k in m, LogBound C (cut (L k) (n k) (γ k)) (r k)) :
    limsup (fun k => (r k : EReal)) m ≤
      ((C / (1 + Real.log (1 / γ₀)) : ℝ) : EReal) := by
  have hfc : Tendsto (fun k => finiteCut (L k) (n k)) m (𝓝 0) :=
    finiteCut_tendsto le_rfl hL hn
  apply limsup_le_of_le (by isBoundedDefault)
  filter_upwards [hfc.eventually (gt_mem_nhds hγ₀), hγ_le, hlog] with k hfk hγk hlogk
  have hcut_le : cut (L k) (n k) (γ k) ≤ γ₀ := max_le hγk hfk.le
  have hb : LogBound C γ₀ (r k) := logBound_mono_cut hC hlogk hcut_le
  exact EReal.coe_le_coe (hb.2 hγ16)

/-- Quarter-power scaling bound: `0 ≤ ε ≤ γ₀^4` implies `ε^(1/4) ≤ γ₀`. -/
lemma rpow_quarter_le {ε γ₀ : ℝ} (hε : 0 ≤ ε) (hγ₀ : 0 ≤ γ₀) (h : ε ≤ γ₀ ^ 4) :
    ε ^ (1 / 4 : ℝ) ≤ γ₀ := by
  calc ε ^ (1 / 4 : ℝ) ≤ (γ₀ ^ 4) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hε h (by norm_num)
    _ = (γ₀ ^ ((4 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) := by rw [Real.rpow_natCast]
    _ = γ₀ ^ ((4 : ℝ) * (1 / 4 : ℝ)) := by rw [← Real.rpow_mul hγ₀]; norm_num
    _ = γ₀ := by norm_num

end WeakLogLimit

section ConventionalBKT

/-- Symmetric `2 × 2` positive-definite phase-stiffness tensor `ρ` for a
homogeneous anisotropic/nematic BKT phase. -/
structure StiffnessTensor where
  ρxx : ℝ
  ρxy : ℝ
  ρyy : ℝ
  ρxx_pos : 0 < ρxx
  ρyy_pos : 0 < ρyy
  det_pos : 0 < ρxx * ρyy - ρxy ^ 2

namespace StiffnessTensor

def det (ρ : StiffnessTensor) : ℝ := ρ.ρxx * ρ.ρyy - ρ.ρxy ^ 2
def tr (ρ : StiffnessTensor) : ℝ := ρ.ρxx + ρ.ρyy
def disc (ρ : StiffnessTensor) : ℝ := Real.sqrt ((ρ.ρxx - ρ.ρyy) ^ 2 + 4 * ρ.ρxy ^ 2)
def eigMax (ρ : StiffnessTensor) : ℝ := (ρ.tr + ρ.disc) / 2
def eigMin (ρ : StiffnessTensor) : ℝ := (ρ.tr - ρ.disc) / 2

/-- Transverse `x`-response for wavevector `q` along `y`:
`ρ_xx - ρ_xy^2 / ρ_yy = det(ρ) / ρ_yy`. -/
def transverseX (ρ : StiffnessTensor) : ℝ := ρ.ρxx - ρ.ρxy ^ 2 / ρ.ρyy

lemma disc_sq (ρ : StiffnessTensor) :
    ρ.disc ^ 2 = (ρ.ρxx - ρ.ρyy) ^ 2 + 4 * ρ.ρxy ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma eigMin_mul_eigMax (ρ : StiffnessTensor) : ρ.eigMin * ρ.eigMax = ρ.det := by
  unfold eigMin eigMax tr det
  have hsq := ρ.disc_sq
  nlinarith

lemma ρyy_le_eigMax (ρ : StiffnessTensor) : ρ.ρyy ≤ ρ.eigMax := by
  unfold eigMax tr disc
  have habs : |ρ.ρxx - ρ.ρyy| ≤ Real.sqrt ((ρ.ρxx - ρ.ρyy) ^ 2 + 4 * ρ.ρxy ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ρ.ρxy])
  have h1 := neg_le_abs (ρ.ρxx - ρ.ρyy)
  linarith

lemma eigMax_pos (ρ : StiffnessTensor) : 0 < ρ.eigMax :=
  lt_of_lt_of_le ρ.ρyy_pos ρ.ρyy_le_eigMax

lemma eigMin_pos (ρ : StiffnessTensor) : 0 < ρ.eigMin := by
  have hmul := ρ.eigMin_mul_eigMax
  have hdet : 0 < ρ.det := ρ.det_pos
  have hmax : 0 < ρ.eigMax := ρ.eigMax_pos
  nlinarith

lemma eigMin_le_eigMax (ρ : StiffnessTensor) : ρ.eigMin ≤ ρ.eigMax := by
  unfold eigMin eigMax disc
  linarith [Real.sqrt_nonneg ((ρ.ρxx - ρ.ρyy) ^ 2 + 4 * ρ.ρxy ^ 2)]

lemma sqrt_det_le_eigMax (ρ : StiffnessTensor) : Real.sqrt ρ.det ≤ ρ.eigMax := by
  rw [← ρ.eigMin_mul_eigMax]
  calc Real.sqrt (ρ.eigMin * ρ.eigMax) ≤ Real.sqrt (ρ.eigMax * ρ.eigMax) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ρ.eigMin_le_eigMax ρ.eigMax_pos.le)
    _ = ρ.eigMax := Real.sqrt_mul_self ρ.eigMax_pos.le

lemma transverseX_eq_det_div (ρ : StiffnessTensor) :
    ρ.transverseX = ρ.det / ρ.ρyy := by
  unfold transverseX det
  field_simp [ρ.ρyy_pos.ne']

lemma eigMin_le_transverseX (ρ : StiffnessTensor) : ρ.eigMin ≤ ρ.transverseX := by
  rw [ρ.transverseX_eq_det_div, ← ρ.eigMin_mul_eigMax]
  have h1 : ρ.eigMin = ρ.eigMin * ρ.eigMax / ρ.eigMax := by
    field_simp [ρ.eigMax_pos.ne']
  conv_lhs => rw [h1]
  exact div_le_div_of_nonneg_left (mul_pos ρ.eigMin_pos ρ.eigMax_pos).le ρ.ρyy_pos ρ.ρyy_le_eigMax

end StiffnessTensor

/-- Explicit conventional isotropic homogeneous charge-`m` BKT phase criterion
(Nelson–Kosterlitz `ρ ≥ 2 T / π`, charge rigidity `D_c^⊥ = m^2 ρ ≤ Dmax`). -/
def IsotropicBKT (m Dmax T : ℝ) (Dc : EReal) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ 2 * T / Real.pi ≤ ρ ∧ m ^ 2 * ρ ≤ Dmax ∧ ((m ^ 2 * ρ : ℝ) : EReal) ≤ Dc

/-- Explicit conventional anisotropic/nematic homogeneous charge-`m` BKT phase
criterion (`√det(ρ) ≥ 2 T / π`, maximal-eigenvector diamagnetic bound
`m^2 eigMax(ρ) ≤ Dmax`, and `x`-transverse response `m^2 (ρ_xx - ρ_xy^2 / ρ_yy) ≤ D_c^⊥`). -/
def AnisotropicBKT (m Dmax T : ℝ) (Dc : EReal) : Prop :=
  ∃ ρ : StiffnessTensor,
    2 * T / Real.pi ≤ Real.sqrt ρ.det ∧
    m ^ 2 * ρ.eigMax ≤ Dmax ∧
    ((m ^ 2 * ρ.transverseX : ℝ) : EReal) ≤ Dc

/-- Combined conventional homogeneous charge-`m` BKT criterion (either isotropic
or anisotropic). -/
def ConventionalBKT (m Dmax T : ℝ) (Dc : EReal) : Prop :=
  IsotropicBKT m Dmax T Dc ∨ AnisotropicBKT m Dmax T Dc

/-- High-temperature diamagnetic cutoff `Tmax = π Dmax / (2 m^2)` above which
no conventional BKT phase (isotropic or anisotropic) can occur. -/
def bktCutoffTemp (m Dmax : ℝ) : ℝ :=
  Real.pi * Dmax / (2 * m ^ 2)

/-- Explicit uniform conventional BKT lower bound on `D_c^⊥` at temperature `T`,
taking the smaller of the isotropic and anisotropic bounds per PR #108 §1. -/
def bktLower (m Dmax T : ℝ) : ℝ :=
  min (2 * m ^ 2 * T / Real.pi) (m ^ 4 * (2 * T / Real.pi) ^ 2 / Dmax)

lemma bktCutoffTemp_pos {m Dmax : ℝ} (hm : 0 < m) (hD : 0 < Dmax) :
    0 < bktCutoffTemp m Dmax := by
  unfold bktCutoffTemp
  have := Real.pi_pos
  positivity

lemma bktLower_pos {m Dmax T : ℝ} (hm : 0 < m) (hD : 0 < Dmax) (hT : 0 < T) :
    0 < bktLower m Dmax T := by
  unfold bktLower
  have := Real.pi_pos
  exact lt_min (by positivity) (by positivity)

lemma bktLower_mono {m Dmax T₁ T₂ : ℝ} (hm : 0 < m) (hD : 0 < Dmax)
    (hT₁ : 0 ≤ T₁) (h12 : T₁ ≤ T₂) :
    bktLower m Dmax T₁ ≤ bktLower m Dmax T₂ := by
  unfold bktLower
  have hpi := Real.pi_pos
  refine min_le_min ?_ ?_
  · exact div_le_div_of_nonneg_right (by nlinarith) hpi.le
  · refine div_le_div_of_nonneg_right ?_ hD.le
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hdiv : 2 * T₁ / Real.pi ≤ 2 * T₂ / Real.pi :=
      div_le_div_of_nonneg_right (by linarith) hpi.le
    exact pow_le_pow_left₀ (by positivity) hdiv 2

/-- Any conventional homogeneous BKT phase (isotropic or anisotropic) obeys the
temperature upper bound `T ≤ π Dmax / (2 m^2)` from the ordinary diamagnetic
bound, independent of `μ`, `δ`, and `t'` (once `Dmax` bounds the hopping). -/
theorem ConventionalBKT.temp_le {m Dmax T : ℝ} {Dc : EReal}
    (hm : 0 < m) (h : ConventionalBKT m Dmax T Dc) :
    T ≤ bktCutoffTemp m Dmax := by
  have hpi := Real.pi_pos
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
  unfold bktCutoffTemp
  rw [le_div_iff₀ (by positivity : 0 < 2 * m ^ 2)]
  rcases h with ⟨ρ, _, hnk, hdia, _⟩ | ⟨ρ, hnk, hdia, _⟩
  · have h1 : 2 * T ≤ ρ * Real.pi := (div_le_iff₀ hpi).mp hnk
    have h2 : Real.pi * (m ^ 2 * ρ) ≤ Real.pi * Dmax :=
      mul_le_mul_of_nonneg_left hdia hpi.le
    nlinarith
  · have h1 : 2 * T / Real.pi ≤ ρ.eigMax :=
      hnk.trans ρ.sqrt_det_le_eigMax
    have h2 : 2 * T ≤ ρ.eigMax * Real.pi := (div_le_iff₀ hpi).mp h1
    have h3 : Real.pi * (m ^ 2 * ρ.eigMax) ≤ Real.pi * Dmax :=
      mul_le_mul_of_nonneg_left hdia hpi.le
    nlinarith

/-- Any conventional homogeneous BKT phase (isotropic or anisotropic) enforces
the explicit positive stiffness lower bound `bktLower m Dmax T ≤ Dc`. -/
theorem ConventionalBKT.stiffness_ge {m Dmax T : ℝ} {Dc : EReal}
    (hm : 0 < m) (hD : 0 < Dmax) (hT : 0 < T) (h : ConventionalBKT m Dmax T Dc) :
    ((bktLower m Dmax T : ℝ) : EReal) ≤ Dc := by
  have hpi := Real.pi_pos
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
  rcases h with ⟨ρ, _, hnk, _, hrig⟩ | ⟨ρ, hnk, hdia, hrig⟩
  · refine le_trans (EReal.coe_le_coe ?_) hrig
    refine (min_le_left _ _).trans ?_
    have h1 := mul_le_mul_of_nonneg_left hnk hm2.le
    have heq : m ^ 2 * (2 * T / Real.pi) = 2 * m ^ 2 * T / Real.pi := by ring
    linarith
  · refine le_trans (EReal.coe_le_coe ?_) hrig
    refine (min_le_right _ _).trans ?_
    have hsq : (2 * T / Real.pi) ^ 2 ≤ ρ.det := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * T / Real.pi) hnk 2
      rwa [Real.sq_sqrt (show 0 ≤ ρ.det from ρ.det_pos.le)] at h
    have hmin_ge : (2 * T / Real.pi) ^ 2 / (Dmax / m ^ 2) ≤ ρ.eigMin := by
      have hmax_le : ρ.eigMax ≤ Dmax / m ^ 2 :=
        (le_div_iff₀ hm2).mpr (by linarith [hdia])
      have hdet_div : ρ.eigMin = ρ.det / ρ.eigMax := by
        rw [← ρ.eigMin_mul_eigMax]; field_simp [ρ.eigMax_pos.ne']
      rw [hdet_div]
      calc (2 * T / Real.pi) ^ 2 / (Dmax / m ^ 2)
          ≤ ρ.det / (Dmax / m ^ 2) :=
            div_le_div_of_nonneg_right hsq (div_pos hD hm2).le
        _ ≤ ρ.det / ρ.eigMax :=
            div_le_div_of_nonneg_left ρ.det_pos.le ρ.eigMax_pos hmax_le
    have htran := hmin_ge.trans ρ.eigMin_le_transverseX
    have hmul := mul_le_mul_of_nonneg_left htran hm2.le
    have heq : m ^ 2 * ((2 * T / Real.pi) ^ 2 / (Dmax / m ^ 2)) =
        m ^ 4 * (2 * T / Real.pi) ^ 2 / Dmax := by
      field_simp [hD.ne', hm.ne']
    linarith

/-- If the thermodynamic transverse stiffness `Dc` falls strictly below
`bktLower m Dmax T`, then no conventional homogeneous charge-`m` BKT phase
occurs at temperature `T`. -/
theorem not_conventionalBKT_of_lt {m Dmax T B : ℝ} {Dc : EReal}
    (hm : 0 < m) (hD : 0 < Dmax) (hT : 0 < T)
    (hDc : Dc ≤ (B : EReal)) (hB : B < bktLower m Dmax T) :
    ¬ ConventionalBKT m Dmax T Dc := by
  intro h
  have hge := h.stiffness_ge hm hD hT
  have hle : ((bktLower m Dmax T : ℝ) : EReal) ≤ (B : EReal) := hge.trans hDc
  exact not_lt_of_ge (EReal.coe_le_coe_iff.mp hle) hB

end ConventionalBKT

section CriticalTempLimit

/-- Critical temperature supremum `T_BKT(δ, t')`: supremum of positive
temperatures supporting the phase predicate `P δ t' T`, taken as `0` when no
such positive temperature exists (per PR #108 review §6). -/
def tBKT (P : ℝ → ℝ → ℝ → Prop) (δ t' : ℝ) : ℝ :=
  sSup ({T : ℝ | 0 < T ∧ P δ t' T} ∪ {0})

lemma tBKT_nonneg {P : ℝ → ℝ → ℝ → Prop} {δ t' Tmax : ℝ}
    (hbdd : ∀ T, P δ t' T → T ≤ Tmax) :
    0 ≤ tBKT P δ t' := by
  apply le_csSup
  · refine ⟨max Tmax 0, fun T hT => ?_⟩
    rcases hT with ⟨_, hP⟩ | rfl
    · exact (hbdd T hP).trans (le_max_left _ _)
    · exact le_max_right _ _
  · exact Or.inr rfl

lemma tBKT_le_of_forall_not {P : ℝ → ℝ → ℝ → Prop} {δ t' T₀ : ℝ} (hT₀ : 0 ≤ T₀)
    (hnot : ∀ T, T₀ ≤ T → ¬ P δ t' T) :
    tBKT P δ t' ≤ T₀ := by
  apply csSup_le (Set.union_nonempty.mpr (Or.inr (Set.singleton_nonempty 0)))
  intro T hT
  rcases hT with ⟨_, hP⟩ | rfl
  · by_contra hgt
    exact hnot T (le_of_not_ge hgt) hP
  · exact hT₀

/-- Uniform dome-suppression limit `T_BKT(δ, t') → 0` as `(δ, t') → (0, 0)`:
if every `T₀ > 0` admits a neighborhood `|δ| + |t'| / t < η₀` excluding
`P δ t' T` for all `T ≥ T₀`, and `P` is uniformly bounded above in `T`, then
`tBKT P` tends to `0` at `(0, 0)`. -/
theorem tBKT_tendsto_zero {P : ℝ → ℝ → ℝ → Prop} {t Tmax : ℝ} (ht : 0 < t)
    (hbdd : ∀ δ t' T, P δ t' T → T ≤ Tmax)
    (hexcl : ∀ T₀ > 0, ∃ η₀ > 0, ∀ δ t', |δ| + |t'| / t < η₀ → ∀ T, T₀ ≤ T → ¬ P δ t' T) :
    Tendsto (fun p : ℝ × ℝ => tBKT P p.1 p.2) (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 0) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨η₀, hη₀, hnot⟩ := hexcl (ε / 2) (by linarith)
  refine ⟨min (η₀ / 2) (t * η₀ / 2), lt_min (by positivity) (by positivity), fun p hp => ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at hp
  have h1 : |p.1| < η₀ / 2 := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hp (min_le_left _ _))
  have h2 : |p.2| < t * η₀ / 2 :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hp (min_le_right _ _))
  have h2' : |p.2| / t < η₀ / 2 := by
    rw [div_lt_iff₀ ht]; linarith
  have hsmall : |p.1| + |p.2| / t < η₀ := by linarith
  have hnn : 0 ≤ tBKT P p.1 p.2 := tBKT_nonneg (hbdd p.1 p.2)
  have hle : tBKT P p.1 p.2 ≤ ε / 2 := tBKT_le_of_forall_not (by linarith) (hnot p.1 p.2 hsmall)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

end CriticalTempLimit

#print axioms logBound_mono_cut
#print axioms iterated_weak_limsup_le
#print axioms ConventionalBKT.temp_le
#print axioms ConventionalBKT.stiffness_ge
#print axioms not_conventionalBKT_of_lt
#print axioms tBKT_tendsto_zero

end Hubbard.Density
