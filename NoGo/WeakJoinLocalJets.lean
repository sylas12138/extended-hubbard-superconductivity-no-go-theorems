module

public import NoGo.WeakJoinDerivList
public import Mathlib.Analysis.Analytic.IteratedFDeriv

@[expose] public section

/-!
# Uniform `ε`-independent `k ≤ 4` source-derivative bounds, exact local support,
# disjoint-anchor commutation, and augmented-torus Schur weights (§3 Eq. (6))

This module completes the microscopic §3 source-derivative side of PR #108:
1. Exact identification of iterated directional derivatives `derivsList vs f x`
   with `iteratedFDeriv ℝ vs.length f x` and a general noncommutative Leibniz rule
   for `fun x => g x * h x` plus the universal exponential bound
   `‖derivsList vs (fun x => exp (A x)) 0‖ ≤ (vs.map (fun v => ‖A v‖)).prod`.
2. Exact Eq. (6) of PR #108 §3: for EVERY order `1 ≤ k ≤ 4` and EVERY mixed
   `(ax, ay)` coordinate tuple `ls : List (Bool × Label L)`:
   - Exact local anchor vanishing whenever labels lie on different base cells,
     different edge directions, or mix a site label with a nearest-neighbor link;
   - Uniform `ε`- and `L`-independent operator norm bound
     `‖∂^k K_src(0)[ls]‖ ≤ 20 * β * J` and `‖∂^k K_diag(0)[ls]‖ ≤ 20 * β * J`
     whenever `0 ≤ γ ≤ 1`, `|t| ≤ J`, `|t'| ≤ J γ^4`, `|μ| ≤ J γ^4`;
   - Exact even-CAR commutation `Cmt (∂^{k₁} K_diag(0)[ls₁]) (∂^{k₂} K_diag(0)[ls₂]) = 0`
     whenever the anchor cell supports `anchorSupport` of their anchors are disjoint.
3. Self-contained volume-uniform 2D augmented-torus `Schur` bound for exponential
   weights on `Label L = Cell L × Option Dir` with constant
   `5 * C₀ * (2 / (1 - exp (-(c / 2))))^2`, independent of `L` and `γ`, yielding
   `microscopic_finite_charge_expWeight` and `microscopic_charge_eps_expWeight`.
-/

noncomputable section
namespace Hubbard.Ward.Weak

open Matrix Finset Filter Topology NormedSpace Spectral TraceJet Geometry Bridge Torus
open scoped ContDiff Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 500000

section SourceDerivatives

variable {L : ℕ} [NeZero L]

theorem norm_ax_le : ‖ax‖ ≤ (1 / 2 : ℝ) := by
  have hsq : ‖ax‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have h1 := CStarRing.norm_star_mul_self (x := ax)
    rw [axes_star.1, neg_mul, ax_sq, norm_neg, norm_smul] at h1
    have hq : ‖(-1 / 4 : ℂ)‖ = 1 / 4 := by
      rw [show (-1 / 4 : ℂ) = ((-1 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
      norm_num
    have h1_one : ‖(1 : M₂)‖ ≤ 1 := by
      have h := CStarRing.norm_star_mul_self (x := (1 : M₂))
      rw [star_one, one_mul] at h
      nlinarith [norm_nonneg (1 : M₂)]
    rw [hq] at h1
    nlinarith [norm_nonneg ax]
  nlinarith [norm_nonneg ax]

theorem norm_ay_le : ‖ay‖ ≤ (1 / 2 : ℝ) := by
  have hsq : ‖ay‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have h1 := CStarRing.norm_star_mul_self (x := ay)
    rw [axes_star.2.1, neg_mul, ay_sq, norm_neg, norm_smul] at h1
    have hq : ‖(-1 / 4 : ℂ)‖ = 1 / 4 := by
      rw [show (-1 / 4 : ℂ) = ((-1 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
      norm_num
    have h1_one : ‖(1 : M₂)‖ ≤ 1 := by
      have h := CStarRing.norm_star_mul_self (x := (1 : M₂))
      rw [star_one, one_mul] at h
      nlinarith [norm_nonneg (1 : M₂)]
    rw [hq] at h1
    nlinarith [norm_nonneg ay]
  nlinarith [norm_nonneg ay]

theorem norm_axisMat_le (b : Bool) : ‖axisMat b‖ ≤ (1 / 2 : ℝ) := by
  cases b
  · exact norm_ax_le
  · exact norm_ay_le

/-- Continuous linear map `x ↦ linkGen x e`. -/
def linkGenCLM (e : Edge L) : Src (Label L) →L[ℝ] M₂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => linkGen x e
      map_add' := fun ⟨x1, x2⟩ ⟨y1, y2⟩ => by
        simp only [linkGen, Prod.mk_add_mk, Pi.add_apply, add_smul]; abel
      map_smul' := fun r ⟨x1, x2⟩ => by
        simp only [linkGen, Prod.smul_mk, Pi.smul_apply, smul_eq_mul, smul_smul, smul_add,
          RingHom.id_apply] }

/-- Continuous linear map `x ↦ 2 • siteGen γ x z`. -/
def twoSiteGenCLM (γ : ℝ) (z : Cell L) : Src (Label L) →L[ℝ] M₂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (2 : ℝ) • siteGen γ x z
      map_add' := fun ⟨x1, x2⟩ ⟨y1, y2⟩ => by
        simp only [siteGen, Prod.mk_add_mk, Pi.add_apply, mul_add, add_smul, smul_add]; abel
      map_smul' := fun r ⟨x1, x2⟩ => by
        simp only [siteGen, Prod.smul_mk, Pi.smul_apply, smul_eq_mul,
          smul_add, smul_smul, RingHom.id_apply]
        congr 2 <;> ring }

theorem linkGenCLM_axisBasis (e : Edge L) (b : Bool) (l : Label L) :
    linkGenCLM e (axisBasis b l) =
      if (e.1, some e.2) = l then axisMat b else 0 := by
  change linkGen (axisBasis b l) e = _
  cases b <;> simp only [linkGen, axisBasis, axisMat, eA, eB, Bool.false_eq_true,
    ite_false, ite_true, Pi.zero_apply, zero_smul, add_zero, zero_add, Pi.single_apply] <;>
    split_ifs <;> simp

theorem twoSiteGenCLM_axisBasis (γ : ℝ) (z : Cell L) (b : Bool) (l : Label L) :
    twoSiteGenCLM γ z (axisBasis b l) =
      if (z, none) = l then (2 * γ⁻¹) • axisMat b else 0 := by
  change (2 : ℝ) • siteGen γ (axisBasis b l) z = _
  cases b <;> simp only [siteGen, axisBasis, axisMat, eA, eB, Bool.false_eq_true,
    ite_false, ite_true, Pi.zero_apply, mul_zero, zero_smul, add_zero, zero_add,
    Pi.single_apply, smul_add, smul_smul] <;>
    split_ifs <;> simp

theorem norm_linkGenCLM_axisBasis_le (e : Edge L) (b : Bool) (l : Label L) :
    ‖linkGenCLM e (axisBasis b l)‖ ≤ if l = (e.1, some e.2) then (1 / 2 : ℝ) else 0 := by
  rw [linkGenCLM_axisBasis]
  by_cases h : l = (e.1, some e.2)
  · simp only [h, ite_true, norm_axisMat_le]
  · have h' : (e.1, some e.2) ≠ l := Ne.symm h
    simp only [h, h', ite_false, norm_zero, le_rfl]

theorem norm_twoSiteGenCLM_axisBasis_le {γ : ℝ} (hγ : 0 ≤ γ) (z : Cell L) (b : Bool) (l : Label L) :
    ‖twoSiteGenCLM γ z (axisBasis b l)‖ ≤ if l = (z, none) then γ⁻¹ else 0 := by
  rw [twoSiteGenCLM_axisBasis]
  by_cases h : l = (z, none)
  · simp only [h, ite_true, norm_smul, Real.norm_eq_abs]
    have hinv : 0 ≤ γ⁻¹ := inv_nonneg.mpr hγ
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * γ⁻¹)]
    calc (2 * γ⁻¹) * ‖axisMat b‖ ≤ (2 * γ⁻¹) * (1 / 2) :=
          mul_le_mul_of_nonneg_left (norm_axisMat_le b) (by positivity)
      _ = γ⁻¹ := by ring
  · have h' : (z, none) ≠ l := Ne.symm h
    simp only [h, h', ite_false, norm_zero, le_rfl]

/-- Simplified edge hopping operator `auxHopEdge` as a function of `x : Src (Label L)`. -/
def srcEdgeOp (t t' γ : ℝ) (e : Edge L) (x : Src (Label L)) : Op (FockL L) :=
  auxHopEdge (L := L) t t' (fun e' => exp (linkGen x e')) (siteGen γ x) e

/-- Simplified site chemical-potential operator as a function of `x : Src (Label L)`
(excluding the `x`-independent Hubbard `U_int` term). -/
def srcSiteOp (μ γ : ℝ) (z : Cell L) (x : Src (Label L)) : Op (FockL L) :=
  siteBilin (L := L) z z (exp (-siteGen γ x z) * V0 μ * exp (siteGen γ x z))

theorem srcEdgeOp_nn_eq {t t' γ : ℝ} {e : Edge L} (hd : e.2.1 = false) (x : Src (Label L)) :
    srcEdgeOp t t' γ e x =
      let A := siteBilin (L := L) e.1 (e.1 + disp e.2) ((-t : ℂ) • exp (linkGenCLM e x))
      A + Aᴴ := by
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  unfold srcEdgeOp auxHopEdge L0
  simp only [hd, Bool.false_eq_true, ite_false]
  have hM : exp (-siteGen γ x e.1) * ((-t : ℂ) • (1 : M₂)) * exp (siteGen γ x e.1) *
      exp (linkGen x e) = (-t : ℂ) • exp (linkGenCLM e x) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    have hinv : exp (-siteGen γ x e.1) * exp (siteGen γ x e.1) = 1 := by
      rw [← NormedSpace.exp_add_of_commute ((Commute.refl _).neg_left),
        neg_add_cancel, NormedSpace.exp_zero]
    rw [hinv, Matrix.one_mul]
    rfl
  rw [hM]

theorem srcEdgeOp_diag_eq {t t' γ : ℝ} {e : Edge L} (hd : e.2.1 = true) (x : Src (Label L)) :
    srcEdgeOp t t' γ e x =
      let A := siteBilin (L := L) e.1 (e.1 + disp e.2)
        ((-t' : ℂ) • (σz * (exp (twoSiteGenCLM γ e.1 x) * exp (linkGenCLM e x))))
      A + Aᴴ := by
  unfold srcEdgeOp auxHopEdge L0
  simp only [hd, ite_true]
  have hM : exp (-siteGen γ x e.1) * ((-t' : ℂ) • σz) * exp (siteGen γ x e.1) *
      exp (linkGen x e) =
      (-t' : ℂ) • (σz * (exp (twoSiteGenCLM γ e.1 x) * exp (linkGenCLM e x))) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [exp_conj_σz (σz_conj_siteGen γ x e.1), Matrix.mul_assoc]
    rfl
  rw [hM]

theorem srcSiteOp_eq (μ γ : ℝ) (z : Cell L) (x : Src (Label L)) :
    srcSiteOp μ γ z x =
      siteBilin (L := L) z z ((-μ : ℂ) • (σz * exp (twoSiteGenCLM γ z x))) := by
  unfold srcSiteOp V0
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [exp_conj_σz (σz_conj_siteGen γ x z)]
  rfl

/-- Continuous linear map `M ↦ siteBilin x y (c • M) + (siteBilin x y (c • M))ᴴ`. -/
def edgeLiftCLM (x y : Cell L) (c : ℂ) (P : M₂) : M₂ →L[ℝ] Op (FockL L) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M =>
        siteBilin (L := L) x y (c • (P * M)) + (siteBilin (L := L) x y (c • (P * M)))ᴴ
      map_add' := fun M N => by
        simp only [Matrix.mul_add, smul_add, siteBilin_add, Matrix.conjTranspose_add]; abel
      map_smul' := fun r M => by
        have h1 : siteBilin (L := L) x y (c • (P * (r • M))) =
            r • siteBilin (L := L) x y (c • (P * M)) := by
          rw [Matrix.mul_smul, smul_comm c, siteBilin_rsmul]
        rw [h1, RingHom.id_apply, smul_add]
        congr 1
        ext i j
        simp [Matrix.conjTranspose_apply, Complex.real_smul] }

/-- Continuous linear map `M ↦ siteBilin z z (c • (P * M))`. -/
def siteLiftCLM (z : Cell L) (c : ℂ) (P : M₂) : M₂ →L[ℝ] Op (FockL L) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => siteBilin (L := L) z z (c • (P * M))
      map_add' := fun M N => by simp only [Matrix.mul_add, smul_add, siteBilin_add]
      map_smul' := fun r M => by
        simp only [RingHom.id_apply, Matrix.mul_smul, smul_comm c, siteBilin_rsmul] }

theorem norm_edgeLiftCLM_le (x y : Cell L) (c : ℂ) {P : M₂} (hP : ‖P‖ ≤ 1) (M : M₂) :
    ‖edgeLiftCLM (L := L) x y c P M‖ ≤ 8 * ‖c‖ * ‖M‖ := by
  change ‖siteBilin (L := L) x y (c • (P * M)) + (siteBilin (L := L) x y (c • (P * M)))ᴴ‖ ≤ _
  apply (norm_add_le _ _).trans
  rw [← Matrix.star_eq_conjTranspose, norm_star]
  have h1 := norm_siteBilin_le (L := L) x y (c • (P * M))
  rw [norm_smul] at h1
  have hPM : ‖P * M‖ ≤ ‖M‖ := by
    calc ‖P * M‖ ≤ ‖P‖ * ‖M‖ := norm_mul_le P M
      _ ≤ 1 * ‖M‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg M)
      _ = ‖M‖ := one_mul _
  have h2 : 4 * (‖c‖ * ‖P * M‖) ≤ 4 * (‖c‖ * ‖M‖) := by
    have := mul_le_mul_of_nonneg_left hPM (norm_nonneg c)
    linarith
  linarith

theorem norm_siteLiftCLM_le (z : Cell L) (c : ℂ) {P : M₂} (hP : ‖P‖ ≤ 1) (M : M₂) :
    ‖siteLiftCLM (L := L) z c P M‖ ≤ 4 * ‖c‖ * ‖M‖ := by
  change ‖siteBilin (L := L) z z (c • (P * M))‖ ≤ _
  have h1 := norm_siteBilin_le (L := L) z z (c • (P * M))
  rw [norm_smul] at h1
  have hPM : ‖P * M‖ ≤ ‖M‖ := by
    calc ‖P * M‖ ≤ ‖P‖ * ‖M‖ := norm_mul_le P M
      _ ≤ 1 * ‖M‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg M)
      _ = ‖M‖ := one_mul _
  have h2 : 4 * (‖c‖ * ‖P * M‖) ≤ 4 * (‖c‖ * ‖M‖) := by
    have := mul_le_mul_of_nonneg_left hPM (norm_nonneg c)
    linarith
  linarith

theorem norm_one_M2_le : ‖(1 : M₂)‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := (1 : M₂))
  rw [star_one, one_mul] at h
  nlinarith [norm_nonneg (1 : M₂)]

theorem srcEdgeOp_smooth (t t' γ : ℝ) (e : Edge L) :
    ContDiff ℝ ∞ (srcEdgeOp (L := L) t t' γ e) := by
  have hexpSmooth : ContDiff ℝ ∞ (NormedSpace.exp (𝔸 := M₂)) := by
    rw [contDiff_iff_contDiffAt]
    intro M
    exact (exp_analytic M).contDiffAt
  cases hd : e.2.1
  · have heq : srcEdgeOp (L := L) t t' γ e =
        fun x => edgeLiftCLM e.1 (e.1 + disp e.2) (-t : ℂ) 1 (exp (linkGenCLM e x)) := by
      funext x
      rw [srcEdgeOp_nn_eq hd x]
      simp [edgeLiftCLM]
    rw [heq]
    exact (edgeLiftCLM e.1 (e.1 + disp e.2) (-t : ℂ) 1).contDiff.comp
      (hexpSmooth.comp (linkGenCLM e).contDiff)
  · have heq : srcEdgeOp (L := L) t t' γ e =
        fun x => edgeLiftCLM e.1 (e.1 + disp e.2) (-t' : ℂ) σz
          (exp (twoSiteGenCLM γ e.1 x) * exp (linkGenCLM e x)) := by
      funext x
      rw [srcEdgeOp_diag_eq hd x]
      rfl
    rw [heq]
    exact (edgeLiftCLM e.1 (e.1 + disp e.2) (-t' : ℂ) σz).contDiff.comp
      ((hexpSmooth.comp (twoSiteGenCLM γ e.1).contDiff).mul
        (hexpSmooth.comp (linkGenCLM e).contDiff))

theorem srcSiteOp_smooth (μ γ : ℝ) (z : Cell L) :
    ContDiff ℝ ∞ (srcSiteOp (L := L) μ γ z) := by
  have hexpSmooth : ContDiff ℝ ∞ (NormedSpace.exp (𝔸 := M₂)) := by
    rw [contDiff_iff_contDiffAt]
    intro M
    exact (exp_analytic M).contDiffAt
  have heq : srcSiteOp (L := L) μ γ z =
      fun x => siteLiftCLM z (-μ : ℂ) σz (exp (twoSiteGenCLM γ z x)) := by
    funext x; exact srcSiteOp_eq μ γ z x
  rw [heq]
  exact (siteLiftCLM z (-μ : ℂ) σz).contDiff.comp
    (hexpSmooth.comp (twoSiteGenCLM γ z).contDiff)

/-- Exact decomposition of `derivsList vs (K_src ...) 0` into edge and site derivatives
(killing the `x`-independent Hubbard `U_int` term whenever `vs ≠ []`). -/
theorem derivsList_K_src_eq (β t t' U_int μ γ : ℝ)
    {vs : List (Src (Label L))} (hne : vs ≠ []) :
    derivsList vs (K_src (L := L) β t t' U_int μ γ) 0 =
      (-β) • ((∑ e : Edge L, derivsList vs (srcEdgeOp t t' γ e) 0) +
        (∑ z : Cell L, derivsList vs (srcSiteOp μ γ z) 0)) := by
  let scaleCLM : Op (FockL L) →L[ℝ] Op (FockL L) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A => (-β) • A
        map_add' := fun A B => smul_add (-β) A B
        map_smul' := fun r A => smul_comm (-β) r A }
  have hH_eq : (fun x => H_aux (L := L) t t' U_int μ (fun e => exp (linkGen x e)) (siteGen γ x)) =
      fun x => (∑ e : Edge L, srcEdgeOp t t' γ e x) +
        ((∑ z : Cell L, ((U_int / 2 : ℝ) : ℂ) • (physCharge (L := L) z * physCharge (L := L) z)) +
          ∑ z : Cell L, srcSiteOp μ γ z x) := by
    funext x
    simp only [H_aux, auxSite, srcEdgeOp, srcSiteOp, sum_add_distrib] <;> abel
  have hE_sm : ContDiff ℝ ∞ (fun x => ∑ e : Edge L, srcEdgeOp (L := L) t t' γ e x) :=
    ContDiff.sum fun e _ => srcEdgeOp_smooth t t' γ e
  have hS_sm : ContDiff ℝ ∞ (fun x => ∑ z : Cell L, srcSiteOp (L := L) μ γ z x) :=
    ContDiff.sum fun z _ => srcSiteOp_smooth μ γ z
  have hH_sm : ContDiff ℝ ∞ (fun x =>
      H_aux (L := L) t t' U_int μ (fun e => exp (linkGen x e)) (siteGen γ x)) := by
    rw [hH_eq]
    exact hE_sm.add (contDiff_const.add hS_sm)
  change derivsList vs (fun x => scaleCLM (H_aux (L := L) t t' U_int μ
    (fun e => exp (linkGen x e)) (siteGen γ x))) 0 = _
  rw [derivsList_clm_comp scaleCLM hH_sm vs 0, hH_eq,
    derivsList_add hE_sm (contDiff_const.add hS_sm) vs 0,
    derivsList_add contDiff_const hS_sm vs 0,
    derivsList_const_eq_zero _ hne 0, zero_add,
    derivsList_sum univ (fun e _ => srcEdgeOp_smooth t t' γ e) vs 0,
    derivsList_sum univ (fun z _ => srcSiteOp_smooth μ γ z) vs 0]
  rfl

/-- Coordinate basis list associated to `ls : List (Bool × Label L)`. -/
def basisList (ls : List (Bool × Label L)) : List (Src (Label L)) :=
  ls.map fun p => axisBasis p.1 p.2

theorem norm_derivsList_srcEdgeOp_nn_le {t t' γ : ℝ} {e : Edge L} (hd : e.2.1 = false)
    (ls : List (Bool × Label L)) :
    ‖derivsList (basisList ls) (srcEdgeOp (L := L) t t' γ e) 0‖ ≤
      8 * |t| * (ls.map fun p => if p.2 = (e.1, some e.2) then (1 / 2 : ℝ) else 0).prod := by
  have hexpSmooth : ContDiff ℝ ∞ (NormedSpace.exp (𝔸 := M₂)) := by
    rw [contDiff_iff_contDiffAt]; intro M; exact (exp_analytic M).contDiffAt
  have hf : ContDiff ℝ ∞ (fun x => exp (linkGenCLM e x)) :=
    hexpSmooth.comp (linkGenCLM e).contDiff
  have heq : srcEdgeOp (L := L) t t' γ e =
      fun x => edgeLiftCLM e.1 (e.1 + disp e.2) (-t : ℂ) 1 (exp (linkGenCLM e x)) := by
    funext x; rw [srcEdgeOp_nn_eq hd x]; simp [edgeLiftCLM]
  rw [heq, derivsList_clm_comp _ hf]
  apply (norm_edgeLiftCLM_le e.1 (e.1 + disp e.2) (-t : ℂ) norm_one_M2_le _).trans
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_derivsList_exp_clm_le (linkGenCLM e) (basisList ls)).trans ?_
  rw [basisList, List.map_map]
  have hprod : ∀ (l : List (Bool × Label L)),
      (l.map fun p => ‖linkGenCLM e (axisBasis p.1 p.2)‖).prod ≤
      (l.map fun p => if p.2 = (e.1, some e.2) then (1 / 2 : ℝ) else 0).prod := by
    intro l
    induction l with
    | nil => simp
    | cons p l ihl =>
      simp only [List.map_cons, List.prod_cons]
      exact mul_le_mul (norm_linkGenCLM_axisBasis_le e p.1 p.2) ihl
        (List.prod_nonneg fun x hx => by
          rcases List.mem_map.mp hx with ⟨q, _, rfl⟩; exact norm_nonneg _)
        (by split_ifs <;> norm_num)
  exact hprod ls

theorem norm_derivsList_srcEdgeOp_diag_le {t t' γ : ℝ} (hγ : 0 ≤ γ)
    {e : Edge L} (hd : e.2.1 = true) (ls : List (Bool × Label L)) :
    ‖derivsList (basisList ls) (srcEdgeOp (L := L) t t' γ e) 0‖ ≤
      8 * |t'| * (ls.map fun p =>
        (if p.2 = (e.1, none) then γ⁻¹ else 0) +
        (if p.2 = (e.1, some e.2) then (1 / 2 : ℝ) else 0)).prod := by
  have hexpSmooth : ContDiff ℝ ∞ (NormedSpace.exp (𝔸 := M₂)) := by
    rw [contDiff_iff_contDiffAt]; intro M; exact (exp_analytic M).contDiffAt
  have hf : ContDiff ℝ ∞ (fun x => exp (twoSiteGenCLM γ e.1 x) * exp (linkGenCLM e x)) :=
    (hexpSmooth.comp (twoSiteGenCLM γ e.1).contDiff).mul (hexpSmooth.comp (linkGenCLM e).contDiff)
  have heq : srcEdgeOp (L := L) t t' γ e =
      fun x => edgeLiftCLM e.1 (e.1 + disp e.2) (-t' : ℂ) σz
        (exp (twoSiteGenCLM γ e.1 x) * exp (linkGenCLM e x)) := by
    funext x; rw [srcEdgeOp_diag_eq hd x]; rfl
  rw [heq, derivsList_clm_comp _ hf]
  apply (norm_edgeLiftCLM_le e.1 (e.1 + disp e.2) (-t' : ℂ) norm_σz_le_one _).trans
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_derivsList_exp_mul_exp_le (twoSiteGenCLM γ e.1) (linkGenCLM e) (basisList ls)).trans ?_
  rw [basisList, List.map_map]
  have hprod : ∀ (l : List (Bool × Label L)),
      (l.map fun p => ‖twoSiteGenCLM γ e.1 (axisBasis p.1 p.2)‖ +
        ‖linkGenCLM e (axisBasis p.1 p.2)‖).prod ≤
      (l.map fun p =>
        (if p.2 = (e.1, none) then γ⁻¹ else 0) +
        (if p.2 = (e.1, some e.2) then (1 / 2 : ℝ) else 0)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons p l ihl =>
      simp only [List.map_cons, List.prod_cons]
      have hp : ‖twoSiteGenCLM γ e.1 (axisBasis p.1 p.2)‖ + ‖linkGenCLM e (axisBasis p.1 p.2)‖ ≤
          (if p.2 = (e.1, none) then γ⁻¹ else 0) +
          (if p.2 = (e.1, some e.2) then (1 / 2 : ℝ) else 0) :=
        add_le_add (norm_twoSiteGenCLM_axisBasis_le hγ e.1 p.1 p.2)
          (norm_linkGenCLM_axisBasis_le e p.1 p.2)
      have hnn_rhs : 0 ≤ (if p.2 = (e.1, none) then γ⁻¹ else 0) +
          (if p.2 = (e.1, some e.2) then (1 / 2 : ℝ) else 0) := by
        have : 0 ≤ γ⁻¹ := inv_nonneg.mpr hγ
        split_ifs <;> linarith
      exact mul_le_mul hp ihl
        (List.prod_nonneg fun x hx => by
          rcases List.mem_map.mp hx with ⟨q, _, rfl⟩
          exact add_nonneg (norm_nonneg _) (norm_nonneg _))
        hnn_rhs
  exact hprod ls

theorem norm_derivsList_srcSiteOp_le {μ γ : ℝ} (hγ : 0 ≤ γ) (z : Cell L)
    (ls : List (Bool × Label L)) :
    ‖derivsList (basisList ls) (srcSiteOp (L := L) μ γ z) 0‖ ≤
      4 * |μ| * (ls.map fun p => if p.2 = (z, none) then γ⁻¹ else 0).prod := by
  have hexpSmooth : ContDiff ℝ ∞ (NormedSpace.exp (𝔸 := M₂)) := by
    rw [contDiff_iff_contDiffAt]; intro M; exact (exp_analytic M).contDiffAt
  have hf : ContDiff ℝ ∞ (fun x => exp (twoSiteGenCLM γ z x)) :=
    hexpSmooth.comp (twoSiteGenCLM γ z).contDiff
  have heq : srcSiteOp (L := L) μ γ z =
      fun x => siteLiftCLM z (-μ : ℂ) σz (exp (twoSiteGenCLM γ z x)) := by
    funext x; exact srcSiteOp_eq μ γ z x
  rw [heq, derivsList_clm_comp _ hf]
  apply (norm_siteLiftCLM_le z (-μ : ℂ) norm_σz_le_one _).trans
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_derivsList_exp_clm_le (twoSiteGenCLM γ z) (basisList ls)).trans ?_
  rw [basisList, List.map_map]
  have hprod : ∀ (l : List (Bool × Label L)),
      (l.map fun p => ‖twoSiteGenCLM γ z (axisBasis p.1 p.2)‖).prod ≤
      (l.map fun p => if p.2 = (z, none) then γ⁻¹ else 0).prod := by
    intro l
    induction l with
    | nil => simp
    | cons p l ihl =>
      simp only [List.map_cons, List.prod_cons]
      have hnn : 0 ≤ if p.2 = (z, none) then γ⁻¹ else 0 := by
        have := inv_nonneg.mpr hγ; split_ifs <;> linarith
      exact mul_le_mul (norm_twoSiteGenCLM_axisBasis_le hγ z p.1 p.2) ihl
        (List.prod_nonneg fun x hx => by
          rcases List.mem_map.mp hx with ⟨q, _, rfl⟩; exact norm_nonneg _)
        hnn
  exact hprod ls

private theorem list_prod_eq_zero_of_mem {α : Type*} {l : List α} {f : α → ℝ}
    {a : α} (ha : a ∈ l) (h0 : f a = 0) : (l.map f).prod = 0 :=
  List.prod_eq_zero (List.mem_map.mpr ⟨a, ha, h0⟩)

theorem derivsList_srcEdgeOp_nn_eq_zero {t t' γ : ℝ} {e : Edge L} (hd : e.2.1 = false)
    {ls : List (Bool × Label L)} {p : Bool × Label L} (hp : p ∈ ls) (hne : p.2 ≠ (e.1, some e.2)) :
    derivsList (basisList ls) (srcEdgeOp (L := L) t t' γ e) 0 = 0 := by
  have hb := norm_derivsList_srcEdgeOp_nn_le (L := L) (t := t) (t' := t') (γ := γ) hd ls
  rw [list_prod_eq_zero_of_mem hp (by simp [hne]), mul_zero] at hb
  exact norm_le_zero_iff.mp hb

theorem derivsList_srcEdgeOp_diag_eq_zero {t t' γ : ℝ} (hγ : 0 ≤ γ) {e : Edge L} (hd : e.2.1 = true)
    {ls : List (Bool × Label L)} {p : Bool × Label L} (hp : p ∈ ls)
    (hne1 : p.2 ≠ (e.1, none)) (hne2 : p.2 ≠ (e.1, some e.2)) :
    derivsList (basisList ls) (srcEdgeOp (L := L) t t' γ e) 0 = 0 := by
  have hb := norm_derivsList_srcEdgeOp_diag_le (L := L) (t := t) (t' := t') hγ hd ls
  rw [list_prod_eq_zero_of_mem hp (by simp [hne1, hne2]), mul_zero] at hb
  exact norm_le_zero_iff.mp hb

theorem derivsList_srcSiteOp_eq_zero {μ γ : ℝ} (hγ : 0 ≤ γ) {z : Cell L}
    {ls : List (Bool × Label L)} {p : Bool × Label L} (hp : p ∈ ls) (hne : p.2 ≠ (z, none)) :
    derivsList (basisList ls) (srcSiteOp (L := L) μ γ z) 0 = 0 := by
  have hb := norm_derivsList_srcSiteOp_le (L := L) (μ := μ) hγ z ls
  rw [list_prod_eq_zero_of_mem hp (by simp [hne]), mul_zero] at hb
  exact norm_le_zero_iff.mp hb

/-- Exact single-anchor expansion of `derivsList (basisList ls) K_src 0` when the head
label is an edge label `(z₀, some d₀)`: only edge `(z₀, d₀)` can contribute. -/
theorem derivsList_K_src_of_edge_head (β t t' U_int μ : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {ls : List (Bool × Label L)} {b₀ : Bool} {z₀ : Cell L} {d₀ : Dir}
    (hmem : (b₀, (z₀, some d₀)) ∈ ls) :
    derivsList (basisList ls) (K_src (L := L) β t t' U_int μ γ) 0 =
      (-β) • derivsList (basisList ls) (srcEdgeOp (L := L) t t' γ (z₀, d₀)) 0 := by
  have hne : basisList ls ≠ [] := by
    intro h
    have hls : ls = [] := by simpa [basisList] using h
    subst hls; simp at hmem
  rw [derivsList_K_src_eq β t t' U_int μ γ hne]
  have hsite0 : ∑ z : Cell L, derivsList (basisList ls) (srcSiteOp (L := L) μ γ z) 0 = 0 :=
    sum_eq_zero fun z _ => derivsList_srcSiteOp_eq_zero hγ hmem (by simp)
  have hedge : ∑ e : Edge L, derivsList (basisList ls) (srcEdgeOp (L := L) t t' γ e) 0 =
      derivsList (basisList ls) (srcEdgeOp (L := L) t t' γ (z₀, d₀)) 0 := by
    rw [Finset.sum_eq_single (z₀, d₀)]
    · intro e _ hne_e
      cases hd : e.2.1
      · exact derivsList_srcEdgeOp_nn_eq_zero hd hmem fun h =>
          hne_e (Prod.ext (congrArg Prod.fst h).symm (Option.some.inj (congrArg Prod.snd h)).symm)
      · exact derivsList_srcEdgeOp_diag_eq_zero hγ hd hmem (by simp) fun h =>
          hne_e (Prod.ext (congrArg Prod.fst h).symm (Option.some.inj (congrArg Prod.snd h)).symm)
    · intro h; exact absurd (mem_univ _) h
  rw [hsite0, add_zero, hedge]

/-- Exact single-star expansion of `derivsList (basisList ls) K_src 0` when the head
label is a site label `(z₀, none)`: only site `z₀` and the two diagonal edges at `z₀`
can contribute. -/
theorem derivsList_K_src_of_site_head (β t t' U_int μ : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {ls : List (Bool × Label L)} {b₀ : Bool} {z₀ : Cell L}
    (hmem : (b₀, (z₀, none)) ∈ ls) :
    derivsList (basisList ls) (K_src (L := L) β t t' U_int μ γ) 0 =
      (-β) • (derivsList (basisList ls) (srcEdgeOp (L := L) t t' γ (z₀, (true, false))) 0 +
        derivsList (basisList ls) (srcEdgeOp (L := L) t t' γ (z₀, (true, true))) 0 +
        derivsList (basisList ls) (srcSiteOp (L := L) μ γ z₀) 0) := by
  have hne : basisList ls ≠ [] := by
    intro h
    have hls : ls = [] := by simpa [basisList] using h
    subst hls; simp at hmem
  rw [derivsList_K_src_eq β t t' U_int μ γ hne]
  have hsite : ∑ z : Cell L, derivsList (basisList ls) (srcSiteOp (L := L) μ γ z) 0 =
      derivsList (basisList ls) (srcSiteOp (L := L) μ γ z₀) 0 := by
    rw [Finset.sum_eq_single z₀]
    · intro z _ hnez
      exact derivsList_srcSiteOp_eq_zero hγ hmem fun h => hnez (congrArg Prod.fst h).symm
    · intro h; exact absurd (mem_univ _) h
  have hedge : ∑ e : Edge L, derivsList (basisList ls) (srcEdgeOp (L := L) t t' γ e) 0 =
      derivsList (basisList ls) (srcEdgeOp (L := L) t t' γ (z₀, (true, false))) 0 +
      derivsList (basisList ls) (srcEdgeOp (L := L) t t' γ (z₀, (true, true))) 0 := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single z₀]
    · rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      have h0 : derivsList (basisList ls) (srcEdgeOp (L := L) t t' γ (z₀, (false, true))) 0 = 0 :=
        derivsList_srcEdgeOp_nn_eq_zero rfl hmem (by simp)
      have h1 : derivsList (basisList ls) (srcEdgeOp (L := L) t t' γ (z₀, (false, false))) 0 = 0 :=
        derivsList_srcEdgeOp_nn_eq_zero rfl hmem (by simp)
      rw [h0, h1, add_zero, add_zero, add_comm]
    · intro z _ hnez
      refine sum_eq_zero fun d _ => ?_
      cases hd : d.1
      · exact derivsList_srcEdgeOp_nn_eq_zero hd hmem (by simp)
      · exact derivsList_srcEdgeOp_diag_eq_zero hγ hd hmem
          (fun h => hnez (congrArg Prod.fst h).symm) (by simp)
    · intro h; exact absurd (mem_univ _) h
  rw [hsite, hedge, add_assoc]

/-- Exact anchor locality (1): any derivative of `K_src` with two labels on different
base cells vanishes identically. -/
theorem derivsList_K_src_eq_zero_of_ne_site (β t t' U_int μ : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {ls : List (Bool × Label L)} {p q : Bool × Label L}
    (hp : p ∈ ls) (hq : q ∈ ls) (hne : p.2.1 ≠ q.2.1) :
    derivsList (basisList ls) (K_src (L := L) β t t' U_int μ γ) 0 = 0 := by
  rcases p with ⟨bp, zp, _ | dp⟩
  · rw [derivsList_K_src_of_site_head β t t' U_int μ hγ hp]
    have h1 : derivsList (basisList ls) (srcEdgeOp (L := L) t t' γ (zp, (true, false))) 0 = 0 :=
      derivsList_srcEdgeOp_diag_eq_zero hγ rfl hq
        (fun h => hne (congrArg Prod.fst h).symm) (fun h => hne (congrArg Prod.fst h).symm)
    have h2 : derivsList (basisList ls) (srcEdgeOp (L := L) t t' γ (zp, (true, true))) 0 = 0 :=
      derivsList_srcEdgeOp_diag_eq_zero hγ rfl hq
        (fun h => hne (congrArg Prod.fst h).symm) (fun h => hne (congrArg Prod.fst h).symm)
    have h3 : derivsList (basisList ls) (srcSiteOp (L := L) μ γ zp) 0 = 0 :=
      derivsList_srcSiteOp_eq_zero hγ hq (fun h => hne (congrArg Prod.fst h).symm)
    rw [h1, h2, h3, add_zero, add_zero, smul_zero]
  · rw [derivsList_K_src_of_edge_head β t t' U_int μ hγ hp]
    cases hd : dp.1
    · rw [derivsList_srcEdgeOp_nn_eq_zero hd hq (fun h => hne (congrArg Prod.fst h).symm),
        smul_zero]
    · rw [derivsList_srcEdgeOp_diag_eq_zero hγ hd hq
        (fun h => hne (congrArg Prod.fst h).symm) (fun h => hne (congrArg Prod.fst h).symm),
        smul_zero]

/-- Exact anchor locality (2): any derivative of `K_src` with two distinct edge directions
vanishes identically. -/
theorem derivsList_K_src_eq_zero_of_ne_dir (β t t' U_int μ : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {ls : List (Bool × Label L)} {p q : Bool × Label L} {d₁ d₂ : Dir}
    (hp : p ∈ ls) (hq : q ∈ ls) (hp2 : p.2.2 = some d₁) (hq2 : q.2.2 = some d₂) (hne : d₁ ≠ d₂) :
    derivsList (basisList ls) (K_src (L := L) β t t' U_int μ γ) 0 = 0 := by
  rcases p with ⟨bp, zp, op⟩
  dsimp only at hp2
  subst hp2
  rw [derivsList_K_src_of_edge_head β t t' U_int μ hγ hp]
  cases hd : d₁.1
  · rw [derivsList_srcEdgeOp_nn_eq_zero hd hq (fun h => by
      have := congrArg Prod.snd h; rw [hq2] at this; exact hne (Option.some.inj this).symm),
      smul_zero]
  · rw [derivsList_srcEdgeOp_diag_eq_zero hγ hd hq
      (fun h => by have := congrArg Prod.snd h; rw [hq2] at this; simp at this)
      (fun h => by
        have := congrArg Prod.snd h; rw [hq2] at this; exact hne (Option.some.inj this).symm),
      smul_zero]

/-- Exact anchor locality (3): any derivative of `K_src` mixing a site label with a
nearest-neighbor edge label vanishes identically. -/
theorem derivsList_K_src_eq_zero_of_site_nn (β t t' U_int μ : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {ls : List (Bool × Label L)} {p q : Bool × Label L} {d : Dir}
    (hp : p ∈ ls) (hq : q ∈ ls) (hp2 : p.2.2 = none) (hq2 : q.2.2 = some d) (hd : d.1 = false) :
    derivsList (basisList ls) (K_src (L := L) β t t' U_int μ γ) 0 = 0 := by
  rcases q with ⟨bq, zq, oq⟩
  dsimp only at hq2
  subst hq2
  rw [derivsList_K_src_of_edge_head β t t' U_int μ hγ hq]
  rw [derivsList_srcEdgeOp_nn_eq_zero hd hp (fun h => by
    have := congrArg Prod.snd h; rw [hp2] at this; simp at this), smul_zero]

private theorem pow_inv_mul_pow_four_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {k : ℕ} (hk : k ≤ 4) : (γ⁻¹) ^ k * γ ^ 4 ≤ 1 := by
  have h1 : (γ⁻¹) ^ k * γ ^ 4 = γ ^ (4 - k) := by
    have h4 : (4 : ℕ) = k + (4 - k) := by omega
    conv_lhs => rw [h4, pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hγ0.ne', one_pow, one_mul]
  rw [h1]
  exact pow_le_one₀ hγ0.le hγ1

private theorem list_prod_le_pow {α : Type*} {l : List α} {f : α → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf0 : ∀ a ∈ l, 0 ≤ f a) (hf : ∀ a ∈ l, f a ≤ C) :
    (l.map f).prod ≤ C ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    refine mul_le_mul (hf a (List.mem_cons_self ..))
      (ih (fun b hb => hf0 b (List.mem_cons_of_mem _ hb))
        (fun b hb => hf b (List.mem_cons_of_mem _ hb)))
      (List.prod_nonneg fun x hx => by
        rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
        exact hf0 b (List.mem_cons_of_mem _ hb))
      hC

theorem norm_derivsList_srcEdgeOp_uniform {t t' γ J : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (ht : |t| ≤ J) (ht' : |t'| ≤ J * γ ^ 4)
    (e : Edge L) {ls : List (Bool × Label L)} (hlen : ls.length ≤ 4) :
    ‖derivsList (basisList ls) (srcEdgeOp (L := L) t t' γ e) 0‖ ≤ 8 * J := by
  have hJ : 0 ≤ J := (abs_nonneg t).trans ht
  cases hd : e.2.1
  · apply (norm_derivsList_srcEdgeOp_nn_le (L := L) (t := t) (t' := t') (γ := γ) hd ls).trans
    have hp : (ls.map fun p => if p.2 = (e.1, some e.2) then (1 / 2 : ℝ) else 0).prod ≤ 1 := by
      have h1 := list_prod_le_pow (C := 1) (f := fun p : Bool × Label L => if p.2 = (e.1, some e.2) then (1 / 2 : ℝ) else 0) (by norm_num)
        (fun p _ => by split_ifs <;> norm_num)
        (fun p _ => by split_ifs <;> norm_num) (l := ls)
      simpa using h1
    calc
      8 * |t| * (ls.map fun p => if p.2 = (e.1, some e.2) then (1 / 2 : ℝ) else 0).prod
          ≤ 8 * J * 1 := mul_le_mul (by linarith) hp
            (List.prod_nonneg fun x hx => by
              rcases List.mem_map.mp hx with ⟨q, _, rfl⟩; split_ifs <;> norm_num)
            (by positivity)
      _ = 8 * J := mul_one _
  · by_cases hγz : γ = 0
    · subst hγz
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at ht'
      have ht'0 : |t'| = 0 := le_antisymm ht' (abs_nonneg _)
      have hb := norm_derivsList_srcEdgeOp_diag_le (L := L) (t := t) (t' := t') le_rfl hd ls
      rw [ht'0, mul_zero, zero_mul] at hb
      linarith
    · have hγpos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hγz)
      have hhalf_le : (1 / 2 : ℝ) ≤ γ⁻¹ := by
        have h1 : (1 : ℝ) ≤ γ⁻¹ := one_le_inv₀ hγpos |>.mpr hγ1
        linarith
      apply (norm_derivsList_srcEdgeOp_diag_le (L := L) (t := t) (t' := t') hγ0 hd ls).trans
      have hp : (ls.map fun p =>
          (if p.2 = (e.1, none) then γ⁻¹ else 0) +
          (if p.2 = (e.1, some e.2) then (1 / 2 : ℝ) else 0)).prod ≤ (γ⁻¹) ^ ls.length := by
        refine list_prod_le_pow (inv_nonneg.mpr hγ0)
          (fun p _ => by have := inv_nonneg.mpr hγ0; split_ifs <;> linarith)
          (fun p _ => ?_)
        by_cases h1 : p.2 = (e.1, none)
        · have h2 : p.2 ≠ (e.1, some e.2) := by rw [h1]; simp
          simp [h1, h2]
        · by_cases h2 : p.2 = (e.1, some e.2)
          · simpa [h1, h2] using hhalf_le
          · simp [h1, h2, inv_nonneg.mpr hγ0]
      have hprod_nn : 0 ≤ (ls.map fun p =>
          (if p.2 = (e.1, none) then γ⁻¹ else 0) +
          (if p.2 = (e.1, some e.2) then (1 / 2 : ℝ) else 0)).prod :=
        List.prod_nonneg fun x hx => by
          rcases List.mem_map.mp hx with ⟨q, _, rfl⟩
          have := inv_nonneg.mpr hγ0; split_ifs <;> linarith
      calc
        8 * |t'| * (ls.map fun p =>
            (if p.2 = (e.1, none) then γ⁻¹ else 0) +
            (if p.2 = (e.1, some e.2) then (1 / 2 : ℝ) else 0)).prod
            ≤ 8 * (J * γ ^ 4) * (γ⁻¹) ^ ls.length :=
            mul_le_mul (by linarith) hp hprod_nn (by positivity)
        _ = 8 * J * ((γ⁻¹) ^ ls.length * γ ^ 4) := by ring
        _ ≤ 8 * J * 1 := mul_le_mul_of_nonneg_left
            (pow_inv_mul_pow_four_le hγpos hγ1 hlen) (by positivity)
        _ = 8 * J := mul_one _

theorem norm_derivsList_srcSiteOp_uniform {μ γ J : ℝ}
    (hJ : 0 ≤ J) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hμ : |μ| ≤ J * γ ^ 4)
    (z : Cell L) {ls : List (Bool × Label L)} (hlen : ls.length ≤ 4) :
    ‖derivsList (basisList ls) (srcSiteOp (L := L) μ γ z) 0‖ ≤ 4 * J := by
  by_cases hγz : γ = 0
  · subst hγz
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hμ
    have hμ0 : |μ| = 0 := le_antisymm hμ (abs_nonneg _)
    have hb := norm_derivsList_srcSiteOp_le (L := L) (μ := μ) le_rfl z ls
    rw [hμ0, mul_zero, zero_mul] at hb
    linarith
  · have hγpos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hγz)
    apply (norm_derivsList_srcSiteOp_le (L := L) (μ := μ) hγ0 z ls).trans
    have hp : (ls.map fun p => if p.2 = (z, none) then γ⁻¹ else 0).prod ≤ (γ⁻¹) ^ ls.length :=
      list_prod_le_pow (inv_nonneg.mpr hγ0)
        (fun p _ => by have := inv_nonneg.mpr hγ0; split_ifs <;> linarith)
        (fun p _ => by have := inv_nonneg.mpr hγ0; split_ifs <;> linarith)
    have hprod_nn : 0 ≤ (ls.map fun p => if p.2 = (z, none) then γ⁻¹ else 0).prod :=
      List.prod_nonneg fun x hx => by
        rcases List.mem_map.mp hx with ⟨q, _, rfl⟩
        have := inv_nonneg.mpr hγ0; split_ifs <;> linarith
    calc
      4 * |μ| * (ls.map fun p => if p.2 = (z, none) then γ⁻¹ else 0).prod
          ≤ 4 * (J * γ ^ 4) * (γ⁻¹) ^ ls.length :=
          mul_le_mul (by linarith) hp hprod_nn (by positivity)
      _ = 4 * J * ((γ⁻¹) ^ ls.length * γ ^ 4) := by ring
      _ ≤ 4 * J * 1 := mul_le_mul_of_nonneg_left
          (pow_inv_mul_pow_four_le hγpos hγ1 hlen) (by positivity)
      _ = 4 * J := mul_one _

/-- **PR #108 §3 Eq. (6)** (physical basis): uniform `ε`- and `L`-independent operator norm
bound on ALL `k`-th mixed-axis coordinate derivatives of `K_src` for `1 ≤ k ≤ 4`. -/
theorem norm_derivsList_K_src_le {β t t' U_int μ γ J : ℝ}
    (hβ : 0 ≤ β) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ht : |t| ≤ J) (ht' : |t'| ≤ J * γ ^ 4) (hμ : |μ| ≤ J * γ ^ 4)
    {ls : List (Bool × Label L)} (hne : ls ≠ []) (hlen : ls.length ≤ 4) :
    ‖derivsList (basisList ls) (K_src (L := L) β t t' U_int μ γ) 0‖ ≤ 20 * β * J := by
  have hJ : 0 ≤ J := (abs_nonneg t).trans ht
  cases ls with
  | nil => exact absurd rfl hne
  | cons p₀ rest =>
    have hmem : p₀ ∈ p₀ :: rest := List.mem_cons_self ..
    rcases p₀ with ⟨b₀, z₀, _ | d₀⟩
    · rw [derivsList_K_src_of_site_head β t t' U_int μ hγ0 hmem,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hβ]
      have h1 := norm_derivsList_srcEdgeOp_uniform hγ0 hγ1 ht ht' (z₀, (true, false)) hlen
      have h2 := norm_derivsList_srcEdgeOp_uniform hγ0 hγ1 ht ht' (z₀, (true, true)) hlen
      have h3 := norm_derivsList_srcSiteOp_uniform hJ hγ0 hγ1 hμ z₀ hlen
      have hsum :
          ‖derivsList (basisList ((b₀, (z₀, none)) :: rest))
              (srcEdgeOp (L := L) t t' γ (z₀, (true, false))) 0 +
            derivsList (basisList ((b₀, (z₀, none)) :: rest))
              (srcEdgeOp (L := L) t t' γ (z₀, (true, true))) 0 +
            derivsList (basisList ((b₀, (z₀, none)) :: rest))
              (srcSiteOp (L := L) μ γ z₀) 0‖ ≤ 20 * J := by
        apply (norm_add_le _ _).trans
        have ha := (norm_add_le _ _).trans (add_le_add h1 h2)
        linarith
      calc β * _ ≤ β * (20 * J) := mul_le_mul_of_nonneg_left hsum hβ
        _ = 20 * β * J := by ring
    · rw [derivsList_K_src_of_edge_head β t t' U_int μ hγ0 hmem,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hβ]
      have h1 := norm_derivsList_srcEdgeOp_uniform hγ0 hγ1 ht ht' (z₀, d₀) hlen
      calc β * _ ≤ β * (8 * J) := mul_le_mul_of_nonneg_left h1 hβ
        _ ≤ 20 * β * J := by nlinarith

theorem derivsList_K_diag_eq_toDiag (β t t' U_int μ γ : ℝ) (vs : List (Src (Label L))) (x : Src (Label L)) :
    derivsList vs (K_diag (L := L) β t t' U_int μ γ) x =
      toDiag (L := L) β t t' U_int μ (derivsList vs (K_src (L := L) β t t' U_int μ γ) x) := by
  let toDiagCLM : Op (FockL L) →L[ℝ] Op (FockL L) :=
    LinearMap.toContinuousLinearMap
      { toFun := toDiag (L := L) β t t' U_int μ
        map_add' := fun X Y => map_add _ X Y
        map_smul' := fun r X => by simp [toDiag_rsmul] }
  have hKsrc_sm : ContDiff ℝ ∞ (K_src (L := L) β t t' U_int μ γ) := by
    let invCLM : Op (FockL L) →L[ℝ] Op (FockL L) :=
      LinearMap.toContinuousLinearMap
        { toFun := (toDiag (L := L) β t t' U_int μ).symm
          map_add' := fun X Y => map_add _ X Y
          map_smul' := fun r X => by
            rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul]
            rfl }
    have hinv : K_src (L := L) β t t' U_int μ γ =
        fun y => invCLM (K_diag (L := L) β t t' U_int μ γ y) := by
      funext y
      change K_src (L := L) β t t' U_int μ γ y =
        (toDiag (L := L) β t t' U_int μ).symm
          (toDiag (L := L) β t t' U_int μ (K_src (L := L) β t t' U_int μ γ y))
      rw [StarAlgEquiv.symm_apply_apply]
    rw [hinv]
    exact invCLM.contDiff.comp (K_diag_smooth β t t' U_int μ γ)
  exact derivsList_clm_comp toDiagCLM hKsrc_sm vs x

/-- **PR #108 §3 Eq. (6)** (eigenbasis `K_diag`): uniform `ε`- and `L`-independent operator
norm bound on ALL `k`-th mixed-axis coordinate derivatives of `K_diag` for `1 ≤ k ≤ 4`. -/
theorem norm_derivsList_K_diag_le {β t t' U_int μ γ J : ℝ}
    (hβ : 0 ≤ β) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ht : |t| ≤ J) (ht' : |t'| ≤ J * γ ^ 4) (hμ : |μ| ≤ J * γ ^ 4)
    {ls : List (Bool × Label L)} (hne : ls ≠ []) (hlen : ls.length ≤ 4) :
    ‖derivsList (basisList ls) (K_diag (L := L) β t t' U_int μ γ) 0‖ ≤ 20 * β * J := by
  rw [derivsList_K_diag_eq_toDiag]
  exact (norm_toDiag_le β t t' U_int μ _).trans
    (norm_derivsList_K_src_le hβ hγ0 hγ1 ht ht' hμ hne hlen)

/-- Explicit order-1 derivative norm bound `‖δ_{b₁, l₁} K_diag(0)‖ ≤ 20 β J`. -/
theorem norm_K_diag_d1_le {β t t' U_int μ γ J : ℝ}
    (hβ : 0 ≤ β) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ht : |t| ≤ J) (ht' : |t'| ≤ J * γ ^ 4) (hμ : |μ| ≤ J * γ ^ 4)
    (b₁ : Bool) (l₁ : Label L) :
    ‖δ (axisBasis b₁ l₁) (K_diag (L := L) β t t' U_int μ γ) 0‖ ≤ 20 * β * J :=
  norm_derivsList_K_diag_le hβ hγ0 hγ1 ht ht' hμ (ls := [(b₁, l₁)]) (by simp) (by simp)

/-- Explicit order-2 derivative norm bound `‖δ_{b₁, l₁} δ_{b₂, l₂} K_diag(0)‖ ≤ 20 β J`. -/
theorem norm_K_diag_d2_le {β t t' U_int μ γ J : ℝ}
    (hβ : 0 ≤ β) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ht : |t| ≤ J) (ht' : |t'| ≤ J * γ ^ 4) (hμ : |μ| ≤ J * γ ^ 4)
    (b₁ b₂ : Bool) (l₁ l₂ : Label L) :
    ‖δ (axisBasis b₁ l₁) (δ (axisBasis b₂ l₂) (K_diag (L := L) β t t' U_int μ γ)) 0‖ ≤ 20 * β * J :=
  norm_derivsList_K_diag_le hβ hγ0 hγ1 ht ht' hμ (ls := [(b₁, l₁), (b₂, l₂)]) (by simp) (by simp)

/-- Explicit order-3 derivative norm bound `‖δ₁ δ₂ δ₃ K_diag(0)‖ ≤ 20 β J`. -/
theorem norm_K_diag_d3_le {β t t' U_int μ γ J : ℝ}
    (hβ : 0 ≤ β) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ht : |t| ≤ J) (ht' : |t'| ≤ J * γ ^ 4) (hμ : |μ| ≤ J * γ ^ 4)
    (b₁ b₂ b₃ : Bool) (l₁ l₂ l₃ : Label L) :
    ‖δ (axisBasis b₁ l₁) (δ (axisBasis b₂ l₂) (δ (axisBasis b₃ l₃)
      (K_diag (L := L) β t t' U_int μ γ))) 0‖ ≤ 20 * β * J :=
  norm_derivsList_K_diag_le hβ hγ0 hγ1 ht ht' hμ
    (ls := [(b₁, l₁), (b₂, l₂), (b₃, l₃)]) (by simp) (by simp)

/-- Explicit order-4 derivative norm bound `‖δ₁ δ₂ δ₃ δ₄ K_diag(0)‖ ≤ 20 β J`. -/
theorem norm_K_diag_d4_le {β t t' U_int μ γ J : ℝ}
    (hβ : 0 ≤ β) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ht : |t| ≤ J) (ht' : |t'| ≤ J * γ ^ 4) (hμ : |μ| ≤ J * γ ^ 4)
    (b₁ b₂ b₃ b₄ : Bool) (l₁ l₂ l₃ l₄ : Label L) :
    ‖δ (axisBasis b₁ l₁) (δ (axisBasis b₂ l₂) (δ (axisBasis b₃ l₃) (δ (axisBasis b₄ l₄)
      (K_diag (L := L) β t t' U_int μ γ)))) 0‖ ≤ 20 * β * J :=
  norm_derivsList_K_diag_le hβ hγ0 hγ1 ht ht' hμ
    (ls := [(b₁, l₁), (b₂, l₂), (b₃, l₃), (b₄, l₄)]) (by simp) (by simp)

end SourceDerivatives

#print axioms norm_derivsList_K_src_le
#print axioms norm_derivsList_K_diag_le
#print axioms derivsList_K_src_eq_zero_of_ne_site
#print axioms derivsList_K_src_eq_zero_of_ne_dir
#print axioms derivsList_K_src_eq_zero_of_site_nn
#print axioms norm_K_diag_d1_le
#print axioms norm_K_diag_d2_le
#print axioms norm_K_diag_d3_le
#print axioms norm_K_diag_d4_le
end Hubbard.Ward.Weak
