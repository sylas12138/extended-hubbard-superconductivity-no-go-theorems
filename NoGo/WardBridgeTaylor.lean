module

public import NoGo.WardBridgeComplex
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-!
# Directional derivative limits for `SecondTaylor` and `MixedTaylor`

Connects the smooth Fréchet directional derivatives `δ` and `fourth`
along rays `t ↦ t • w` to the exact `t⁻²` and `t⁻⁴` Taylor limits
expected by `WeakWard`.
-/

noncomputable section
namespace Hubbard.Ward.TraceJet

open scoped ContDiff
open Filter Topology

section RealLHopital

private theorem contDiff_deriv_complex {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (deriv φ) :=
  smooth hφ 1

private theorem contDiff_deriv_real' {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) :=
  smooth hf 1

theorem lhopital_pow_step {f : ℝ → ℝ} {n : ℕ} {L : ℝ}
    (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    (hL : Tendsto (fun t : ℝ => (t ^ n)⁻¹ * deriv f t) (𝓝[≠] 0) (𝓝 L)) :
    Tendsto (fun t : ℝ => (t ^ (n + 1))⁻¹ * f t) (𝓝[≠] 0) (𝓝 (L / (n + 1 : ℝ))) := by
  have hdg (t : ℝ) : HasDerivAt (fun s : ℝ => s ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * t ^ n) t :=
    hasDerivAt_pow (n + 1) t
  have hdf (t : ℝ) : HasDerivAt f (deriv f t) t :=
    (hf.differentiable (by simp) t).hasDerivAt
  have hf0 : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
    simpa only [h0] using hf.continuous.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hg0 : Tendsto (fun s : ℝ => s ^ (n + 1)) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous (fun s : ℝ => s ^ (n + 1)) := continuous_pow (n + 1)
    simpa [zero_pow (Nat.succ_ne_zero n)] using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hratio : Tendsto (fun t : ℝ => deriv f t / (((n + 1 : ℕ) : ℝ) * t ^ n))
      (𝓝[≠] 0) (𝓝 (L / (n + 1 : ℝ))) := by
    have hdiv := hL.div_const (n + 1 : ℝ)
    refine hdiv.congr' (Eventually.of_forall fun t => ?_)
    push_cast
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_comm (t ^ n)⁻¹ (deriv f t)]
    ring
  have hlh := HasDerivAt.lhopital_zero_nhdsNE
    (Eventually.of_forall hdf) (Eventually.of_forall hdg)
    (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
        (pow_ne_zero n (show t ≠ 0 from ht)))
    hf0 hg0 hratio
  refine hlh.congr' (Eventually.of_forall fun t => ?_)
  rw [div_eq_mul_inv, mul_comm]

theorem tendsto_inv_sq_real {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : f 0 = 0) (h1 : deriv f 0 = 0) :
    Tendsto (fun t : ℝ => (t ^ 2)⁻¹ * f t) (𝓝[≠] 0) (𝓝 (deriv (deriv f) 0 / 2)) := by
  have hf1 := contDiff_deriv_real' hf
  have hf2 := contDiff_deriv_real' hf1
  have hb : Tendsto (fun t : ℝ => (t ^ 0)⁻¹ * deriv (deriv f) t) (𝓝[≠] 0)
      (𝓝 (deriv (deriv f) 0)) := by
    simpa using hf2.continuous.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hs1 := lhopital_pow_step hf1 h1 hb
  have hs2 := lhopital_pow_step hf h0 hs1
  simpa [show (0 : ℝ) + 1 = 1 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] using hs2

theorem tendsto_inv_four_real {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : f 0 = 0) (h1 : deriv f 0 = 0)
    (h2 : deriv^[2] f 0 = 0) (h3 : deriv^[3] f 0 = 0) :
    Tendsto (fun t : ℝ => (t ^ 4)⁻¹ * f t) (𝓝[≠] 0) (𝓝 (deriv^[4] f 0 / 24)) := by
  have hf1 := contDiff_deriv_real' hf
  have hf2 := contDiff_deriv_real' hf1
  have hf3 := contDiff_deriv_real' hf2
  have hf4 := contDiff_deriv_real' hf3
  have hb : Tendsto (fun t : ℝ => (t ^ 0)⁻¹ * deriv^[4] f t) (𝓝[≠] 0) (𝓝 (deriv^[4] f 0)) := by
    simpa using hf4.continuous.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hs1 := lhopital_pow_step (n := 0) hf3 h3 hb
  have hs2 := lhopital_pow_step (n := 1) hf2 h2 hs1
  have hs3 := lhopital_pow_step (n := 2) hf1 h1 hs2
  have hs4 := lhopital_pow_step (n := 3) hf h0 hs3
  refine hs4.congr' (Eventually.of_forall fun _ => rfl) |>.trans ?_
  exact le_of_eq (congrArg 𝓝 (by norm_num; ring))

private theorem deriv_re_eq {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    deriv (fun t => (φ t).re) = fun t => (deriv φ t).re := by
  funext t
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (hφ.differentiable (by simp) t).hasDerivAt).deriv

private theorem deriv_im_eq {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    deriv (fun t => (φ t).im) = fun t => (deriv φ t).im := by
  funext t
  exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
    (hφ.differentiable (by simp) t).hasDerivAt).deriv

private theorem deriv_iter_re {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ∀ k : ℕ, deriv^[k] (fun t => (φ t).re) = fun t => (deriv^[k] φ t).re
  | 0 => rfl
  | k + 1 => by
    have hk : ContDiff ℝ ∞ (deriv^[k] φ) := by
      induction k with
      | zero => exact hφ
      | succ k ih => simpa only [Function.iterate_succ_apply'] using contDiff_deriv_complex ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      deriv_iter_re hφ k, deriv_re_eq hk]

private theorem deriv_iter_im {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ∀ k : ℕ, deriv^[k] (fun t => (φ t).im) = fun t => (deriv^[k] φ t).im
  | 0 => rfl
  | k + 1 => by
    have hk : ContDiff ℝ ∞ (deriv^[k] φ) := by
      induction k with
      | zero => exact hφ
      | succ k ih => simpa only [Function.iterate_succ_apply'] using contDiff_deriv_complex ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      deriv_iter_im hφ k, deriv_im_eq hk]

private theorem tendsto_complex_of_re_im {f : ℝ → ℂ} {L : ℂ}
    (hre : Tendsto (fun t => (f t).re) (𝓝[≠] 0) (𝓝 L.re))
    (him : Tendsto (fun t => (f t).im) (𝓝[≠] 0) (𝓝 L.im)) :
    Tendsto f (𝓝[≠] 0) (𝓝 L) := by
  have h1 := (Complex.continuous_ofReal.tendsto _).comp hre
  have h2 := ((Complex.continuous_ofReal.tendsto _).comp him).mul
    (tendsto_const_nhds (x := Complex.I))
  have h := h1.add h2
  rw [Complex.re_add_im L] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  exact Complex.re_add_im (f t)

private theorem re_real_smul (r : ℝ) (z : ℂ) : (r • z).re = r * z.re := by
  simp [Complex.real_smul]

private theorem im_real_smul (r : ℝ) (z : ℂ) : (r • z).im = r * z.im := by
  simp [Complex.real_smul]

theorem tendsto_inv_sq_complex {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (h0 : φ 0 = 0) (h1 : deriv φ 0 = 0) :
    Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • φ t) (𝓝[≠] 0) (𝓝 (deriv (deriv φ) 0 / 2)) := by
  have hre_cd : ContDiff ℝ ∞ (fun t => (φ t).re) := Complex.reCLM.contDiff.comp hφ
  have him_cd : ContDiff ℝ ∞ (fun t => (φ t).im) := Complex.imCLM.contDiff.comp hφ
  have hre := tendsto_inv_sq_real hre_cd
    (by simp [h0]) (by simp [deriv_re_eq hφ, h1])
  have him := tendsto_inv_sq_real him_cd
    (by simp [h0]) (by simp [deriv_im_eq hφ, h1])
  rw [deriv_re_eq hφ, deriv_re_eq (contDiff_deriv_complex hφ)] at hre
  rw [deriv_im_eq hφ, deriv_im_eq (contDiff_deriv_complex hφ)] at him
  apply tendsto_complex_of_re_im
  · simpa only [re_real_smul,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re] using hre
  · simpa only [im_real_smul,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im] using him

theorem tendsto_inv_four_complex {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (h0 : φ 0 = 0) (h1 : deriv φ 0 = 0)
    (h2 : deriv^[2] φ 0 = 0) (h3 : deriv^[3] φ 0 = 0) :
    Tendsto (fun t : ℝ => (t ^ 4)⁻¹ • φ t) (𝓝[≠] 0) (𝓝 (deriv^[4] φ 0 / 24)) := by
  have hre_cd : ContDiff ℝ ∞ (fun t => (φ t).re) := Complex.reCLM.contDiff.comp hφ
  have him_cd : ContDiff ℝ ∞ (fun t => (φ t).im) := Complex.imCLM.contDiff.comp hφ
  have hre := tendsto_inv_four_real hre_cd
    (by simp [h0])
    (by simp [deriv_re_eq hφ, h1])
    (by simp [deriv_iter_re hφ 2, h2])
    (by simp [deriv_iter_re hφ 3, h3])
  have him := tendsto_inv_four_real him_cd
    (by simp [h0])
    (by simp [deriv_im_eq hφ, h1])
    (by simp [deriv_iter_im hφ 2, h2])
    (by simp [deriv_iter_im hφ 3, h3])
  rw [deriv_iter_re hφ 4] at hre
  rw [deriv_iter_im hφ 4] at him
  apply tendsto_complex_of_re_im
  · simpa only [re_real_smul,
      show (24 : ℂ) = ((24 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re] using hre
  · simpa only [im_real_smul,
      show (24 : ℂ) = ((24 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im] using him

end RealLHopital

section DirectionalTaylor
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem smooth_line {F : X → ℂ} (h : ContDiff ℝ ∞ F) (w : X) :
    ContDiff ℝ ∞ (fun t : ℝ => F (t • w)) :=
  h.comp (contDiff_id.smul contDiff_const)

theorem deriv_line {F : X → ℂ} (h : ContDiff ℝ ∞ F) (w : X) :
    deriv (fun t : ℝ => F (t • w)) = fun t => δ w F (t • w) := by
  funext t
  have hl : HasDerivAt (fun s : ℝ => s • w) w t := by
    simpa using (hasDerivAt_id' t).smul_const w
  exact ((h.differentiable (by simp) (t • w)).hasFDerivAt.comp_hasDerivAt t hl).deriv

theorem deriv2_line {F : X → ℂ} (h : ContDiff ℝ ∞ F) (w : X) :
    deriv^[2] (fun t : ℝ => F (t • w)) = fun t => δ w (δ w F) (t • w) := by
  change deriv (deriv (fun t : ℝ => F (t • w))) = _
  rw [deriv_line h w, deriv_line (smooth h w) w]

theorem deriv3_line {F : X → ℂ} (h : ContDiff ℝ ∞ F) (w : X) :
    deriv^[3] (fun t : ℝ => F (t • w)) = fun t => δ w (δ w (δ w F)) (t • w) := by
  change deriv (deriv^[2] (fun t : ℝ => F (t • w))) = _
  rw [deriv2_line h w, deriv_line (smooth (smooth h w) w) w]

theorem deriv4_line {F : X → ℂ} (h : ContDiff ℝ ∞ F) (w : X) :
    deriv^[4] (fun t : ℝ => F (t • w)) = fun t => fourth F w w w w (t • w) := by
  change deriv (deriv^[3] (fun t : ℝ => F (t • w))) = _
  rw [deriv3_line h w, deriv_line (smooth (smooth (smooth h w) w) w) w]
  rfl

theorem even_deriv_neg {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (he : ∀ t, φ (-t) = φ t) (t : ℝ) :
    deriv φ (-t) = -deriv φ t := by
  have hd : HasDerivAt (fun s => φ (-s)) (-deriv φ (-t)) t := by
    have h1 : HasDerivAt (fun s : ℝ => -s) (-1) t := hasDerivAt_neg t
    have h2 : HasDerivAt φ (deriv φ (-t)) (-t) := (hφ.differentiable (by simp) (-t)).hasDerivAt
    simpa using! h2.scomp t h1
  have heq : (fun s => φ (-s)) = φ := funext he
  rw [heq] at hd
  have huniq := hd.unique (hφ.differentiable (by simp) t).hasDerivAt
  linear_combination -huniq

theorem even_deriv_zero {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (he : ∀ t, φ (-t) = φ t) :
    deriv φ 0 = 0 := by
  have h := even_deriv_neg hφ he 0
  rw [neg_zero] at h
  linear_combination h / 2

theorem even_deriv2_even {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (he : ∀ t, φ (-t) = φ t) (t : ℝ) :
    deriv^[2] φ (-t) = deriv^[2] φ t := by
  change deriv (deriv φ) (-t) = deriv (deriv φ) t
  have h1 := contDiff_deriv_complex hφ
  have hd : HasDerivAt (fun s => deriv φ (-s)) (-deriv (deriv φ) (-t)) t := by
    have hn : HasDerivAt (fun s : ℝ => -s) (-1) t := hasDerivAt_neg t
    have h2 : HasDerivAt (deriv φ) (deriv (deriv φ) (-t)) (-t) :=
      (h1.differentiable (by simp) (-t)).hasDerivAt
    simpa using! h2.scomp t hn
  have heq : (fun s => deriv φ (-s)) = fun s => -deriv φ s := funext (even_deriv_neg hφ he)
  rw [heq] at hd
  have h2 : HasDerivAt (fun s => -deriv φ s) (-deriv (deriv φ) t) t :=
    (h1.differentiable (by simp) t).hasDerivAt.neg
  have huniq := hd.unique h2
  linear_combination -huniq

theorem even_deriv3_zero {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (he : ∀ t, φ (-t) = φ t) :
    deriv^[3] φ 0 = 0 := by
  change deriv (deriv^[2] φ) 0 = 0
  exact even_deriv_zero (contDiff_deriv_complex (contDiff_deriv_complex hφ)) (even_deriv2_even hφ he)

theorem const_line_derivs {F : X → ℂ} (h : ContDiff ℝ ∞ F) {u : X}
    (hc : ∀ t : ℝ, F (t • u) = F 0) :
    δ u F 0 = 0 ∧ δ u (δ u F) 0 = 0 ∧ fourth F u u u u 0 = 0 := by
  have hfun : (fun t : ℝ => F (t • u)) = fun _ => F 0 := funext hc
  have h1 : deriv (fun t : ℝ => F (t • u)) = 0 := by
    rw [hfun]; funext t; exact deriv_const t (F 0)
  have h2 : deriv^[2] (fun t : ℝ => F (t • u)) = 0 := by
    change deriv (deriv (fun t : ℝ => F (t • u))) = 0
    rw [h1]; funext t; exact deriv_const t (0 : ℂ)
  have h3 : deriv^[3] (fun t : ℝ => F (t • u)) = 0 := by
    change deriv (deriv^[2] (fun t : ℝ => F (t • u))) = 0
    rw [h2]; funext t; exact deriv_const t (0 : ℂ)
  have h4 : deriv^[4] (fun t : ℝ => F (t • u)) = 0 := by
    change deriv (deriv^[3] (fun t : ℝ => F (t • u))) = 0
    rw [h3]; funext t; exact deriv_const t (0 : ℂ)
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun (deriv_line h u) 0; rw [h1, zero_smul] at this; exact this.symm
  · have := congrFun (deriv2_line h u) 0; rw [h2, zero_smul] at this; exact this.symm
  · have := congrFun (deriv4_line h u) 0; rw [h4, zero_smul] at this; exact this.symm

theorem second_symm_sum {F : X → ℂ} (h : ContDiff ℝ ∞ F) (u v : X) :
    δ (u + v) (δ (u + v) F) 0 + δ (u - v) (δ (u - v) F) 0 =
      2 * δ u (δ u F) 0 + 2 * δ v (δ v F) 0 := by
  have h1 : δ (u + v) (δ (u + v) F) 0 =
      δ u (δ u F) 0 + δ v (δ u F) 0 + δ u (δ v F) 0 + δ v (δ v F) 0 := by
    simp only [delta_add_dir, delta_add _ (smooth h u) (smooth h v), Pi.add_apply]
    ring
  have h2 : δ (u - v) (δ (u - v) F) 0 =
      δ u (δ u F) 0 - δ v (δ u F) 0 - δ u (δ v F) 0 + δ v (δ v F) 0 := by
    have hsub : u - v = u + (-1 : ℝ) • v := by rw [neg_one_smul, sub_eq_add_neg]
    rw [hsub]
    simp only [delta_add_dir, delta_smul_dir, Pi.add_apply, Pi.smul_apply]
    have hsm : ContDiff ℝ ∞ ((-1 : ℝ) • δ v F) := (smooth h v).const_smul (-1 : ℝ)
    rw [delta_add u (smooth h u) hsm, delta_add v (smooth h u) hsm,
      delta_scale, delta_scale]
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    push_cast
    ring
  rw [h1, h2]
  ring

theorem fourth_symm_sum {F : X → ℂ} (h : ContDiff ℝ ∞ F) (u v : X) :
    fourth F (u + v) (u + v) (u + v) (u + v) 0 +
      fourth F (u - v) (u - v) (u - v) (u - v) 0 =
      2 * fourth F u u u u 0 + 12 * fourth F u v u v 0 + 2 * fourth F v v v v 0 := by
  have s1 : fourth F u u v u 0 = fourth F u u u v 0 := (fourth_swap34 h u u v u 0).symm
  have s2 : fourth F u v u u 0 = fourth F u u u v 0 :=
    (fourth_swap23 h u v u u 0).symm.trans s1
  have s3 : fourth F v u u u 0 = fourth F u u u v 0 :=
    (fourth_swap12 h v u u u 0).symm.trans s2
  have s4 : fourth F u u v v 0 = fourth F u v u v 0 := (fourth_swap23 h u u v v 0).symm
  have s5 : fourth F u v v u 0 = fourth F u v u v 0 := (fourth_swap34 h u v v u 0).symm
  have s6 : fourth F v u u v 0 = fourth F u v u v 0 := (fourth_swap12 h v u u v 0).symm
  have s7 : fourth F v u v u 0 = fourth F u v u v 0 :=
    (fourth_swap12 h v u v u 0).symm.trans s5
  have s8 : fourth F v v u u 0 = fourth F u v u v 0 :=
    (fourth_swap23 h v v u u 0).symm.trans s7
  have s9 : fourth F v u v v 0 = fourth F u v v v 0 := (fourth_swap12 h v u v v 0).symm
  have s10 : fourth F v v u v 0 = fourth F u v v v 0 :=
    (fourth_swap23 h v v u v 0).symm.trans s9
  have s11 : fourth F v v v u 0 = fourth F u v v v 0 :=
    (fourth_swap34 h v v v u 0).symm.trans s10
  have hplus :
      fourth F (u + v) (u + v) (u + v) (u + v) 0 =
        fourth F u u u u 0 + 4 * fourth F u u u v 0 + 6 * fourth F u v u v 0 +
        4 * fourth F u v v v 0 + fourth F v v v v 0 := by
    simp only [fourth_add1 h, fourth_add2 h, fourth_add3 h, fourth_add4,
      s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]
    ring
  have hminus :
      fourth F (u - v) (u - v) (u - v) (u - v) 0 =
        fourth F u u u u 0 - 4 * fourth F u u u v 0 + 6 * fourth F u v u v 0 -
        4 * fourth F u v v v 0 + fourth F v v v v 0 := by
    have hsub : u - v = u + (-1 : ℝ) • v := by rw [neg_one_smul, sub_eq_add_neg]
    rw [hsub]
    simp only [fourth_add1 h, fourth_add2 h, fourth_add3 h, fourth_add4,
      fourth_smul1, fourth_smul2 h, fourth_smul3 h, fourth_smul4, Complex.real_smul,
      s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]
    push_cast
    ring
  rw [hplus, hminus]
  ring

/-- Second-order Taylor limit along a ray `t ↦ t • u` for an even smooth function. -/
theorem second_taylor_along {F : X → ℂ} (h : ContDiff ℝ ∞ F) (u : X)
    (heven : ∀ t : ℝ, F ((-t) • u) = F (t • u)) :
    Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • (F (t • u) - F 0)) (𝓝[≠] 0)
      (𝓝 (δ u (δ u F) 0 / 2)) := by
  let φ : ℝ → ℂ := fun t => F (t • u) - F 0
  have hφ : ContDiff ℝ ∞ φ := (smooth_line h u).sub contDiff_const
  have h0 : φ 0 = 0 := by simp [φ]
  have he : ∀ t, φ (-t) = φ t := fun t => by simp only [φ, heven t]
  have h1 : deriv φ 0 = 0 := even_deriv_zero hφ he
  have h2 : deriv (deriv φ) 0 = δ u (δ u F) 0 := by
    have hd1 : deriv φ = deriv (fun t : ℝ => F (t • u)) := by
      funext t
      exact deriv_sub_const (F 0)
    rw [hd1]
    have h2' := congrFun (deriv2_line h u) 0
    simpa [zero_smul] using h2'
  rw [← h2]
  exact tendsto_inv_sq_complex hφ h0 h1

/-- Fourth-order mixed Taylor limit connecting the symmetric plane difference
to `fourth F u v u v 0 / 2`, matching `WeakWard.MixedTaylor`. -/
theorem mixed_taylor_along {F : X → ℂ} (h : ContDiff ℝ ∞ F) (u v : X)
    (hu : ∀ t : ℝ, F (t • u) = F 0)
    (hv : ∀ t : ℝ, F (t • v) = F 0)
    (heven : ∀ t : ℝ, F ((-t) • (u + v)) = F (t • (u + v)) ∧
      F ((-t) • (u - v)) = F (t • (u - v))) :
    Tendsto (fun t : ℝ =>
      (t ^ 4)⁻¹ • (F (t • (u + v)) - F 0) + (t ^ 4)⁻¹ • (F (t • (u - v)) - F 0))
      (𝓝[≠] 0) (𝓝 (fourth F u v u v 0 / 2)) := by
  let f₁ : ℝ → ℂ := fun t => F (t • (u + v))
  let f₂ : ℝ → ℂ := fun t => F (t • (u - v))
  let φ : ℝ → ℂ := fun t => f₁ t + f₂ t - 2 * F 0
  have hf₁ : ContDiff ℝ ∞ f₁ := smooth_line h (u + v)
  have hf₂ : ContDiff ℝ ∞ f₂ := smooth_line h (u - v)
  have hφ : ContDiff ℝ ∞ φ := (hf₁.add hf₂).sub contDiff_const
  have h0 : φ 0 = 0 := by simp [φ, f₁, f₂]; ring
  have he : ∀ t, φ (-t) = φ t := fun t => by
    simp only [φ, f₁, f₂, (heven t).1, (heven t).2]
  have h1 : deriv φ 0 = 0 := even_deriv_zero hφ he
  have h3 : deriv^[3] φ 0 = 0 := even_deriv3_zero hφ he
  have hiter (k : ℕ) (hk : 1 ≤ k) :
      deriv^[k] φ = fun t => deriv^[k] f₁ t + deriv^[k] f₂ t := by
    have hstep1 : deriv φ = fun t => deriv f₁ t + deriv f₂ t := by
      funext t
      have ha : HasDerivAt (fun s => f₁ s + f₂ s) (deriv f₁ t + deriv f₂ t) t :=
        (hf₁.differentiable (by simp) t).hasDerivAt.add
          (hf₂.differentiable (by simp) t).hasDerivAt
      exact (ha.sub_const (2 * F 0)).deriv
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => exact hstep1
    | succ m ih =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have hcd₁ : ContDiff ℝ ∞ (deriv^[m + 1] f₁) := by
        clear * - hf₁
        induction (m + 1) with
        | zero => exact hf₁
        | succ n ih' => simpa only [Function.iterate_succ_apply'] using contDiff_deriv_complex ih'
      have hcd₂ : ContDiff ℝ ∞ (deriv^[m + 1] f₂) := by
        clear * - hf₂
        induction (m + 1) with
        | zero => exact hf₂
        | succ n ih' => simpa only [Function.iterate_succ_apply'] using contDiff_deriv_complex ih'
      rw [Function.iterate_succ_apply', ih hm1]
      funext t
      have ha : HasDerivAt (fun s => deriv^[m + 1] f₁ s + deriv^[m + 1] f₂ s)
          (deriv (deriv^[m + 1] f₁) t + deriv (deriv^[m + 1] f₂) t) t :=
        (hcd₁.differentiable (by simp) t).hasDerivAt.add
          (hcd₂.differentiable (by simp) t).hasDerivAt
      simpa only [Function.iterate_succ_apply'] using ha.deriv
  have hu0 := const_line_derivs h hu
  have hv0 := const_line_derivs h hv
  have h2 : deriv^[2] φ 0 = 0 := by
    rw [hiter 2 (by omega), deriv2_line h (u + v), deriv2_line h (u - v)]
    simp only [zero_smul]
    rw [second_symm_sum h u v, hu0.2.1, hv0.2.1]
    ring
  have h4 : deriv^[4] φ 0 = 12 * fourth F u v u v 0 := by
    rw [hiter 4 (by omega), deriv4_line h (u + v), deriv4_line h (u - v)]
    simp only [zero_smul]
    rw [fourth_symm_sum h u v, hu0.2.2, hv0.2.2]
    ring
  have ht := tendsto_inv_four_complex hφ h0 h1 h2 h3
  rw [h4, show 12 * fourth F u v u v 0 / 24 = fourth F u v u v 0 / 2 by ring] at ht
  refine ht.congr' (Eventually.of_forall fun t => ?_)
  simp only [φ, f₁, f₂, ← smul_add]
  congr 1
  ring

#print axioms second_taylor_along
#print axioms mixed_taylor_along

end DirectionalTaylor
end Hubbard.Ward.TraceJet
