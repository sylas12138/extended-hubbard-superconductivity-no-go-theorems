module

public import NoGo.WardSylvester
public import NoGo.WardRemainder
public import NoGo.WeakWard
public import NoGo.ThermoHessian

@[expose] public section

/-!
# General C∞ fourth-derivative and QBP kernel bridge (shared by PR #104 and PR #108)

This module connects smooth Hermitian matrix families `K : (E → ℝ) × (E → ℝ) → Op ι`
to:
1. Schwarz symmetry of `TraceJet.fourth` and the four-step Taylor limit (`MixedTaylor`).
2. Coordinate-basis extraction `qbpKernels Kdiag : Kernels E (Op ι)` with exact
   `taps = k.eval` on real directions and automatic `Conjugate` from Hermiticity.
3. Complex 4-linear `evalRawForm` satisfying `swap13`, `swap24`, and connecting
   `WeakWard.ward_pair` directly to `WardRemainder.Kernels.lower`.
-/

noncomputable section
namespace Hubbard.Ward.Bridge

open Matrix Finset Filter Topology NormedSpace Spectral TraceJet Geometry
open scoped ContDiff Matrix.Norms.L2Operator MatrixOrder ComplexOrder

section SmoothCalculus

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem delta_dir_add (F : X → Y) (u v x : X) :
    δ (u + v) F x = δ u F x + δ v F x :=
  (fderiv ℝ F x).map_add u v

theorem delta_dir_smul (F : X → Y) (r : ℝ) (u x : X) :
    δ (r • u) F x = r • δ u F x :=
  (fderiv ℝ F x).map_smul r u

theorem delta_dir_neg (F : X → Y) (u x : X) :
    δ (-u) F x = -δ u F x :=
  (fderiv ℝ F x).map_neg u

theorem delta_dir_sub (F : X → Y) (u v x : X) :
    δ (u - v) F x = δ u F x - δ v F x :=
  (fderiv ℝ F x).map_sub u v

theorem delta_dir_sum {κ : Type*} (s : Finset κ) (u : κ → X) (F : X → Y) (x : X) :
    δ (∑ i ∈ s, u i) F x = ∑ i ∈ s, δ (u i) F x :=
  map_sum (fderiv ℝ F x) u s

theorem delta_sub {F H : X → Y} (u : X) (hf : ContDiff ℝ ∞ F) (hh : ContDiff ℝ ∞ H) :
    δ u (F - H) = δ u F - δ u H := by
  funext x
  simp only [δ, Pi.sub_apply, fderiv_sub (hf.differentiable (by simp) x)
    (hh.differentiable (by simp) x)]
  rfl

theorem delta_neg {F : X → Y} (u : X) (_hf : ContDiff ℝ ∞ F) :
    δ u (-F) = -δ u F := by
  funext x
  simp only [δ, Pi.neg_apply, fderiv_neg]
  rfl

theorem delta_sum {κ : Type*} (s : Finset κ) (u : X) {F : κ → X → Y}
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (F i)) :
    δ u (fun x => ∑ i ∈ s, F i x) = fun x => ∑ i ∈ s, δ u (F i) x := by
  funext x
  have hd : ∀ i ∈ s, DifferentiableAt ℝ (F i) x := fun i hi =>
    (hf i hi).differentiable (by simp) x
  simp only [δ, fderiv_fun_sum hd]
  exact map_sum (ContinuousLinearMap.apply ℝ Y u) (fun i => fderiv ℝ (F i) x) s

theorem delta_comp_clm {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : Y →L[ℝ] Z) {F : X → Y} (hF : ContDiff ℝ ∞ F) (u : X) :
    δ u (fun x => L (F x)) = fun x => L (δ u F x) := by
  funext x
  have h := L.hasFDerivAt.comp x (hF.differentiable (by simp) x).hasFDerivAt
  change fderiv ℝ (L ∘ F) x u = L (fderiv ℝ F x u)
  rw [h.fderiv]
  rfl

theorem delta_neg_arg {F : X → Y} (hF : ContDiff ℝ ∞ F) (u : X) :
    δ u (fun x => F (-x)) = fun x => -δ u F (-x) := by
  funext x
  have h := (hF.differentiable (by simp) (-x)).hasFDerivAt.comp x (hasFDerivAt_id x).neg
  change fderiv ℝ (F ∘ Neg.neg) x u = -fderiv ℝ F (-x) u
  rw [h.fderiv]
  simp

/-- Schwarz symmetry of directional derivatives for `C^∞` maps. -/
theorem delta_comm {F : X → Y} (hF : ContDiff ℝ ∞ F) (u v x : X) :
    δ v (δ u F) x = δ u (δ v F) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    ((hF.fderiv_right (m := 1) (by simp)).differentiable (by simp)) x
  have hstep (a b : X) : δ b (δ a F) x = fderiv ℝ (fderiv ℝ F) x b a := by
    have hcomp := (ContinuousLinearMap.apply ℝ Y a).hasFDerivAt.comp x hfd.hasFDerivAt
    change fderiv ℝ (ContinuousLinearMap.apply ℝ Y a ∘ fderiv ℝ F) x b = _
    rw [hcomp.fderiv]
    rfl
  rw [hstep u v, hstep v u]
  have hsym := (hF.contDiffAt (x := x)).isSymmSndFDerivAt (n := ∞) (by simp)
  exact hsym.eq v u

theorem fourth_swap12 {F : X → ℂ} (hF : ContDiff ℝ ∞ F) (u v w t x : X) :
    fourth F u v w t x = fourth F v u w t x := by
  have h : δ v (δ u F) = δ u (δ v F) := funext fun y => delta_comm hF u v y
  simp only [fourth, h]

theorem fourth_swap23 {F : X → ℂ} (hF : ContDiff ℝ ∞ F) (u v w t x : X) :
    fourth F u v w t x = fourth F u w v t x := by
  have h : δ w (δ v (δ u F)) = δ v (δ w (δ u F)) :=
    funext fun y => delta_comm (smooth hF u) v w y
  simp only [fourth, h]

theorem fourth_swap34 {F : X → ℂ} (hF : ContDiff ℝ ∞ F) (u v w t x : X) :
    fourth F u v w t x = fourth F u v t w x :=
  delta_comm (smooth (smooth hF u) v) w t x

theorem fourth_swap13 {F : X → ℂ} (hF : ContDiff ℝ ∞ F) (u v w t x : X) :
    fourth F u v w t x = fourth F w v u t x := by
  rw [fourth_swap12 hF, fourth_swap23 hF, fourth_swap12 hF]

theorem fourth_swap24 {F : X → ℂ} (hF : ContDiff ℝ ∞ F) (u v w t x : X) :
    fourth F u v w t x = fourth F u t w v x := by
  rw [fourth_swap23 hF, fourth_swap34 hF, fourth_swap23 hF]

theorem fourth_add1 {F : X → ℂ} (hF : ContDiff ℝ ∞ F) (u₁ u₂ v w t x : X) :
    fourth F (u₁ + u₂) v w t x = fourth F u₁ v w t x + fourth F u₂ v w t x := by
  have h1 : δ (u₁ + u₂) F = δ u₁ F + δ u₂ F := funext fun y => delta_dir_add F u₁ u₂ y
  simp only [fourth, h1,
    delta_add v (smooth hF u₁) (smooth hF u₂),
    delta_add w (smooth (smooth hF u₁) v) (smooth (smooth hF u₂) v),
    delta_add t (smooth (smooth (smooth hF u₁) v) w) (smooth (smooth (smooth hF u₂) v) w),
    Pi.add_apply]

theorem fourth_add2 {F : X → ℂ} (hF : ContDiff ℝ ∞ F) (u v₁ v₂ w t x : X) :
    fourth F u (v₁ + v₂) w t x = fourth F u v₁ w t x + fourth F u v₂ w t x := by
  rw [fourth_swap12 hF u (v₁ + v₂), fourth_add1 hF,
    fourth_swap12 hF v₁ u, fourth_swap12 hF v₂ u]

theorem fourth_add3 {F : X → ℂ} (hF : ContDiff ℝ ∞ F) (u v w₁ w₂ t x : X) :
    fourth F u v (w₁ + w₂) t x = fourth F u v w₁ t x + fourth F u v w₂ t x := by
  rw [fourth_swap13 hF u v (w₁ + w₂), fourth_add1 hF,
    fourth_swap13 hF w₁ v u, fourth_swap13 hF w₂ v u]

theorem fourth_add4 {F : X → ℂ} (hF : ContDiff ℝ ∞ F) (u v w t₁ t₂ x : X) :
    fourth F u v w (t₁ + t₂) x = fourth F u v w t₁ x + fourth F u v w t₂ x := by
  rw [fourth_swap34 hF u v w (t₁ + t₂), fourth_add3 hF,
    fourth_swap34 hF u v t₁ w, fourth_swap34 hF u v t₂ w]

theorem fourth_neg1 {F : X → ℂ} (hF : ContDiff ℝ ∞ F) (u v w t x : X) :
    fourth F (-u) v w t x = -fourth F u v w t x := by
  have h1 : δ (-u) F = -δ u F := funext fun y => delta_dir_neg F u y
  simp only [fourth, h1, delta_neg v (smooth hF u),
    delta_neg w (smooth (smooth hF u) v),
    delta_neg t (smooth (smooth (smooth hF u) v) w), Pi.neg_apply]

theorem fourth_neg2 {F : X → ℂ} (hF : ContDiff ℝ ∞ F) (u v w t x : X) :
    fourth F u (-v) w t x = -fourth F u v w t x := by
  rw [fourth_swap12 hF, fourth_neg1 hF, fourth_swap12 hF]

theorem fourth_neg3 {F : X → ℂ} (hF : ContDiff ℝ ∞ F) (u v w t x : X) :
    fourth F u v (-w) t x = -fourth F u v w t x := by
  rw [fourth_swap13 hF, fourth_neg1 hF, fourth_swap13 hF]

theorem fourth_neg4 {F : X → ℂ} (hF : ContDiff ℝ ∞ F) (u v w t x : X) :
    fourth F u v w (-t) x = -fourth F u v w t x := by
  rw [fourth_swap34 hF, fourth_neg3 hF, fourth_swap34 hF]

theorem hasDerivAt_line {F : X → Y} (hF : ContDiff ℝ ∞ F) (u : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F (s • u)) (δ u F (t • u)) t := by
  have hl : HasDerivAt (fun s : ℝ => s • u) u t := by
    simpa using (hasDerivAt_id t).smul_const u
  exact (hF.differentiable (by simp) (t • u)).hasFDerivAt.comp_hasDerivAt t hl

theorem line_const_deriv {F : X → Y} (hF : ContDiff ℝ ∞ F) {u : X}
    (hc : ∀ t : ℝ, F (t • u) = F 0) (t : ℝ) :
    δ u F (t • u) = 0 := by
  have h1 := hasDerivAt_line hF u t
  have h2 : HasDerivAt (fun s : ℝ => F (s • u)) 0 t := by
    simpa only [hc] using hasDerivAt_const t (F 0)
  exact h1.unique h2

theorem line_const_second {F : X → Y} (hF : ContDiff ℝ ∞ F) {u : X}
    (hc : ∀ t : ℝ, F (t • u) = F 0) (t : ℝ) :
    δ u (δ u F) (t • u) = 0 :=
  line_const_deriv (smooth hF u) (fun s => by
    have h0 : δ u F 0 = 0 := by simpa using line_const_deriv hF hc 0
    rw [line_const_deriv hF hc s, h0]) t

theorem line_const_third {F : X → Y} (hF : ContDiff ℝ ∞ F) {u : X}
    (hc : ∀ t : ℝ, F (t • u) = F 0) (t : ℝ) :
    δ u (δ u (δ u F)) (t • u) = 0 :=
  line_const_deriv (smooth (smooth hF u) u) (fun s => by
    have h0 : δ u (δ u F) 0 = 0 := by simpa using line_const_second hF hc 0
    rw [line_const_second hF hc s, h0]) t

theorem line_const_fourth {F : X → ℂ} (hF : ContDiff ℝ ∞ F) {u : X}
    (hc : ∀ t : ℝ, F (t • u) = F 0) :
    fourth F u u u u 0 = 0 := by
  have h := line_const_deriv (smooth (smooth (smooth hF u) u) u) (fun s => by
    have h0 : δ u (δ u (δ u F)) 0 = 0 := by simpa using line_const_third hF hc 0
    rw [line_const_third hF hc s, h0]) 0
  simpa [fourth] using h

theorem even_first_zero {F : X → ℂ} (hF : ContDiff ℝ ∞ F) (he : ∀ x, F (-x) = F x) (u : X) :
    δ u F 0 = 0 := by
  have h : δ u (fun x => F (-x)) = δ u F := by
    congr 1; funext x; exact he x
  have h0 := congrFun h 0
  rw [delta_neg_arg hF u] at h0
  dsimp only at h0
  rw [neg_zero] at h0
  linear_combination -h0 / 2

theorem even_third_zero {F : X → ℂ} (hF : ContDiff ℝ ∞ F) (he : ∀ x, F (-x) = F x) (u v w : X) :
    δ w (δ v (δ u F)) 0 = 0 := by
  have h1 : ∀ x, δ u F (-x) = -δ u F x := by
    intro x
    have hh : δ u (fun y => F (-y)) = δ u F := by congr 1; funext y; exact he y
    have hx := congrFun hh x
    rw [delta_neg_arg hF u] at hx
    dsimp only at hx
    linear_combination -hx
  have h2 : ∀ x, δ v (δ u F) (-x) = δ v (δ u F) x := by
    intro x
    have hh : δ v (fun y => δ u F (-y)) = δ v (-δ u F) := by
      congr 1; funext y; exact h1 y
    have hx := congrFun hh x
    rw [delta_neg_arg (smooth hF u) v, delta_neg v (smooth hF u)] at hx
    dsimp only [Pi.neg_apply] at hx
    linear_combination -hx
  exact even_first_zero (smooth (smooth hF u) v) h2 w

/-- Four-step L'Hôpital limit for a real `C^4` function vanishing to order 3 at `0`. -/
theorem taylor_four_real {f f₁ f₂ f₃ : ℝ → ℝ} {c : ℝ}
    (h₁ : ∀ t, HasDerivAt f (f₁ t) t)
    (h₂ : ∀ t, HasDerivAt f₁ (f₂ t) t)
    (h₃ : ∀ t, HasDerivAt f₂ (f₃ t) t)
    (h₄ : HasDerivAt f₃ c 0)
    (z₀ : f 0 = 0) (z₁ : f₁ 0 = 0) (z₂ : f₂ 0 = 0) (z₃ : f₃ 0 = 0) :
    Tendsto (fun t : ℝ => (t ^ 4)⁻¹ * f t) (𝓝[≠] 0) (𝓝 (c / 24)) := by
  have hne : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  have hstep3 : Tendsto (fun t : ℝ => f₃ t / (24 * t)) (𝓝[≠] 0) (𝓝 (c / 24)) := by
    have hs := h₄.tendsto_slope.div_const 24
    refine hs.congr' (Eventually.of_forall fun t => ?_)
    rw [slope_def_field, z₃, sub_zero, sub_zero]
    field_simp
  have hstep2 : Tendsto (fun t : ℝ => f₂ t / (12 * t ^ 2)) (𝓝[≠] 0) (𝓝 (c / 24)) := by
    have hg : Tendsto f₂ (𝓝[≠] 0) (𝓝 0) := by
      simpa only [z₂] using (h₃ 0).continuousAt.continuousWithinAt (s := ({0}ᶜ : Set ℝ)) |>.tendsto
    have hdg (t : ℝ) : HasDerivAt (fun s : ℝ => 12 * s ^ 2) (24 * t) t := by
      convert ((hasDerivAt_id' t).pow 2).const_mul 12 using 1; ring
    have hg0 : Tendsto (fun s : ℝ => 12 * s ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((hdg 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
    exact HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall h₃) (Eventually.of_forall hdg)
      (hne.mono fun t ht => mul_ne_zero (by norm_num) ht) hg hg0 hstep3
  have hstep1 : Tendsto (fun t : ℝ => f₁ t / (4 * t ^ 3)) (𝓝[≠] 0) (𝓝 (c / 24)) := by
    have hg : Tendsto f₁ (𝓝[≠] 0) (𝓝 0) := by
      simpa only [z₁] using (h₂ 0).continuousAt.continuousWithinAt (s := ({0}ᶜ : Set ℝ)) |>.tendsto
    have hdg (t : ℝ) : HasDerivAt (fun s : ℝ => 4 * s ^ 3) (12 * t ^ 2) t := by
      convert ((hasDerivAt_id' t).pow 3).const_mul 4 using 1; ring
    have hg0 : Tendsto (fun s : ℝ => 4 * s ^ 3) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((hdg 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
    exact HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall h₂) (Eventually.of_forall hdg)
      (hne.mono fun t ht => mul_ne_zero (by norm_num) (pow_ne_zero 2 ht)) hg hg0 hstep2
  have hstep0 : Tendsto (fun t : ℝ => f t / t ^ 4) (𝓝[≠] 0) (𝓝 (c / 24)) := by
    have hg : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
      simpa only [z₀] using (h₁ 0).continuousAt.continuousWithinAt (s := ({0}ᶜ : Set ℝ)) |>.tendsto
    have hdg (t : ℝ) : HasDerivAt (fun s : ℝ => s ^ 4) (4 * t ^ 3) t := by
      convert (hasDerivAt_id' t).pow 4 using 1; ring
    have hg0 : Tendsto (fun s : ℝ => s ^ 4) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((hdg 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
    exact HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall h₁) (Eventually.of_forall hdg)
      (hne.mono fun t ht => mul_ne_zero (by norm_num) (pow_ne_zero 3 ht)) hg hg0 hstep1
  refine hstep0.congr' (Eventually.of_forall fun t => ?_)
  rw [div_eq_inv_mul]

/-- Four-step L'Hôpital limit for a complex `C^4` function vanishing to order 3 at `0`. -/
theorem taylor_four_complex {f f₁ f₂ f₃ : ℝ → ℂ} {c : ℂ}
    (h₁ : ∀ t, HasDerivAt f (f₁ t) t)
    (h₂ : ∀ t, HasDerivAt f₁ (f₂ t) t)
    (h₃ : ∀ t, HasDerivAt f₂ (f₃ t) t)
    (h₄ : HasDerivAt f₃ c 0)
    (z₀ : f 0 = 0) (z₁ : f₁ 0 = 0) (z₂ : f₂ 0 = 0) (z₃ : f₃ 0 = 0) :
    Tendsto (fun t : ℝ => (t ^ 4)⁻¹ • f t) (𝓝[≠] 0) (𝓝 (c / 24)) := by
  have hre := taylor_four_real
    (fun t => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h₁ t))
    (fun t => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h₂ t))
    (fun t => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h₃ t))
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h₄)
    (by simp [z₀]) (by simp [z₁]) (by simp [z₂]) (by simp [z₃])
  have him := taylor_four_real
    (fun t => Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (h₁ t))
    (fun t => Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (h₂ t))
    (fun t => Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (h₃ t))
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h₄)
    (by simp [z₀]) (by simp [z₁]) (by simp [z₂]) (by simp [z₃])
  have hlim :
      Tendsto (fun t : ℝ => (((t ^ 4)⁻¹ * (f t).re : ℝ) : ℂ) +
        (((t ^ 4)⁻¹ * (f t).im : ℝ) : ℂ) * Complex.I)
      (𝓝[≠] 0) (𝓝 (((c.re / 24 : ℝ) : ℂ) + ((c.im / 24 : ℝ) : ℂ) * Complex.I)) :=
    ((Complex.continuous_ofReal.tendsto _).comp hre).add
      (((Complex.continuous_ofReal.tendsto _).comp him).mul tendsto_const_nhds)
  have htarget : ((c.re / 24 : ℝ) : ℂ) + ((c.im / 24 : ℝ) : ℂ) * Complex.I = c / 24 := by
    push_cast
    rw [div_mul_eq_mul_div, ← add_div, Complex.re_add_im]
  rw [htarget] at hlim
  refine hlim.congr' (Eventually.of_forall fun t => ?_)
  push_cast
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, mul_assoc, ← mul_add,
    Complex.re_add_im]

/-- Exact fourth-order mixed Taylor limit along `(u + v)` and `(u - v)` for any even `C^∞`
function constant on the coordinate axes `t • u` and `t • v`. -/
theorem mixed_taylor_of_smooth {F : X → ℂ} (hF : ContDiff ℝ ∞ F)
    (he : ∀ x, F (-x) = F x) {u v : X}
    (hu : ∀ t : ℝ, F (t • u) = F 0) (hv : ∀ t : ℝ, F (t • v) = F 0) :
    Tendsto (fun t : ℝ =>
        (t ^ 4)⁻¹ • (F (t • (u + v)) - F 0) + (t ^ 4)⁻¹ • (F (t • (u - v)) - F 0))
      (𝓝[≠] 0) (𝓝 (fourth F u v u v 0 / 2)) := by
  let a := u + v
  let b := u - v
  let g (t : ℝ) : ℂ := (F (t • a) - F 0) + (F (t • b) - F 0)
  let g₁ (t : ℝ) : ℂ := δ a F (t • a) + δ b F (t • b)
  let g₂ (t : ℝ) : ℂ := δ a (δ a F) (t • a) + δ b (δ b F) (t • b)
  let g₃ (t : ℝ) : ℂ := δ a (δ a (δ a F)) (t • a) + δ b (δ b (δ b F)) (t • b)
  let c : ℂ := fourth F a a a a 0 + fourth F b b b b 0
  have hd₁ (t : ℝ) : HasDerivAt g (g₁ t) t :=
    ((hasDerivAt_line hF a t).sub_const _).add ((hasDerivAt_line hF b t).sub_const _)
  have hd₂ (t : ℝ) : HasDerivAt g₁ (g₂ t) t :=
    (hasDerivAt_line (smooth hF a) a t).add (hasDerivAt_line (smooth hF b) b t)
  have hd₃ (t : ℝ) : HasDerivAt g₂ (g₃ t) t :=
    (hasDerivAt_line (smooth (smooth hF a) a) a t).add
      (hasDerivAt_line (smooth (smooth hF b) b) b t)
  have hd₄ : HasDerivAt g₃ c 0 := by
    have hA := hasDerivAt_line (smooth (smooth (smooth hF a) a) a) a 0
    have hB := hasDerivAt_line (smooth (smooth (smooth hF b) b) b) b 0
    rw [zero_smul] at hA hB
    exact hA.add hB
  have hz₀ : g 0 = 0 := by simp [g]
  have hz₁ : g₁ 0 = 0 := by
    simp only [g₁, zero_smul, even_first_zero hF he, add_zero]
  have hz₂ : g₂ 0 = 0 := by
    have h2 (w₁ w₂ : X) : δ (w₁ + w₂) (δ (w₁ + w₂) F) 0 =
        δ w₁ (δ w₁ F) 0 + δ w₂ (δ w₁ F) 0 + δ w₁ (δ w₂ F) 0 + δ w₂ (δ w₂ F) 0 := by
      have h' : δ (w₁ + w₂) F = δ w₁ F + δ w₂ F := funext fun y => delta_dir_add F w₁ w₂ y
      rw [h', delta_dir_add, delta_add w₁ (smooth hF w₁) (smooth hF w₂),
        delta_add w₂ (smooth hF w₁) (smooth hF w₂)]
      simp only [Pi.add_apply]
      ring
    have h2m : δ (u - v) (δ (u - v) F) 0 =
        δ u (δ u F) 0 - δ v (δ u F) 0 - δ u (δ v F) 0 + δ v (δ v F) 0 := by
      rw [sub_eq_add_neg, h2 u (-v)]
      have hnv : δ (-v) F = -δ v F := funext fun y => delta_dir_neg F v y
      simp only [hnv, delta_dir_neg, delta_neg u (smooth hF v), delta_neg v (smooth hF v),
        Pi.neg_apply, neg_neg]
      ring
    simp only [g₂, zero_smul, a, b]
    rw [h2 u v, h2m]
    have hu2 : δ u (δ u F) 0 = 0 := by simpa using line_const_second hF hu 0
    have hv2 : δ v (δ v F) 0 = 0 := by simpa using line_const_second hF hv 0
    rw [hu2, hv2]
    ring
  have hz₃ : g₃ 0 = 0 := by
    simp only [g₃, zero_smul, even_third_zero hF he, add_zero]
  have hc : c = 12 * fourth F u v u v 0 := by
    have hexp (s₁ s₂ : X) :
        fourth F (s₁ + s₂) (s₁ + s₂) (s₁ + s₂) (s₁ + s₂) 0 =
          fourth F s₁ s₁ s₁ s₁ 0 +
          4 * fourth F s₁ s₁ s₁ s₂ 0 +
          6 * fourth F s₁ s₂ s₁ s₂ 0 +
          4 * fourth F s₁ s₂ s₂ s₂ 0 +
          fourth F s₂ s₂ s₂ s₂ 0 := by
      simp only [fourth_add1 hF, fourth_add2 hF, fourth_add3 hF, fourth_add4 hF]
      have p1 : fourth F s₁ s₁ s₂ s₁ 0 = fourth F s₁ s₁ s₁ s₂ 0 := fourth_swap34 hF _ _ _ _ _
      have p2 : fourth F s₁ s₂ s₁ s₁ 0 = fourth F s₁ s₁ s₁ s₂ 0 := by
        rw [fourth_swap23 hF, fourth_swap34 hF]
      have p3 : fourth F s₂ s₁ s₁ s₁ 0 = fourth F s₁ s₁ s₁ s₂ 0 := by
        rw [fourth_swap12 hF, fourth_swap23 hF, fourth_swap34 hF]
      have q1 : fourth F s₁ s₁ s₂ s₂ 0 = fourth F s₁ s₂ s₁ s₂ 0 := fourth_swap23 hF _ _ _ _ _
      have q2 : fourth F s₁ s₂ s₂ s₁ 0 = fourth F s₁ s₂ s₁ s₂ 0 := fourth_swap34 hF _ _ _ _ _
      have q3 : fourth F s₂ s₁ s₁ s₂ 0 = fourth F s₁ s₂ s₁ s₂ 0 := fourth_swap12 hF _ _ _ _ _
      have q4 : fourth F s₂ s₁ s₂ s₁ 0 = fourth F s₁ s₂ s₁ s₂ 0 := by
        rw [fourth_swap12 hF, fourth_swap34 hF]
      have q5 : fourth F s₂ s₂ s₁ s₁ 0 = fourth F s₁ s₂ s₁ s₂ 0 := by
        rw [fourth_swap23 hF, fourth_swap12 hF, fourth_swap34 hF]
      have r1 : fourth F s₂ s₁ s₂ s₂ 0 = fourth F s₁ s₂ s₂ s₂ 0 := fourth_swap12 hF _ _ _ _ _
      have r2 : fourth F s₂ s₂ s₁ s₂ 0 = fourth F s₁ s₂ s₂ s₂ 0 := fourth_swap13 hF _ _ _ _ _
      have r3 : fourth F s₂ s₂ s₂ s₁ 0 = fourth F s₁ s₂ s₂ s₂ 0 := by
        rw [fourth_swap34 hF, fourth_swap13 hF]
      rw [p1, p2, p3, q1, q2, q3, q4, q5, r1, r2, r3]
      ring
    have hplus := hexp u v
    have hminus := hexp u (-v)
    simp only [fourth_neg1 hF, fourth_neg2 hF, fourth_neg3 hF, fourth_neg4 hF,
      mul_neg, neg_neg] at hminus
    simp only [c, a, b, sub_eq_add_neg, hplus, hminus,
      line_const_fourth hF hu, line_const_fourth hF hv]
    ring
  have hlim := taylor_four_complex hd₁ hd₂ hd₃ hd₄ hz₀ hz₁ hz₂ hz₃
  rw [hc, show (12 : ℂ) * fourth F u v u v 0 / 24 = fourth F u v u v 0 / 2 by ring] at hlim
  refine hlim.congr' (Eventually.of_forall fun t => ?_)
  simp only [g, a, b, smul_add]

end SmoothCalculus

section QBPBridge

variable {V E E_phys I ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]

/-- Real two-axis source space `(u_a, u_b)` over index type `E`. -/
abbrev Src (E : Type) := (E → ℝ) × (E → ℝ)

def eA (l : E) : Src E := (Pi.single l 1, 0)
def eB (l : E) : Src E := (0, Pi.single l 1)

def dirA (f : E → ℂ) : Src E := (fun l => (f l).re, 0)
def dirB (f : E → ℂ) : Src E := (0, fun l => (f l).re)

theorem dirA_eq_sum (f : E → ℂ) : dirA f = ∑ l : E, (f l).re • eA l := by
  ext l
  · rw [Prod.fst_sum]
    simp [dirA, eA, Pi.single_apply]
  · rw [Prod.snd_sum]
    simp [dirA, eA]

theorem dirB_eq_sum (f : E → ℂ) : dirB f = ∑ l : E, (f l).re • eB l := by
  ext l
  · rw [Prod.fst_sum]
    simp [dirB, eB]
  · rw [Prod.snd_sum]
    simp [dirB, eB, Pi.single_apply]

omit [Fintype E] [DecidableEq E] in
theorem dirA_neg (f : E → ℂ) : dirA (-f) = -dirA f := by
  ext l <;> simp [dirA]

omit [Fintype E] [DecidableEq E] in
theorem dirB_neg (f : E → ℂ) : dirB (-f) = -dirB f := by
  ext l <;> simp [dirB]

section PhiLinearity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem phi_add {H : X → Op ι} (hH : ∀ x, (H x).IsHermitian) (u v x : X) :
    phi H (u + v) x = phi H u x + phi H v x := by
  apply (syl_inv (hH x)).injective
  rw [map_add]
  change J (phi H (u + v) x) (rho H x) = J (phi H u x) (rho H x) + J (phi H v x) (rho H x)
  rw [← law hH (u + v) x, ← law hH u x, ← law hH v x, delta_dir_add]
  abel

theorem phi_smul {H : X → Op ι} (hH : ∀ x, (H x).IsHermitian) (r : ℝ) (u x : X) :
    phi H (r • u) x = r • phi H u x := by
  apply (syl_inv (hH x)).injective
  rw [map_smul]
  change J (phi H (r • u) x) (rho H x) = r • J (phi H u x) (rho H x)
  rw [← law hH (r • u) x, ← law hH u x, delta_dir_smul, smul_add]

theorem phi_sum {κ : Type*} (s : Finset κ) {H : X → Op ι} (hH : ∀ x, (H x).IsHermitian)
    (c : κ → ℝ) (u : κ → X) (x : X) :
    phi H (∑ i ∈ s, c i • u i) x = ∑ i ∈ s, c i • phi H (u i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [sum_empty]
      have h0 : phi H (0 : X) x = 0 := by
        have := phi_smul hH 0 (0 : X) x
        simpa using this
      exact h0
  | insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha, phi_add hH, phi_smul hH, ih]

theorem delta_herm {F : X → Op ι} (hF : ContDiff ℝ ∞ F) (hH : ∀ x, (F x).IsHermitian)
    (u x : X) : (δ u F x).IsHermitian := by
  let adjCLM : Op ι →L[ℝ] Op ι :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A => Aᴴ
        map_add' := fun A B => Matrix.conjTranspose_add A B
        map_smul' := fun r A => by simp [Matrix.conjTranspose_smul] }
  have h1 := congrFun (delta_comp_clm adjCLM hF u) x
  have h2 : (fun y => adjCLM (F y)) = F := funext fun y => (hH y).eq
  rw [h2] at h1
  exact h1.symm

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem rho_herm {H : X → Op ι} (hH : ∀ x, (H x).IsHermitian) (x : X) :
    (rho H x).IsHermitian := by
  change (exp (H x))ᴴ = exp (H x)
  rw [← Matrix.star_eq_conjTranspose, star_exp, Matrix.star_eq_conjTranspose, (hH x).eq]

theorem phi_herm {H : X → Op ι} (hd : ContDiff ℝ ∞ H) (hH : ∀ x, (H x).IsHermitian)
    (u x : X) : (phi H u x).IsHermitian := by
  apply (syl_inv (hH x)).injective
  have hl := law hH u x
  have hdl : (δ u (rho H) x).IsHermitian := delta_herm (smooth_rho hd) (rho_herm hH) u x
  have hr : (rho H x).IsHermitian := rho_herm hH x
  change J (phi H u x)ᴴ (rho H x) = J (phi H u x) (rho H x)
  rw [← hl]
  have hc := congrArg Matrix.conjTranspose hl
  rw [Matrix.conjTranspose_add, hdl.eq] at hc
  rw [hc, J, J, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hr.eq,
    add_comm]

end PhiLinearity

/-- Coordinate-basis QBP derivative kernels extracted from any smooth Hermitian family `K`. -/
def qbpKernels (K : Src E → Op ι) : Kernels E (Op ι) where
  x₁ a := phi K (eA a) 0
  x₂ b := phi K (eB b) 0
  x₃ c := phi K (eA c) 0
  x₄ d := phi K (eB d) 0
  k₁₂ a b := δ (eB b) (phi K (eA a)) 0
  k₁₃ a c := δ (eA c) (phi K (eA a)) 0
  k₁₄ a d := δ (eB d) (phi K (eA a)) 0
  k₂₃ b c := δ (eA c) (phi K (eB b)) 0
  k₂₄ b d := δ (eB d) (phi K (eB b)) 0
  k₃₄ c d := δ (eB d) (phi K (eA c)) 0
  k₁₂₃ a b c := δ (eA c) (δ (eB b) (phi K (eA a))) 0
  k₁₂₄ a b d := δ (eB d) (δ (eB b) (phi K (eA a))) 0
  k₁₃₄ c d a := δ (eB d) (δ (eA c) (phi K (eA a))) 0
  k₂₃₄ c d b := δ (eB d) (δ (eA c) (phi K (eB b))) 0
  k₁₂₃₄ a b c d := δ (eB d) (δ (eA c) (δ (eB b) (phi K (eA a)))) 0

theorem qbpKernels_conjugate {K : Src E → Op ι}
    (hd : ContDiff ℝ ∞ K) (hH : ∀ x, (K x).IsHermitian) :
    (qbpKernels K).Conjugate := by
  refine ⟨?_, ?_, ?_⟩
  · funext a
    exact (phi_herm hd hH (eA a) 0).eq.symm
  · funext b
    exact (phi_herm hd hH (eB b) 0).eq.symm
  · funext a b
    exact (delta_herm (smooth_phi hd hH (eA a)) (phi_herm hd hH (eA a)) (eB b) 0).eq.symm

omit [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι] in
theorem real_smul_eq_complex {f : E → ℂ} (hf : RealField f) (l : E) (A : Op ι) :
    (f l).re • A = f l • A := by
  rw [← Complex.coe_smul, field_re hf l]

/-- Exact match between `TraceJet.taps` and `(qbpKernels K).eval` on real fields. -/
theorem taps_eq_eval {K : Src E → Op ι}
    (hd : ContDiff ℝ ∞ K) (hH : ∀ x, (K x).IsHermitian)
    {a b c d : E → ℂ} (ha : RealField a) (hb : RealField b)
    (hc : RealField c) (hd' : RealField d) :
    taps K (dirA a) (dirB b) (dirA c) (dirB d) 0 =
      (qbpKernels K).eval a b c d := by
  have hphiA (f : E → ℂ) (hf : RealField f) :
      phi K (dirA f) = fun x => ∑ l : E, (f l).re • phi K (eA l) x := by
    funext x
    rw [dirA_eq_sum, phi_sum univ hH]
  have hphiB (f : E → ℂ) (hf : RealField f) :
      phi K (dirB f) = fun x => ∑ l : E, (f l).re • phi K (eB l) x := by
    funext x
    rw [dirB_eq_sum, phi_sum univ hH]
  have hW1 (f : E → ℂ) (hf : RealField f) (p : E → Op ι) :
      (∑ l : E, (f l).re • p l) = W f p := by
    refine sum_congr rfl fun l _ => real_smul_eq_complex hf l (p l)
  have hδ1 (u : Src E) (F : E → Src E → Op ι) (hF : ∀ l, ContDiff ℝ ∞ (F l))
      (f : E → ℂ) :
      δ u (fun x => ∑ l : E, (f l).re • F l x) =
        fun x => ∑ l : E, (f l).re • δ u (F l) x := by
    have hsm (l : E) : ContDiff ℝ ∞ (fun x => (f l).re • F l x) := (hF l).const_smul (f l).re
    rw [delta_sum univ u (fun l _ => hsm l)]
    funext x
    refine sum_congr rfl fun l _ => ?_
    exact congrFun (delta_scale u (f l).re (F l)) x
  have hδ2 (u : E → Src E) (g : E → ℂ) (F : Src E → Op ι) (x : Src E) :
      δ (∑ l : E, (g l).re • u l) F x = ∑ l : E, (g l).re • δ (u l) F x := by
    rw [delta_dir_sum]
    refine sum_congr rfl fun l _ => delta_dir_smul F _ _ _
  have hsA (l : E) : ContDiff ℝ ∞ (phi K (eA l)) := smooth_phi hd hH (eA l)
  have hsB (l : E) : ContDiff ℝ ∞ (phi K (eB l)) := smooth_phi hd hH (eB l)
  have h2 (u : E → Src E) (f g : E → ℂ) (hf : RealField f) (hg : RealField g)
      (P : E → Src E → Op ι) (hP : ∀ l, ContDiff ℝ ∞ (P l)) :
      δ (∑ j : E, (g j).re • u j) (fun x => ∑ i : E, (f i).re • P i x) 0 =
        W2 f g (fun i j => δ (u j) (P i) 0) := by
    rw [hδ2]
    simp_rw [hδ1 _ P hP f, W2, W, Finset.smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [real_smul_eq_complex hf i, real_smul_eq_complex hg j, smul_comm]
  have h3_ab (u v : E → Src E) (f g h : E → ℂ)
      (hf : RealField f) (hg : RealField g) (hh : RealField h)
      (P : E → Src E → Op ι) (hP : ∀ l, ContDiff ℝ ∞ (P l)) :
      δ (∑ k : E, (h k).re • v k)
        (δ (∑ j : E, (g j).re • u j) (fun x => ∑ i : E, (f i).re • P i x)) 0 =
      W3 f g h (fun i j k => δ (v k) (δ (u j) (P i)) 0) := by
    have hmid :
        δ (∑ j : E, (g j).re • u j) (fun x => ∑ i : E, (f i).re • P i x) =
        fun x => ∑ j : E, (g j).re • ∑ i : E, (f i).re • δ (u j) (P i) x := by
      funext x
      rw [hδ2]
      refine sum_congr rfl fun j _ => ?_
      rw [hδ1 (u j) P hP f]
    rw [hmid, hδ2]
    have hstep1 (k : E) :
        δ (v k) (fun x => ∑ j : E, (g j).re • ∑ i : E, (f i).re • δ (u j) (P i) x) 0 =
        ∑ j : E, (g j).re • ∑ i : E, (f i).re • δ (v k) (δ (u j) (P i)) 0 := by
      have h1 := congrFun (hδ1 (v k) (fun j x => ∑ i : E, (f i).re • δ (u j) (P i) x)
        (fun j => ContDiff.sum fun i _ => (smooth (hP i) (u j)).const_smul (f i).re) g) 0
      rw [h1]
      refine sum_congr rfl fun j _ => ?_
      congr 1
      exact congrFun (hδ1 (v k) (fun i => δ (u j) (P i)) (fun i => smooth (hP i) (u j)) f) 0
    simp_rw [hstep1]
    simp only [W3, W2, W, Finset.smul_sum]
    rw [sum_comm]
    conv_lhs => arg 2; ext j; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    simp only [real_smul_eq_complex hf i, real_smul_eq_complex hg j, real_smul_eq_complex hh k,
      smul_smul]
    congr 1; ring
  have h3_cd (u v : E → Src E) (f g h : E → ℂ)
      (hf : RealField f) (hg : RealField g) (hh : RealField h)
      (P : E → Src E → Op ι) (hP : ∀ l, ContDiff ℝ ∞ (P l)) :
      δ (∑ k : E, (h k).re • v k)
        (δ (∑ j : E, (g j).re • u j) (fun x => ∑ i : E, (f i).re • P i x)) 0 =
      W3 g h f (fun j k i => δ (v k) (δ (u j) (P i)) 0) := by
    rw [h3_ab u v f g h hf hg hh P hP]
    simp only [W3, W2, W, Finset.smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
    simp only [smul_smul]
    congr 1; ring
  have h4 (u v w : E → Src E) (f g h l : E → ℂ)
      (hf : RealField f) (hg : RealField g) (hh : RealField h) (hl : RealField l)
      (P : E → Src E → Op ι) (hP : ∀ i, ContDiff ℝ ∞ (P i)) :
      δ (∑ m : E, (l m).re • w m)
        (δ (∑ k : E, (h k).re • v k)
          (δ (∑ j : E, (g j).re • u j) (fun x => ∑ i : E, (f i).re • P i x))) 0 =
      W4 f g h l (fun i j k m => δ (w m) (δ (v k) (δ (u j) (P i))) 0) := by
    have hmid1 :
        δ (∑ j : E, (g j).re • u j) (fun x => ∑ i : E, (f i).re • P i x) =
        fun x => ∑ j : E, (g j).re • ∑ i : E, (f i).re • δ (u j) (P i) x := by
      funext x; rw [hδ2]; refine sum_congr rfl fun j _ => ?_; rw [hδ1 _ P hP f]
    have hmid2 :
        δ (∑ k : E, (h k).re • v k)
          (fun x => ∑ j : E, (g j).re • ∑ i : E, (f i).re • δ (u j) (P i) x) =
        fun x => ∑ k : E, (h k).re • ∑ j : E, (g j).re • ∑ i : E,
          (f i).re • δ (v k) (δ (u j) (P i)) x := by
      funext x
      rw [hδ2]
      refine sum_congr rfl fun k _ => ?_
      have h1 := congrFun (hδ1 (v k) (fun j x => ∑ i : E, (f i).re • δ (u j) (P i) x)
        (fun j => ContDiff.sum fun i _ => (smooth (hP i) (u j)).const_smul (f i).re) g) x
      rw [h1]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      congr 1
      exact congrFun (hδ1 (v k) (fun i => δ (u j) (P i)) (fun i => smooth (hP i) (u j)) f) x
    rw [hmid1, hmid2, hδ2]
    have hstep4 (m : E) :
        δ (w m) (fun x => ∑ k : E, (h k).re • ∑ j : E, (g j).re • ∑ i : E,
          (f i).re • δ (v k) (δ (u j) (P i)) x) 0 =
        ∑ k : E, (h k).re • ∑ j : E, (g j).re • ∑ i : E,
          (f i).re • δ (w m) (δ (v k) (δ (u j) (P i))) 0 := by
      have h1 := congrFun (hδ1 (w m)
        (fun k x => ∑ j : E, (g j).re • ∑ i : E, (f i).re • δ (v k) (δ (u j) (P i)) x)
        (fun k => ContDiff.sum fun j _ =>
          (ContDiff.sum fun i _ =>
            (smooth (smooth (hP i) (u j)) (v k)).const_smul (f i).re).const_smul (g j).re) h) 0
      rw [h1]
      refine sum_congr rfl fun k _ => ?_
      congr 1
      have h2' := congrFun (hδ1 (w m)
        (fun j x => ∑ i : E, (f i).re • δ (v k) (δ (u j) (P i)) x)
        (fun j => ContDiff.sum fun i _ =>
          (smooth (smooth (hP i) (u j)) (v k)).const_smul (f i).re) g) 0
      rw [h2']
      refine sum_congr rfl fun j _ => ?_
      congr 1
      exact congrFun (hδ1 (w m) (fun i => δ (v k) (δ (u j) (P i)))
        (fun i => smooth (smooth (hP i) (u j)) (v k)) f) 0
    simp_rw [hstep4]
    simp only [W4, W3, W2, W, Finset.smul_sum]
    have hterm (m k j i : E) :
        (l m).re • (h k).re • (g j).re • (f i).re • δ (w m) (δ (v k) (δ (u j) (P i))) 0 =
        f i • g j • h k • l m • δ (w m) (δ (v k) (δ (u j) (P i))) 0 := by
      simp only [real_smul_eq_complex hf, real_smul_eq_complex hg, real_smul_eq_complex hh,
        real_smul_eq_complex hl, smul_smul]
      congr 1; ring
    simp_rw [hterm]
    conv_lhs => arg 2; ext m; arg 2; ext k; rw [sum_comm]
    conv_lhs => arg 2; ext m; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    conv_lhs => arg 2; ext m; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_comm
  unfold taps samples Kernels.eval qbpKernels
  rw [hphiA a ha, hphiB b hb, hphiA c hc, hphiB d hd']
  congr 1
  · exact hW1 a ha _
  · exact hW1 b hb _
  · exact hW1 c hc _
  · exact hW1 d hd' _
  · rw [dirB_eq_sum]; exact h2 eB a b ha hb _ hsA
  · rw [dirA_eq_sum]; exact h2 eA a c ha hc _ hsA
  · rw [dirB_eq_sum]; exact h2 eB a d ha hd' _ hsA
  · rw [dirA_eq_sum]; exact h2 eA b c hb hc _ hsB
  · rw [dirB_eq_sum]; exact h2 eB b d hb hd' _ hsB
  · rw [dirB_eq_sum]; exact h2 eB c d hc hd' _ hsA
  · rw [dirA_eq_sum, dirB_eq_sum]; exact h3_ab eB eA a b c ha hb hc _ hsA
  · rw [dirB_eq_sum b, dirB_eq_sum d]; exact h3_ab eB eB a b d ha hb hd' _ hsA
  · rw [dirB_eq_sum, dirA_eq_sum]; exact h3_cd eA eB a c d ha hc hd' _ hsA
  · rw [dirB_eq_sum, dirA_eq_sum]; exact h3_cd eA eB b c d hb hc hd' _ hsB
  · rw [dirB_eq_sum b, dirA_eq_sum c, dirB_eq_sum d]; exact h4 eB eA eB a b c d ha hb hc hd' _ hsA

section EvalLinearity

variable {A : Type*} [CStarAlgebra A] (k : Kernels E A)

omit [DecidableEq E] in
private theorem W_add (a a' : E → ℂ) (p : E → A) : W (a + a') p = W a p + W a' p := by
  simp only [W, Pi.add_apply, add_smul, sum_add_distrib]

omit [DecidableEq E] in
private theorem W_smul (z : ℂ) (a : E → ℂ) (p : E → A) : W (z • a) p = z • W a p := by
  simp only [W, Pi.smul_apply, smul_eq_mul, smul_sum, smul_smul]

omit [DecidableEq E] in
private theorem W2_add1 (a a' b : E → ℂ) (p : E → E → A) :
    W2 (a + a') b p = W2 a b p + W2 a' b p := W_add _ _ _

omit [DecidableEq E] in
private theorem W2_add2 (a b b' : E → ℂ) (p : E → E → A) :
    W2 a (b + b') p = W2 a b p + W2 a b' p := by
  rw [W2, W2, W2]
  simp_rw [W_add]
  simp only [W, smul_add, sum_add_distrib]

omit [DecidableEq E] in
private theorem W2_smul1 (z : ℂ) (a b : E → ℂ) (p : E → E → A) :
    W2 (z • a) b p = z • W2 a b p := W_smul _ _ _

omit [DecidableEq E] in
private theorem W2_smul2 (z : ℂ) (a b : E → ℂ) (p : E → E → A) :
    W2 a (z • b) p = z • W2 a b p := by
  rw [W2, W2]
  simp_rw [W_smul]
  simp only [W, smul_sum, smul_comm z]

omit [DecidableEq E] in
private theorem W3_add1 (a a' b c : E → ℂ) (p : E → E → E → A) :
    W3 (a + a') b c p = W3 a b c p + W3 a' b c p := W_add _ _ _

omit [DecidableEq E] in
private theorem W3_add2 (a b b' c : E → ℂ) (p : E → E → E → A) :
    W3 a (b + b') c p = W3 a b c p + W3 a b' c p := by
  rw [W3, W3, W3]
  simp_rw [W2_add1]
  simp only [W, smul_add, sum_add_distrib]

omit [DecidableEq E] in
private theorem W3_add3 (a b c c' : E → ℂ) (p : E → E → E → A) :
    W3 a b (c + c') p = W3 a b c p + W3 a b c' p := by
  rw [W3, W3, W3]
  simp_rw [W2_add2]
  simp only [W, smul_add, sum_add_distrib]

omit [DecidableEq E] in
private theorem W3_smul1 (z : ℂ) (a b c : E → ℂ) (p : E → E → E → A) :
    W3 (z • a) b c p = z • W3 a b c p := W_smul _ _ _

omit [DecidableEq E] in
private theorem W3_smul2 (z : ℂ) (a b c : E → ℂ) (p : E → E → E → A) :
    W3 a (z • b) c p = z • W3 a b c p := by
  rw [W3, W3]
  simp_rw [W2_smul1]
  simp only [W, smul_sum, smul_comm z]

omit [DecidableEq E] in
private theorem W3_smul3 (z : ℂ) (a b c : E → ℂ) (p : E → E → E → A) :
    W3 a b (z • c) p = z • W3 a b c p := by
  rw [W3, W3]
  simp_rw [W2_smul2]
  simp only [W, smul_sum, smul_comm z]

omit [DecidableEq E] in
private theorem W4_add1 (a a' b c d : E → ℂ) (p : E → E → E → E → A) :
    W4 (a + a') b c d p = W4 a b c d p + W4 a' b c d p := W_add _ _ _

omit [DecidableEq E] in
private theorem W4_add2 (a b b' c d : E → ℂ) (p : E → E → E → E → A) :
    W4 a (b + b') c d p = W4 a b c d p + W4 a b' c d p := by
  rw [W4, W4, W4]
  simp_rw [W3_add1]
  simp only [W, smul_add, sum_add_distrib]

omit [DecidableEq E] in
private theorem W4_add3 (a b c c' d : E → ℂ) (p : E → E → E → E → A) :
    W4 a b (c + c') d p = W4 a b c d p + W4 a b c' d p := by
  rw [W4, W4, W4]
  simp_rw [W3_add2]
  simp only [W, smul_add, sum_add_distrib]

omit [DecidableEq E] in
private theorem W4_add4 (a b c d d' : E → ℂ) (p : E → E → E → E → A) :
    W4 a b c (d + d') p = W4 a b c d p + W4 a b c d' p := by
  rw [W4, W4, W4]
  simp_rw [W3_add3]
  simp only [W, smul_add, sum_add_distrib]

omit [DecidableEq E] in
private theorem W4_smul1 (z : ℂ) (a b c d : E → ℂ) (p : E → E → E → E → A) :
    W4 (z • a) b c d p = z • W4 a b c d p := W_smul _ _ _

omit [DecidableEq E] in
private theorem W4_smul2 (z : ℂ) (a b c d : E → ℂ) (p : E → E → E → E → A) :
    W4 a (z • b) c d p = z • W4 a b c d p := by
  rw [W4, W4]
  simp_rw [W3_smul1]
  simp only [W, smul_sum, smul_comm z]

omit [DecidableEq E] in
private theorem W4_smul3 (z : ℂ) (a b c d : E → ℂ) (p : E → E → E → E → A) :
    W4 a b (z • c) d p = z • W4 a b c d p := by
  rw [W4, W4]
  simp_rw [W3_smul2]
  simp only [W, smul_sum, smul_comm z]

omit [DecidableEq E] in
private theorem W4_smul4 (z : ℂ) (a b c d : E → ℂ) (p : E → E → E → E → A) :
    W4 a b c (z • d) p = z • W4 a b c d p := by
  rw [W4, W4]
  simp_rw [W3_smul3]
  simp only [W, smul_sum, smul_comm z]

private theorem J_add_left (x y z : A) : J (x + y) z = J x z + J y z := by
  simp only [J, add_mul, mul_add]; abel

private theorem J_add_right (x y z : A) : J x (y + z) = J x y + J x z := by
  simp only [J, add_mul, mul_add]; abel

private theorem J_smul_left (c : ℂ) (x y : A) : J (c • x) y = c • J x y := by
  simp only [J, smul_mul_assoc, mul_smul_comm, smul_add]

private theorem J_smul_right (c : ℂ) (x y : A) : J x (c • y) = c • J x y := by
  simp only [J, smul_mul_assoc, mul_smul_comm, smul_add]

omit [DecidableEq E] in
theorem eval_raw_add1 (a a' b c d : E → ℂ) :
    (k.eval (a + a') b c d).raw = (k.eval a b c d).raw + (k.eval a' b c d).raw := by
  simp only [Kernels.eval, Jet4.raw, Jet4.m₁₂, Jet4.m₃, Jet4.m₄, Jet4.m₃₄', P2,
    W_add, W2_add1, W3_add1, W3_add3, W4_add1, J_add_left, J_add_right, smul_add]
  abel

omit [DecidableEq E] in
theorem eval_raw_smul1 (z : ℂ) (a b c d : E → ℂ) :
    (k.eval (z • a) b c d).raw = z • (k.eval a b c d).raw := by
  simp only [Kernels.eval, Jet4.raw, Jet4.m₁₂, Jet4.m₃, Jet4.m₄, Jet4.m₃₄', P2,
    W_smul, W2_smul1, W3_smul1, W3_smul3, W4_smul1, J_add_left, J_add_right,
    J_smul_left, J_smul_right, smul_add, smul_comm z]

omit [DecidableEq E] in
theorem eval_raw_add2 (a b b' c d : E → ℂ) :
    (k.eval a (b + b') c d).raw = (k.eval a b c d).raw + (k.eval a b' c d).raw := by
  simp only [Kernels.eval, Jet4.raw, Jet4.m₁₂, Jet4.m₃, Jet4.m₄, Jet4.m₃₄', P2,
    W_add, W2_add1, W2_add2, W3_add2, W3_add3, W4_add2, J_add_left, J_add_right, smul_add]
  abel

omit [DecidableEq E] in
theorem eval_raw_smul2 (z : ℂ) (a b c d : E → ℂ) :
    (k.eval a (z • b) c d).raw = z • (k.eval a b c d).raw := by
  simp only [Kernels.eval, Jet4.raw, Jet4.m₁₂, Jet4.m₃, Jet4.m₄, Jet4.m₃₄', P2,
    W_smul, W2_smul1, W2_smul2, W3_smul2, W3_smul3, W4_smul2, J_add_left, J_add_right,
    J_smul_left, J_smul_right, smul_add, smul_comm z]

omit [DecidableEq E] in
theorem eval_raw_add3 (a b c c' d : E → ℂ) :
    (k.eval a b (c + c') d).raw = (k.eval a b c d).raw + (k.eval a b c' d).raw := by
  simp only [Kernels.eval, Jet4.raw, Jet4.m₁₂, Jet4.m₃, Jet4.m₄, Jet4.m₃₄', P2,
    W_add, W2_add1, W2_add2, W3_add1, W3_add3, W4_add3, J_add_left, J_add_right, smul_add]
  abel

omit [DecidableEq E] in
theorem eval_raw_smul3 (z : ℂ) (a b c d : E → ℂ) :
    (k.eval a b (z • c) d).raw = z • (k.eval a b c d).raw := by
  simp only [Kernels.eval, Jet4.raw, Jet4.m₁₂, Jet4.m₃, Jet4.m₄, Jet4.m₃₄', P2,
    W_smul, W2_smul1, W2_smul2, W3_smul1, W3_smul3, W4_smul3, J_add_left, J_add_right,
    J_smul_left, J_smul_right, smul_add, smul_comm z]

omit [DecidableEq E] in
theorem eval_raw_add4 (a b c d d' : E → ℂ) :
    (k.eval a b c (d + d')).raw = (k.eval a b c d).raw + (k.eval a b c d').raw := by
  simp only [Kernels.eval, Jet4.raw, Jet4.m₁₂, Jet4.m₃, Jet4.m₄, Jet4.m₃₄', P2,
    W_add, W2_add2, W3_add2, W3_add3, W4_add4, J_add_left, J_add_right, smul_add]
  abel

omit [DecidableEq E] in
theorem eval_raw_smul4 (z : ℂ) (a b c d : E → ℂ) :
    (k.eval a b c (z • d)).raw = z • (k.eval a b c d).raw := by
  simp only [Kernels.eval, Jet4.raw, Jet4.m₁₂, Jet4.m₃, Jet4.m₄, Jet4.m₃₄', P2,
    W_smul, W2_smul2, W3_smul2, W3_smul3, W4_smul4, J_add_left, J_add_right,
    J_smul_left, J_smul_right, smul_add, smul_comm z]

end EvalLinearity

/-- Complex 4-linear form `(1/8) * state ev (k.eval (D.d f) (D.d g) (D.d h) (D.d l)).raw`. -/
def evalRawForm (D : Fields V E) (k : Kernels E (Op ι)) (ev : ι → ℝ) : Four V :=
  { toFun := fun f =>
    { toFun := fun g =>
      { toFun := fun h =>
        { toFun := fun l =>
            (1 / 8 : ℂ) * state ev (k.eval (D.d f) (D.d g) (D.d h) (D.d l)).raw
          map_add' := fun l₁ l₂ => by
            simp only [map_add, eval_raw_add4, mul_add]
          map_smul' := fun z l => by
            simp only [map_smul, eval_raw_smul4, RingHom.id_apply, smul_eq_mul]
            ring }
        map_add' := fun h₁ h₂ => by
          ext l
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
            eval_raw_add3, mul_add]
        map_smul' := fun z h => by
          ext l
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
            eval_raw_smul3, RingHom.id_apply, smul_eq_mul]
          ring }
      map_add' := fun g₁ g₂ => by
        ext h l
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          eval_raw_add2, mul_add]
      map_smul' := fun z g => by
        ext h l
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          eval_raw_smul2, RingHom.id_apply, smul_eq_mul]
        ring }
    map_add' := fun f₁ f₂ => by
      ext g h l
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
        eval_raw_add1, mul_add]
    map_smul' := fun z f => by
      ext g h l
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
        eval_raw_smul1, RingHom.id_apply, smul_eq_mul]
      ring }

omit [DecidableEq E] in
theorem evalRawForm_apply (D : Fields V E) (k : Kernels E (Op ι)) (ev : ι → ℝ)
    (f g h l : V → ℂ) :
    evalRawForm D k ev f g h l =
      (1 / 8 : ℂ) * state ev (k.eval (D.d f) (D.d g) (D.d h) (D.d l)).raw := rfl

omit [DecidableEq E] in
theorem eight_mul_evalRawForm (D : Fields V E) (k : Kernels E (Op ι)) (ev : ι → ℝ)
    (f g h l : V → ℂ) :
    8 * evalRawForm D k ev f g h l =
      state ev (k.eval (D.d f) (D.d g) (D.d h) (D.d l)).raw := by
  rw [evalRawForm_apply]
  ring

omit [Fintype E] [DecidableEq E] in
theorem realField_d (D : Fields V E) {f : V → ℂ} (hf : RealField f) : RealField (D.d f) := by
  unfold RealField at *
  rw [← D.d_star, hf]

theorem evalRawForm_eq_fourth {K : Src E → Op ι}
    (hd : ContDiff ℝ ∞ K) (hH : ∀ x, (K x).IsHermitian)
    {ev : ι → ℝ} (hdiag : K 0 = Spectral.diag ev) (D : Fields V E)
    {f g h l : V → ℂ} (hf : RealField f) (hg : RealField g)
    (hh : RealField h) (hl : RealField l) :
    evalRawForm D (qbpKernels K) ev f g h l =
      fourth (fun x => partition K x / (Z ev : ℂ))
        (dirA (D.d f)) (dirB (D.d g)) (dirA (D.d h)) (dirB (D.d l)) 0 := by
  have hg4 := fourth_gibbs hd hH hdiag
    (dirA (D.d f)) (dirB (D.d g)) (dirA (D.d h)) (dirB (D.d l))
  rw [taps_eq_eval hd hH (realField_d D hf) (realField_d D hg)
    (realField_d D hh) (realField_d D hl)] at hg4
  have hdiv :
      fourth (fun x => partition K x / (Z ev : ℂ))
        (dirA (D.d f)) (dirB (D.d g)) (dirA (D.d h)) (dirB (D.d l)) 0 =
      fourth (partition K)
        (dirA (D.d f)) (dirB (D.d g)) (dirA (D.d h)) (dirB (D.d l)) 0 / (Z ev : ℂ) := by
    have hsmul : (fun x => partition K x / (Z ev : ℂ)) =
        (Z ev)⁻¹ • partition K := by
      funext x
      simp only [Pi.smul_apply, Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]
    rw [hsmul, fourth, delta_scale, delta_scale, delta_scale, delta_scale]
    simp only [Pi.smul_apply, fourth, Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]
  rw [hdiv, evalRawForm_apply, ← hg4]
  ring

private theorem linear_four_eq {T₁ T₂ : Four V}
    (he : ∀ f g h l, RealField f → RealField g → RealField h → RealField l →
      T₁ f g h l = T₂ f g h l)
    (f g h l : V → ℂ) : T₁ f g h l = T₂ f g h l := by
  refine extend_real (F := fun f => T₁ f g h l) (H := fun f => T₂ f g h l)
    (fun x y z => by simp [map_add, map_smul])
    (fun x y z => by simp [map_add, map_smul]) ?_ f
  intro f hf
  refine extend_real (F := fun g => T₁ f g h l) (H := fun g => T₂ f g h l)
    (fun x y z => by simp [map_add, map_smul])
    (fun x y z => by simp [map_add, map_smul]) ?_ g
  intro g hg
  refine extend_real (F := fun h => T₁ f g h l) (H := fun h => T₂ f g h l)
    (fun x y z => by simp [map_add, map_smul])
    (fun x y z => by simp [map_add, map_smul]) ?_ h
  intro h hh
  refine extend_real (F := fun l => T₁ f g h l) (H := fun l => T₂ f g h l)
    (fun x y z => by simp [map_add, map_smul])
    (fun x y z => by simp [map_add, map_smul]) ?_ l
  intro l hl
  exact he f g h l hf hg hh hl

theorem evalRawForm_swap13 {K : Src E → Op ι}
    (hd : ContDiff ℝ ∞ K) (hH : ∀ x, (K x).IsHermitian)
    {ev : ι → ℝ} (hdiag : K 0 = Spectral.diag ev) (D : Fields V E)
    (f g h l : V → ℂ) :
    evalRawForm D (qbpKernels K) ev f g h l =
      evalRawForm D (qbpKernels K) ev h g f l := by
  let T := evalRawForm D (qbpKernels K) ev
  let T' : Four V :=
    { toFun := fun f =>
      { toFun := fun g =>
        { toFun := fun h =>
          { toFun := fun l => T h g f l
            map_add' := fun l₁ l₂ => by simp
            map_smul' := fun z l => by simp }
          map_add' := fun h₁ h₂ => by ext l; simp
          map_smul' := fun z h => by ext l; simp }
        map_add' := fun g₁ g₂ => by ext h l; simp
        map_smul' := fun z g => by ext h l; simp }
      map_add' := fun f₁ f₂ => by ext g h l; simp
      map_smul' := fun z f => by ext g h l; simp }
  change T f g h l = T' f g h l
  refine linear_four_eq ?_ f g h l
  intro f g h l hf hg hh hl
  change evalRawForm D (qbpKernels K) ev f g h l = evalRawForm D (qbpKernels K) ev h g f l
  rw [evalRawForm_eq_fourth hd hH hdiag D hf hg hh hl,
    evalRawForm_eq_fourth hd hH hdiag D hh hg hf hl]
  have hp : ContDiff ℝ ∞ (fun x => partition K x / (Z ev : ℂ)) :=
    (smooth_partition hd).div_const _
  exact fourth_swap13 hp _ _ _ _ 0

theorem evalRawForm_swap24 {K : Src E → Op ι}
    (hd : ContDiff ℝ ∞ K) (hH : ∀ x, (K x).IsHermitian)
    {ev : ι → ℝ} (hdiag : K 0 = Spectral.diag ev) (D : Fields V E)
    (f g h l : V → ℂ) :
    evalRawForm D (qbpKernels K) ev f g h l =
      evalRawForm D (qbpKernels K) ev f l h g := by
  let T := evalRawForm D (qbpKernels K) ev
  let T' : Four V :=
    { toFun := fun f =>
      { toFun := fun g =>
        { toFun := fun h =>
          { toFun := fun l => T f l h g
            map_add' := fun l₁ l₂ => by simp
            map_smul' := fun z l => by simp }
          map_add' := fun h₁ h₂ => by ext l; simp
          map_smul' := fun z h => by ext l; simp }
        map_add' := fun g₁ g₂ => by ext h l; simp
        map_smul' := fun z g => by ext h l; simp }
      map_add' := fun f₁ f₂ => by ext g h l; simp
      map_smul' := fun z f => by ext g h l; simp }
  change T f g h l = T' f g h l
  refine linear_four_eq ?_ f g h l
  intro f g h l hf hg hh hl
  change evalRawForm D (qbpKernels K) ev f g h l = evalRawForm D (qbpKernels K) ev f l h g
  rw [evalRawForm_eq_fourth hd hH hdiag D hf hg hh hl,
    evalRawForm_eq_fourth hd hH hdiag D hf hl hh hg]
  have hp : ContDiff ℝ ∞ (fun x => partition K x / (Z ev : ℂ)) :=
    (smooth_partition hd).div_const _
  exact fourth_swap24 hp _ _ _ _ 0

/-- Master bridge from a smooth Hermitian family `K` (diagonalized at `0`), link symmetries
`W_link`, and QBP kernel contacts/currents to the one-sided fourth-order family lower bound.
Directly reusable by both PR #104 (`D = G.fields`) and PR #108 (`D = Weak.fields L γ`). -/
theorem bridge_fourth [Fintype E_phys] [Fintype I] [Nonempty ι]
    {G : Links V E_phys} {D : Fields V E} {R : Form E_phys} {W_link : Config E_phys → ℂ}
    {K : Src E → Op ι} (hd : ContDiff ℝ ∞ K) (hH : ∀ x, (K x).IsHermitian)
    {ev : ι → ℝ} (hdiag : K 0 = Spectral.diag ev)
    (hSym : Symmetries W_link) (h₂ : SecondTaylor W_link R)
    (hR : ∀ x y, R x y = R y x)
    (hEven : ∀ x, partition K (-x) = partition K x)
    (hLink : ∀ f g, RealField f → RealField g → ∀ t : ℝ,
      partition K (t • (dirA (D.d f) + dirB (D.d g))) / (Z ev : ℂ) =
        W_link (planePath G f g t))
    (hAxisA : ∀ f, RealField f → ∀ t : ℝ,
      partition K (t • dirA (D.d f)) = partition K 0)
    (hAxisB : ∀ g, RealField g → ∀ t : ℝ,
      partition K (t • dirB (D.d g)) = partition K 0)
    {w : E → E → ℝ} {M K_cur : ℝ}
    (hw : Schur w M) (hK_nn : 0 ≤ K_cur)
    (hCont : (qbpKernels K).Contacts w)
    (hCur : (qbpKernels K).Currents D (state ev) K_cur)
    (f : I → V → ℂ) :
    -(Kernels.contactCost M K_cur * hs (fun i => D.d (f i))) ≤
      ∑ i, ∑ j, G.paired R (f i) (star (f i)) (star (f j)) (f j) := by
  let F (x : Src E) : ℂ := partition K x / (Z ev : ℂ)
  have hFsmooth : ContDiff ℝ ∞ F := (smooth_partition hd).div_const _
  have hFeven : ∀ x, F (-x) = F x := fun x => by simp only [F, hEven]
  have hF0 : F 0 = 1 := by
    have hZ : partition K 0 = (Z ev : ℂ) := by
      rw [partition, rho, Function.comp_apply, hdiag, trace_diag]
    have hne : (Z ev : ℂ) ≠ 0 := by exact_mod_cast (Z_pos ev).ne'
    simp only [F, hZ, div_self hne]
  have hW1 : W_link 1 = 1 := by
    have h0 := hLink 0 0 (star_zero _) (star_zero _) 0
    simp only [zero_smul, planePath, loop_zero] at h0
    rw [← h0]
    exact hF0
  let T := evalRawForm D (qbpKernels K) ev
  have hMix : MixedTaylor G W_link T := by
    intro u v hu hv
    have hgv : RealField (-v) := by unfold RealField at *; rw [star_neg, hv]
    have hA : ∀ t : ℝ, F (t • dirA (D.d u)) = F 0 := fun t => by simp only [F, hAxisA u hu t]
    have hB : ∀ t : ℝ, F (t • dirB (D.d v)) = F 0 := fun t => by simp only [F, hAxisB v hv t]
    have hlim := mixed_taylor_of_smooth hFsmooth hFeven hA hB
    rw [← evalRawForm_eq_fourth hd hH hdiag D hu hv hu hv] at hlim
    refine hlim.congr' (Eventually.of_forall fun t => ?_)
    have h1 := hLink u v hu hv t
    have h2 := hLink u (-v) hu hgv t
    have hneg : dirB (D.d (-v)) = -dirB (D.d v) := by rw [map_neg, dirB_neg]
    rw [hneg, ← sub_eq_add_neg] at h2
    simp only [diffPlane, hW1, hF0, F] at h1 h2 ⊢
    rw [h1, h2]
  have hpair : ∀ a b c d : V → ℂ, (T a b c d).re = G.paired R a b c d :=
    ward_pair hSym h₂ hMix hR
      (evalRawForm_swap13 hd hH hdiag D)
      (evalRawForm_swap24 hd hH hdiag D)
  have hd_eq : ∀ i j : I,
      8 * G.paired R (f i) (star (f i)) (star (f j)) (f j) =
      reτ (state ev) ((qbpKernels K).pairedJet (fun i => D.d (f i)) i j).raw := by
    intro i j
    rw [← hpair (f i) (star (f i)) (star (f j)) (f j)]
    have h8 := congrArg Complex.re (eight_mul_evalRawForm D (qbpKernels K) ev
      (f i) (star (f i)) (star (f j)) (f j))
    simpa only [T, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      Kernels.pairedJet, D.d_star, reτ, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using h8
  exact Kernels.lower hw (state_one ev) hK_nn hCont (qbpKernels_conjugate hd hH) hCur
    (fun i => ⟨f i, rfl⟩) hd_eq

#print axioms mixed_taylor_of_smooth
#print axioms taps_eq_eval
#print axioms qbpKernels_conjugate
#print axioms evalRawForm_swap13
#print axioms evalRawForm_swap24
#print axioms bridge_fourth

end QBPBridge

end Hubbard.Ward.Bridge
