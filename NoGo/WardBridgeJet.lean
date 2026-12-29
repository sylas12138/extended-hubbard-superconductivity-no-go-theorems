module

public import NoGo.WardSylvester
public import NoGo.WardKernels

@[expose] public section

/-!
# Bridging `TraceJet.taps` to `Kernels.eval` on real directions

For a smooth family `H : X → Op ι` of Hermitian matrices, this module
proves:
1. Real linearity of `δ` and `phi` in direction arguments, and symmetry
   of iterated directional derivatives (`δ v (δ u F) = δ u (δ v F)`).
2. Preservation of Hermiticity under `δ` and `phi`, yielding
   `Kernels.Conjugate` automatically when axes 3,4 match axes 1,2.
3. Exact equality `taps H (lin d₁ a) ... x = (kernelsOf ...).eval ...`
   on real edge fields, respecting the `(c, d, a)` / `(c, d, b)`
   argument order of `k₁₃₄` and `k₂₃₄`.
-/

noncomputable section
namespace Hubbard.Ward.TraceJet

open scoped ContDiff Matrix.Norms.L2Operator
open Spectral Matrix NormedSpace Finset

section LinearSymm
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem delta_zero_dir (F : X → Y) : δ 0 F = 0 := by
  funext x
  simp [δ]

theorem delta_add_dir (u v : X) (F : X → Y) : δ (u + v) F = δ u F + δ v F := by
  funext x
  simp [δ]

theorem delta_sub_dir (u v : X) (F : X → Y) : δ (u - v) F = δ u F - δ v F := by
  funext x
  simp [δ]

theorem delta_neg_dir (u : X) (F : X → Y) : δ (-u) F = -δ u F := by
  funext x
  simp [δ]

theorem delta_smul_dir (r : ℝ) (u : X) (F : X → Y) : δ (r • u) F = r • δ u F := by
  funext x
  simp [δ]

theorem delta_sum_dir {E : Type*} (s : Finset E) (d : E → X) (F : X → Y) (x : X) :
    δ (∑ e ∈ s, d e) F x = ∑ e ∈ s, δ (d e) F x := by
  simp [δ, map_sum]

theorem smooth_finset_sum {E : Type*} (s : Finset E) {F : E → X → Y}
    (h : ∀ e ∈ s, ContDiff ℝ ∞ (F e)) :
    ContDiff ℝ ∞ (fun x => ∑ e ∈ s, F e x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const (c := (0 : Y))
  | @insert e s he ih =>
    have h1 : ContDiff ℝ ∞ (F e) := h e (mem_insert_self e s)
    have h2 : ContDiff ℝ ∞ (fun x => ∑ e' ∈ s, F e' x) :=
      ih fun e' he' => h e' (mem_insert_of_mem he')
    simpa only [Finset.sum_insert he] using h1.add h2

theorem delta_scale_fun (u : X) (r : ℝ) (F : X → Y) (x : X) :
    δ u (fun y => r • F y) x = r • δ u F x :=
  congrFun (delta_scale u r F) x

theorem delta_sum_fun {E : Type*} (s : Finset E) (u : X) {F : E → X → Y}
    (h : ∀ e ∈ s, ContDiff ℝ ∞ (F e)) (x : X) :
    δ u (fun y => ∑ e ∈ s, F e y) x = ∑ e ∈ s, δ u (F e) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [delta_const]
  | @insert e s he ih =>
    have h1 : ContDiff ℝ ∞ (F e) := h e (mem_insert_self e s)
    have h2 : ContDiff ℝ ∞ (fun y => ∑ e' ∈ s, F e' y) :=
      smooth_finset_sum s fun e' he' => h e' (mem_insert_of_mem he')
    have hfun : (fun y => ∑ e' ∈ insert e s, F e' y) = F e + fun y => ∑ e' ∈ s, F e' y :=
      funext fun y => Finset.sum_insert he
    rw [hfun, delta_add u h1 h2, Pi.add_apply, Finset.sum_insert he,
      ih fun e' he' => h e' (mem_insert_of_mem he')]

theorem delta_fderiv_apply {F : X → Y} (h : ContDiff ℝ ∞ F) (u v x : X) :
    δ v (δ u F) x = fderiv ℝ (fderiv ℝ F) x v u := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (h.contDiffAt.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hcomp := (ContinuousLinearMap.apply ℝ Y u).hasFDerivAt.comp x hd.hasFDerivAt
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ Y u) ∘ fderiv ℝ F) x v = _
  rw [hcomp.fderiv]
  rfl

theorem delta_comm {F : X → Y} (h : ContDiff ℝ ∞ F) (u v : X) :
    δ v (δ u F) = δ u (δ v F) := by
  funext x
  rw [delta_fderiv_apply h u v x, delta_fderiv_apply h v u x]
  exact (h.contDiffAt.isSymmSndFDerivAt (by simp)) v u

theorem fourth_swap12 {F : X → ℂ} (h : ContDiff ℝ ∞ F) (u v w t x : X) :
    fourth F v u w t x = fourth F u v w t x := by
  simp only [fourth, delta_comm h u v]

theorem fourth_swap23 {F : X → ℂ} (h : ContDiff ℝ ∞ F) (u v w t x : X) :
    fourth F u w v t x = fourth F u v w t x := by
  simp only [fourth, delta_comm (smooth h u) v w]

theorem fourth_swap34 {F : X → ℂ} (h : ContDiff ℝ ∞ F) (u v w t x : X) :
    fourth F u v t w x = fourth F u v w t x := by
  simp only [fourth, delta_comm (smooth (smooth h u) v) w t]

theorem fourth_swap13 {F : X → ℂ} (h : ContDiff ℝ ∞ F) (u v w t x : X) :
    fourth F w v u t x = fourth F u v w t x := by
  rw [fourth_swap12 h, fourth_swap23 h, fourth_swap12 h]

theorem fourth_swap24 {F : X → ℂ} (h : ContDiff ℝ ∞ F) (u v w t x : X) :
    fourth F u t w v x = fourth F u v w t x := by
  rw [fourth_swap23 h, fourth_swap34 h, fourth_swap23 h]

theorem fourth_add1 {F : X → ℂ} (h : ContDiff ℝ ∞ F) (u₁ u₂ v w t x : X) :
    fourth F (u₁ + u₂) v w t x = fourth F u₁ v w t x + fourth F u₂ v w t x := by
  simp only [fourth, delta_add_dir,
    delta_add v (smooth h u₁) (smooth h u₂),
    delta_add w (smooth (smooth h u₁) v) (smooth (smooth h u₂) v),
    delta_add t (smooth (smooth (smooth h u₁) v) w) (smooth (smooth (smooth h u₂) v) w),
    Pi.add_apply]

theorem fourth_smul1 {F : X → ℂ} (r : ℝ) (u v w t x : X) :
    fourth F (r • u) v w t x = r • fourth F u v w t x := by
  simp only [fourth, delta_smul_dir, delta_scale, Pi.smul_apply]

theorem fourth_add2 {F : X → ℂ} (h : ContDiff ℝ ∞ F) (u v₁ v₂ w t x : X) :
    fourth F u (v₁ + v₂) w t x = fourth F u v₁ w t x + fourth F u v₂ w t x := by
  rw [← fourth_swap12 h u (v₁ + v₂), fourth_add1 h,
    fourth_swap12 h u v₁, fourth_swap12 h u v₂]

theorem fourth_smul2 {F : X → ℂ} (h : ContDiff ℝ ∞ F) (r : ℝ) (u v w t x : X) :
    fourth F u (r • v) w t x = r • fourth F u v w t x := by
  rw [← fourth_swap12 h u (r • v), fourth_smul1, fourth_swap12 h u v]

theorem fourth_add3 {F : X → ℂ} (h : ContDiff ℝ ∞ F) (u v w₁ w₂ t x : X) :
    fourth F u v (w₁ + w₂) t x = fourth F u v w₁ t x + fourth F u v w₂ t x := by
  rw [← fourth_swap13 h u v (w₁ + w₂), fourth_add1 h,
    fourth_swap13 h u v w₁, fourth_swap13 h u v w₂]

theorem fourth_smul3 {F : X → ℂ} (h : ContDiff ℝ ∞ F) (r : ℝ) (u v w t x : X) :
    fourth F u v (r • w) t x = r • fourth F u v w t x := by
  rw [← fourth_swap13 h u v (r • w), fourth_smul1, fourth_swap13 h u v w]

theorem fourth_add4 {F : X → ℂ} (u v w t₁ t₂ x : X) :
    fourth F u v w (t₁ + t₂) x = fourth F u v w t₁ x + fourth F u v w t₂ x := by
  simp only [fourth, delta_add_dir, Pi.add_apply]

theorem fourth_smul4 {F : X → ℂ} (r : ℝ) (u v w t x : X) :
    fourth F u v w (r • t) x = r • fourth F u v w t x := by
  simp only [fourth, delta_smul_dir, Pi.smul_apply]

end LinearSymm

section HermitianPhi
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def starCLM : Op ι →L[ℝ] Op ι :=
  ({ toFun := star
     map_add' := star_add
     map_smul' := fun r A => by simp } : Op ι →ₗ[ℝ] Op ι).toContinuousLinearMap

theorem starCLM_apply (A : Op ι) : starCLM A = star A := rfl

theorem delta_star {F : X → Op ι} (h : ContDiff ℝ ∞ F) (u x : X) :
    δ u (fun y => star (F y)) x = star (δ u F x) := by
  have hcomp := (starCLM (ι := ι)).hasFDerivAt.comp x (h.differentiable (by simp) x).hasFDerivAt
  change fderiv ℝ (starCLM ∘ F) x u = starCLM (fderiv ℝ F x u)
  rw [hcomp.fderiv]
  rfl

theorem isHermitian_delta {F : X → Op ι} (h : ContDiff ℝ ∞ F)
    (hF : ∀ x, (F x).IsHermitian) (u x : X) :
    (δ u F x).IsHermitian := by
  rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, ← delta_star h u x]
  have heq : (fun y => star (F y)) = F := funext fun y => by
    rw [Matrix.star_eq_conjTranspose, (hF y).eq]
  rw [heq]

theorem isHermitian_rho {H : X → Op ι} (hH : ∀ x, (H x).IsHermitian) (x : X) :
    (rho H x).IsHermitian := by
  rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, rho, Function.comp_apply,
    star_exp, Matrix.star_eq_conjTranspose, (hH x).eq]

theorem isHermitian_phi {H : X → Op ι} (hd : ContDiff ℝ ∞ H)
    (hH : ∀ x, (H x).IsHermitian) (u x : X) :
    (phi H u x).IsHermitian := by
  rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
  apply (syl_inv (hH x)).injective
  change syl (rho H x) (star (phi H u x)) = syl (rho H x) (phi H u x)
  have hρ : star (rho H x) = rho H x := by
    rw [Matrix.star_eq_conjTranspose, (isHermitian_rho hH x).eq]
  have hlaw := law hH u x
  have hstar : syl (rho H x) (star (phi H u x)) = star (syl (rho H x) (phi H u x)) := by
    simp only [syl_apply, J, star_add, star_mul, hρ]
    abel
  have hdρ : star (δ u (rho H) x) = δ u (rho H) x := by
    rw [Matrix.star_eq_conjTranspose,
      (isHermitian_delta (smooth_rho hd) (isHermitian_rho hH) u x).eq]
  rw [hstar, syl_apply, ← hlaw, star_add, hdρ]

theorem phi_add (H : X → Op ι) (u v : X) : phi H (u + v) = phi H u + phi H v := by
  funext x
  simp only [phi, delta_add_dir, Pi.add_apply, ← map_add]
  congr 1
  abel

theorem phi_smul (H : X → Op ι) (r : ℝ) (u : X) : phi H (r • u) = r • phi H u := by
  funext x
  simp only [phi, delta_smul_dir, Pi.smul_apply, ← smul_add, map_smul]

theorem phi_zero (H : X → Op ι) : phi H 0 = 0 := by
  funext x
  simp [phi, delta_zero_dir]

theorem phi_sum {E : Type*} (s : Finset E) (H : X → Op ι) (d : E → X) :
    phi H (∑ e ∈ s, d e) = fun x => ∑ e ∈ s, phi H (d e) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phi_zero]; rfl
  | @insert e s he ih =>
    funext x
    simp only [Finset.sum_insert he, phi_add, ih, Pi.add_apply]

end HermitianPhi

section KernelsBridge
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ι E : Type} [Fintype ι] [DecidableEq ι] [Fintype E]

def lin (d : E → X) (a : E → ℝ) : X := ∑ e, a e • d e

def ofReal (a : E → ℝ) : E → ℂ := fun e => (a e : ℂ)

/-- Real-direction kernels extracted from `phi H` and its iterated
Fréchet derivatives at base point `x`. Note the `(e₃, e₄, e₁)` and
`(e₃, e₄, e₂)` argument order in `k₁₃₄` and `k₂₃₄` matching `Kernels.eval`. -/
def kernelsOf (H : X → Op ι) (d₁ d₂ d₃ d₄ : E → X) (x : X) : Kernels E (Op ι) where
  x₁ := fun e₁ => phi H (d₁ e₁) x
  x₂ := fun e₂ => phi H (d₂ e₂) x
  x₃ := fun e₃ => phi H (d₃ e₃) x
  x₄ := fun e₄ => phi H (d₄ e₄) x
  k₁₂ := fun e₁ e₂ => δ (d₂ e₂) (phi H (d₁ e₁)) x
  k₁₃ := fun e₁ e₃ => δ (d₃ e₃) (phi H (d₁ e₁)) x
  k₁₄ := fun e₁ e₄ => δ (d₄ e₄) (phi H (d₁ e₁)) x
  k₂₃ := fun e₂ e₃ => δ (d₃ e₃) (phi H (d₂ e₂)) x
  k₂₄ := fun e₂ e₄ => δ (d₄ e₄) (phi H (d₂ e₂)) x
  k₃₄ := fun e₃ e₄ => δ (d₄ e₄) (phi H (d₃ e₃)) x
  k₁₂₃ := fun e₁ e₂ e₃ => δ (d₃ e₃) (δ (d₂ e₂) (phi H (d₁ e₁))) x
  k₁₂₄ := fun e₁ e₂ e₄ => δ (d₄ e₄) (δ (d₂ e₂) (phi H (d₁ e₁))) x
  k₁₃₄ := fun e₃ e₄ e₁ => δ (d₄ e₄) (δ (d₃ e₃) (phi H (d₁ e₁))) x
  k₂₃₄ := fun e₃ e₄ e₂ => δ (d₄ e₄) (δ (d₃ e₃) (phi H (d₂ e₂))) x
  k₁₂₃₄ := fun e₁ e₂ e₃ e₄ => δ (d₄ e₄) (δ (d₃ e₃) (δ (d₂ e₂) (phi H (d₁ e₁)))) x

omit [Fintype ι] [DecidableEq ι] [Fintype E] in
private theorem real_smul_op (r : ℝ) (M : Op ι) : (r : ℂ) • M = r • M := rfl

private theorem phi_lin (H : X → Op ι) (d : E → X) (a : E → ℝ) :
    phi H (lin d a) = fun x => ∑ e, a e • phi H (d e) x := by
  unfold lin
  rw [phi_sum]
  funext x
  refine sum_congr rfl fun e _ => ?_
  rw [phi_smul, Pi.smul_apply]

private theorem eval_W (H : X → Op ι) (d : E → X) (a : E → ℝ) (x : X) :
    phi H (lin d a) x = W (ofReal a) (fun e => phi H (d e) x) := by
  rw [phi_lin]
  simp only [W, ofReal, real_smul_op]

private theorem eval_W2 {H : X → Op ι} (hd : ContDiff ℝ ∞ H)
    (hH : ∀ x, (H x).IsHermitian) (d₁ d₂ : E → X) (a b : E → ℝ) (x : X) :
    δ (lin d₂ b) (phi H (lin d₁ a)) x =
      W2 (ofReal a) (ofReal b) (fun e₁ e₂ => δ (d₂ e₂) (phi H (d₁ e₁)) x) := by
  rw [phi_lin, delta_sum_fun univ (lin d₂ b)
    (fun e _ => (smooth_phi hd hH (d₁ e)).const_smul (a e)) x]
  simp only [W2, W, ofReal, real_smul_op, delta_scale_fun, lin,
    delta_sum_dir, delta_smul_dir, Pi.smul_apply]

private theorem eval_W3 {H : X → Op ι} (hd : ContDiff ℝ ∞ H)
    (hH : ∀ x, (H x).IsHermitian) (d₁ d₂ d₃ : E → X) (a b c : E → ℝ) (x : X) :
    δ (lin d₃ c) (δ (lin d₂ b) (phi H (lin d₁ a))) x =
      W3 (ofReal a) (ofReal b) (ofReal c)
        (fun e₁ e₂ e₃ => δ (d₃ e₃) (δ (d₂ e₂) (phi H (d₁ e₁))) x) := by
  have hinner : δ (lin d₂ b) (phi H (lin d₁ a)) =
      fun y => ∑ e₁, a e₁ • (∑ e₂, b e₂ • δ (d₂ e₂) (phi H (d₁ e₁)) y) := by
    funext y
    rw [eval_W2 hd hH]
    simp only [W2, W, ofReal, real_smul_op]
  rw [hinner, delta_sum_fun univ (lin d₃ c) (fun e₁ _ =>
    (smooth_finset_sum univ fun e₂ _ =>
      (smooth (smooth_phi hd hH (d₁ e₁)) (d₂ e₂)).const_smul (b e₂)).const_smul (a e₁)) x]
  simp only [W3, W2, W, ofReal, real_smul_op]
  refine sum_congr rfl fun e₁ _ => ?_
  rw [delta_scale_fun, delta_sum_fun univ (lin d₃ c)
    (fun e₂ _ => (smooth (smooth_phi hd hH (d₁ e₁)) (d₂ e₂)).const_smul (b e₂)) x]
  congr 1
  refine sum_congr rfl fun e₂ _ => ?_
  rw [delta_scale_fun, lin, delta_sum_dir]
  congr 1
  refine sum_congr rfl fun e₃ _ => ?_
  rw [delta_smul_dir, Pi.smul_apply]

private theorem eval_W3_rot {H : X → Op ι} (hd : ContDiff ℝ ∞ H)
    (hH : ∀ x, (H x).IsHermitian) (d₁ d₃ d₄ : E → X) (a c s : E → ℝ) (x : X) :
    δ (lin d₄ s) (δ (lin d₃ c) (phi H (lin d₁ a))) x =
      W3 (ofReal c) (ofReal s) (ofReal a)
        (fun e₃ e₄ e₁ => δ (d₄ e₄) (δ (d₃ e₃) (phi H (d₁ e₁))) x) := by
  rw [eval_W3 hd hH d₁ d₃ d₄ a c s x]
  simp only [W3, W2, W, Finset.smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e₃ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e₄ _ => ?_
  refine sum_congr rfl fun e₁ _ => ?_
  rw [smul_comm (ofReal a e₁), smul_comm (ofReal a e₁)]

private theorem eval_W4 {H : X → Op ι} (hd : ContDiff ℝ ∞ H)
    (hH : ∀ x, (H x).IsHermitian) (d₁ d₂ d₃ d₄ : E → X) (a b c s : E → ℝ) (x : X) :
    δ (lin d₄ s) (δ (lin d₃ c) (δ (lin d₂ b) (phi H (lin d₁ a)))) x =
      W4 (ofReal a) (ofReal b) (ofReal c) (ofReal s)
        (fun e₁ e₂ e₃ e₄ => δ (d₄ e₄) (δ (d₃ e₃) (δ (d₂ e₂) (phi H (d₁ e₁)))) x) := by
  have hinner : δ (lin d₃ c) (δ (lin d₂ b) (phi H (lin d₁ a))) =
      fun y => ∑ e₁, a e₁ • (∑ e₂, b e₂ • (∑ e₃, c e₃ •
        δ (d₃ e₃) (δ (d₂ e₂) (phi H (d₁ e₁))) y)) := by
    funext y
    rw [eval_W3 hd hH]
    simp only [W3, W2, W, ofReal, real_smul_op]
  have hs3 (e₁ e₂ : E) : ContDiff ℝ ∞ (fun y =>
      ∑ e₃, c e₃ • δ (d₃ e₃) (δ (d₂ e₂) (phi H (d₁ e₁))) y) :=
    smooth_finset_sum univ fun e₃ _ =>
      (smooth (smooth (smooth_phi hd hH (d₁ e₁)) (d₂ e₂)) (d₃ e₃)).const_smul (c e₃)
  have hs2 (e₁ : E) : ContDiff ℝ ∞ (fun y =>
      ∑ e₂, b e₂ • (∑ e₃, c e₃ • δ (d₃ e₃) (δ (d₂ e₂) (phi H (d₁ e₁))) y)) :=
    smooth_finset_sum univ fun e₂ _ => (hs3 e₁ e₂).const_smul (b e₂)
  rw [hinner, delta_sum_fun univ (lin d₄ s) (fun e₁ _ => (hs2 e₁).const_smul (a e₁)) x]
  simp only [W4, W3, W2, W, ofReal, real_smul_op]
  refine sum_congr rfl fun e₁ _ => ?_
  rw [delta_scale_fun,
    delta_sum_fun univ (lin d₄ s) (fun e₂ _ => (hs3 e₁ e₂).const_smul (b e₂)) x]
  congr 1
  refine sum_congr rfl fun e₂ _ => ?_
  rw [delta_scale_fun,
    delta_sum_fun univ (lin d₄ s)
      (fun e₃ _ => (smooth (smooth (smooth_phi hd hH (d₁ e₁)) (d₂ e₂)) (d₃ e₃)).const_smul (c e₃)) x]
  congr 1
  refine sum_congr rfl fun e₃ _ => ?_
  rw [delta_scale_fun, lin, delta_sum_dir]
  congr 1
  refine sum_congr rfl fun e₄ _ => ?_
  rw [delta_smul_dir, Pi.smul_apply]

/-- Exact equality between the Fréchet trace jet `taps` and `Kernels.eval`
on all real edge directions. -/
theorem taps_eq_eval {H : X → Op ι} (hd : ContDiff ℝ ∞ H)
    (hH : ∀ x, (H x).IsHermitian) (d₁ d₂ d₃ d₄ : E → X) (a b c s : E → ℝ) (x : X) :
    taps H (lin d₁ a) (lin d₂ b) (lin d₃ c) (lin d₄ s) x =
      (kernelsOf H d₁ d₂ d₃ d₄ x).eval (ofReal a) (ofReal b) (ofReal c) (ofReal s) := by
  simp only [taps, samples, Kernels.eval, kernelsOf]
  congr 1
  · exact eval_W H d₁ a x
  · exact eval_W H d₂ b x
  · exact eval_W H d₃ c x
  · exact eval_W H d₄ s x
  · exact eval_W2 hd hH d₁ d₂ a b x
  · exact eval_W2 hd hH d₁ d₃ a c x
  · exact eval_W2 hd hH d₁ d₄ a s x
  · exact eval_W2 hd hH d₂ d₃ b c x
  · exact eval_W2 hd hH d₂ d₄ b s x
  · exact eval_W2 hd hH d₃ d₄ c s x
  · exact eval_W3 hd hH d₁ d₂ d₃ a b c x
  · exact eval_W3 hd hH d₁ d₂ d₄ a b s x
  · exact eval_W3_rot hd hH d₁ d₃ d₄ a c s x
  · exact eval_W3_rot hd hH d₂ d₃ d₄ b c s x
  · exact eval_W4 hd hH d₁ d₂ d₃ d₄ a b c s x

omit [Fintype E] in
/-- Automatic conjugation pairing when slots (3,4) reuse the real axes (1,2),
because `phi` and its real derivatives are Hermitian. -/
theorem kernelsOf_conjugate {H : X → Op ι} (hd : ContDiff ℝ ∞ H)
    (hH : ∀ x, (H x).IsHermitian) (d₁ d₂ : E → X) (x : X) :
    (kernelsOf H d₁ d₂ d₁ d₂ x).Conjugate where
  x₃ := by
    funext e
    change phi H (d₁ e) x = star (phi H (d₁ e) x)
    rw [Matrix.star_eq_conjTranspose, (isHermitian_phi hd hH (d₁ e) x).eq]
  x₄ := by
    funext e
    change phi H (d₂ e) x = star (phi H (d₂ e) x)
    rw [Matrix.star_eq_conjTranspose, (isHermitian_phi hd hH (d₂ e) x).eq]
  k₃₄ := by
    funext e₁ e₂
    change δ (d₂ e₂) (phi H (d₁ e₁)) x = star (δ (d₂ e₂) (phi H (d₁ e₁)) x)
    rw [Matrix.star_eq_conjTranspose,
      (isHermitian_delta (smooth_phi hd hH (d₁ e₁)) (isHermitian_phi hd hH (d₁ e₁))
        (d₂ e₂) x).eq]

omit [Fintype E] in
theorem kernelsOf_x₁_diag {H : X → Op ι} (hd : ContDiff ℝ ∞ H)
    (hH : ∀ x, (H x).IsHermitian) {k : ι → ℝ} {x : X} (h : H x = Spectral.diag k)
    (d₁ d₂ d₃ d₄ : E → X) (e : E) :
    (kernelsOf H d₁ d₂ d₃ d₄ x).x₁ e = dress k (δ (d₁ e) H x) :=
  phi_diag hd hH h (d₁ e)

omit [Fintype E] in
theorem kernelsOf_x₂_diag {H : X → Op ι} (hd : ContDiff ℝ ∞ H)
    (hH : ∀ x, (H x).IsHermitian) {k : ι → ℝ} {x : X} (h : H x = Spectral.diag k)
    (d₁ d₂ d₃ d₄ : E → X) (e : E) :
    (kernelsOf H d₁ d₂ d₃ d₄ x).x₂ e = dress k (δ (d₂ e) H x) :=
  phi_diag hd hH h (d₂ e)

theorem fourth_gibbs_eval {H : X → Op ι} (hd : ContDiff ℝ ∞ H)
    (hH : ∀ x, (H x).IsHermitian) {k : ι → ℝ} {x : X} (h : H x = Spectral.diag k)
    (d₁ d₂ d₃ d₄ : E → X) (a b c s : E → ℝ) :
    8 * fourth (partition H) (lin d₁ a) (lin d₂ b) (lin d₃ c) (lin d₄ s) x / (Z k : ℂ) =
      state k ((kernelsOf H d₁ d₂ d₃ d₄ x).eval
        (ofReal a) (ofReal b) (ofReal c) (ofReal s)).raw := by
  rw [fourth_gibbs hd hH h, taps_eq_eval hd hH]

#print axioms delta_comm
#print axioms isHermitian_phi
#print axioms taps_eq_eval
#print axioms kernelsOf_conjugate
#print axioms fourth_gibbs_eval

end KernelsBridge
end Hubbard.Ward.TraceJet
