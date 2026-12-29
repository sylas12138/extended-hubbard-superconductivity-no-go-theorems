module
public import NoGo.Compressibility
public import NoGo.LocalityGraded
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section
namespace Hubbard.Ward.Compressibility
open Matrix Finset Hubbard.Ward.Spectral Hubbard.Ward.Locality MeasureTheory NormedSpace
local notation "Op" => Hubbard.Ward.Spectral.Op
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Normalization chosen directly from the Mathlib Gaussian Fourier formula. -/
def gaussianNorm : ℂ :=
  ((Real.pi : ℂ) / (1/4:ℂ))^(1/2:ℂ)

theorem gaussianNorm_ne_zero : gaussianNorm ≠ 0 := by
  unfold gaussianNorm
  apply Complex.cpow_ne_zero_iff.mpr
  left
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num)

def kernelConst : ℂ := gaussianNorm⁻¹ * (Real.exp (1/64):ℂ)

/-- Time-space kernel, for the dimensionless generator -βH. -/
def kernel (t : ℝ) : ℂ :=
  kernelConst * (Complex.exp (Complex.I * (1/8:ℂ) * t) *
    Complex.exp (-(1/4:ℂ)*(t:ℂ)^2))

/-- Exact integral representation of the modular spectral multiplier. -/
theorem gauss_fourier (s : ℝ) :
    ∫ t : ℝ, kernel t * Complex.exp (Complex.I * s * t) = (gauss s : ℂ) := by
  have hpoint (t : ℝ) :
      kernel t * Complex.exp (Complex.I * s * t) =
        kernelConst * (Complex.exp (Complex.I * ((s:ℂ) + 1/8) * t) *
          Complex.exp (-(1/4:ℂ)*(t:ℂ)^2)) := by
    rw [kernel]
    have hphase : Complex.exp (Complex.I * (1/8:ℂ) * t) *
        Complex.exp (Complex.I * s * t) =
        Complex.exp (Complex.I * ((s:ℂ)+1/8)*t) := by rw [← Complex.exp_add]; congr 1; ring
    rw [← hphase]
    ring
  simp_rw [hpoint]
  rw [integral_const_mul,fourierIntegral_gaussian (b := (1/4:ℂ)) (by norm_num)]
  have hexp : Complex.exp (-((s:ℂ)+1/8)^2/(4*(1/4:ℂ))) =
      (Real.exp (-(s+1/8)^2):ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hexp,← gaussianNorm,kernelConst]
  calc
    _ = (Real.exp (1/64):ℂ) * (gaussianNorm⁻¹ * gaussianNorm) *
        (Real.exp (-(s+1/8)^2):ℂ) := by ring
    _ = (Real.exp (1/64):ℂ) * (Real.exp (-(s+1/8)^2):ℂ) := by
      rw [inv_mul_cancel₀ gaussianNorm_ne_zero,mul_one]
    _ = _ := by
      rw [← Complex.ofReal_mul,← Real.exp_add,gauss]
      congr 2
      ring

theorem kernel_norm (t : ℝ) :
    ‖kernel t‖ = ‖kernelConst‖ * Real.exp (-(1/4)*t^2) := by
  rw [kernel,norm_mul,norm_mul,Complex.norm_exp,Complex.norm_exp]
  have h₁ : (Complex.I*(1/8:ℂ)*t).re = 0 := by
    simp [Complex.mul_re,Complex.mul_im]
  have h₂ : (-(1/4:ℂ)*(t:ℂ)^2).re = -(1/4)*t^2 := by
    have hcast : -(1/4:ℂ)*(t:ℂ)^2 = ((-(1/4:ℝ)*t^2:ℝ):ℂ) := by push_cast; ring
    rw [hcast,Complex.ofReal_re]
  rw [h₁,h₂,Real.exp_zero,one_mul]

theorem kernel_continuous : Continuous kernel := by
  unfold kernel
  fun_prop

/-- Completing the square yields a finite exponential time moment for every
finite inverse temperature and LR velocity. -/
theorem gaussian_exponential_bound (v t : ℝ) :
    -(1/4)*t^2 + v*|t| ≤ -(1/8)*t^2 + 2*v^2 := by
  have h := sq_nonneg (|t|-4*v)
  rw [sub_sq,sq_abs] at h
  nlinarith

theorem kernel_moment_integrable (v : ℝ) :
    Integrable (fun t : ℝ => ‖kernel t‖ * Real.exp (v*|t|)) := by
  have hG : Integrable (fun t : ℝ => Real.exp (-(1/8:ℝ)*t^2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hD := hG.const_mul (‖kernelConst‖ * Real.exp (2*v^2))
  refine hD.mono' (kernel_continuous.norm.mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity),kernel_norm,mul_assoc,← Real.exp_add]
  calc
    _ ≤ ‖kernelConst‖ * Real.exp (-(1/8)*t^2+2*v^2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (gaussian_exponential_bound v t)) (norm_nonneg _)
    _ = _ := by rw [Real.exp_add]; ring

theorem kernel_norm_integrable : Integrable (fun t : ℝ => ‖kernel t‖) := by
  simpa using kernel_moment_integrable 0

/-- The integral filter of any real-time Hermitian generator is well defined. -/
def timeFilt (H a : Op ι) : Op ι := ∫ t : ℝ, kernel t • heis H t a

theorem timeFilt_integrable {H : Op ι} (hH : H.IsHermitian) (a : Op ι) :
    Integrable (fun t : ℝ => kernel t • heis H t a) := by
  refine (kernel_norm_integrable.mul_const ‖a‖).mono' (by exact
    (kernel_continuous.smul (heis_continuous H a)).aestronglyMeasurable)
    (ae_of_all _ fun t => ?_)
  rw [norm_smul,heis_norm hH]

theorem timeFilt_norm_le {H : Op ι} (hH : H.IsHermitian) (a : Op ι) :
    ‖timeFilt H a‖ ≤ (∫ t : ℝ, ‖kernel t‖) * ‖a‖ := by
  unfold timeFilt
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_smul,heis_norm hH,integral_mul_const]
  exact le_rfl

/-- Evaluation at a matrix entry is continuous also in the operator norm. -/
def entryCLM (i j : ι) : Op ι →L[ℂ] ℂ :=
  ({toFun := fun A => A i j, map_add' := fun _ _ => rfl,
    map_smul' := fun _ _ => rfl} : Op ι →ₗ[ℂ] ℂ).toContinuousLinearMap

theorem spectral_neg_diag_herm (k : ι → ℝ) : (-Hubbard.Ward.Spectral.diag k).IsHermitian := by
  have h : (Hubbard.Ward.Spectral.diag k).IsHermitian := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp only [Hubbard.Ward.Spectral.diag,Matrix.conjTranspose_apply,Matrix.diagonal_apply_eq,Complex.star_def,Complex.conj_ofReal]
    · simp [Hubbard.Ward.Spectral.diag,Matrix.conjTranspose_apply,hij,Ne.symm hij]
  exact h.neg

theorem heis_neg_diag (k : ι → ℝ) (a : Op ι) (t : ℝ) (i j : ι) :
    heis (-(Hubbard.Ward.Spectral.diag k)) t a i j =
      Complex.exp (Complex.I * ((k j:ℂ)-(k i:ℂ)) * t) * a i j := by
  have h₁ : t • (Complex.I • (-(Hubbard.Ward.Spectral.diag k))) =
      diagonal (fun r => (-Complex.I*(t:ℂ)*(k r:ℂ))) := by
    ext r s
    by_cases h : r=s
    · subst s; simp [Hubbard.Ward.Spectral.diag,Complex.real_smul]; ring
    · simp [Hubbard.Ward.Spectral.diag,h]
  have h₂ : -(t • (Complex.I • (-(Hubbard.Ward.Spectral.diag k)))) =
      diagonal (fun r => Complex.I*(t:ℂ)*(k r:ℂ)) := by
    rw [h₁]
    ext r s
    by_cases h : r=s
    · subst s; simp <;> ring
    · simp [h]
  have hexp1 : exp (t • (Complex.I • (-(Hubbard.Ward.Spectral.diag k)))) =
      diagonal (fun r => Complex.exp (-Complex.I*(t:ℂ)*(k r:ℂ))) := by
    let +nondep : NormedAlgebra ℚ (Op ι) := NormedAlgebra.restrictScalars ℚ ℝ (Op ι)
    rw [h₁,Matrix.exp_diagonal]
    ext r s
    by_cases h : r=s <;> simp [Pi.exp_def,← Complex.exp_eq_exp_ℂ,h]
  have hexp2 : exp (-(t • (Complex.I • (-(Hubbard.Ward.Spectral.diag k))))) =
      diagonal (fun r => Complex.exp (Complex.I*(t:ℂ)*(k r:ℂ))) := by
    let +nondep : NormedAlgebra ℚ (Op ι) := NormedAlgebra.restrictScalars ℚ ℝ (Op ι)
    rw [h₂,Matrix.exp_diagonal]
    ext r s
    by_cases h : r=s <;> simp [Pi.exp_def,← Complex.exp_eq_exp_ℂ,h]
  rw [heis,hexp1,hexp2,Matrix.mul_diagonal,Matrix.diagonal_mul]
  have hs : Complex.exp (-Complex.I*(t:ℂ)*(k i:ℂ)) *
      Complex.exp (Complex.I*(t:ℂ)*(k j:ℂ)) =
      Complex.exp (Complex.I*((k j:ℂ)-(k i:ℂ))*t) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [← hs]
  ring

theorem timeFilt_eq_filt (k : ι → ℝ) (a : Op ι) :
    timeFilt (-(Hubbard.Ward.Spectral.diag k)) a = filt k a := by
  ext i j
  change entryCLM i j (∫ t : ℝ, kernel t • heis (-(Hubbard.Ward.Spectral.diag k)) t a) = _
  rw [← ContinuousLinearMap.integral_comp_comm _ (timeFilt_integrable (spectral_neg_diag_herm k) a)]
  change (∫ t : ℝ, (kernel t • heis (-(Hubbard.Ward.Spectral.diag k)) t a) i j) = _
  simp only [Matrix.smul_apply,smul_eq_mul,heis_neg_diag]
  have h (t : ℝ) : kernel t * (Complex.exp (Complex.I * ((k j:ℂ)-(k i:ℂ)) * t) * a i j) =
      (kernel t * Complex.exp (Complex.I * (↑(k j-k i):ℂ) * t)) * a i j := by
    push_cast
    ring
  simp_rw [h,integral_mul_const,gauss_fourier,filt,Matrix.of_apply]


/-- Anticommutation with a fixed operator is a continuous linear map in
finite dimension, so it passes through the Bochner integral exactly. -/
def acmtCLM (B : Op ι) : Op ι →L[ℂ] Op ι :=
  ({toFun := fun A => Acmt A B,
    map_add' := by intro X Y; simp only [Acmt,add_mul,mul_add]; abel,
    map_smul' := by intro c A; simp [Acmt,smul_mul_assoc,mul_smul_comm,smul_add]} :
      Op ι →ₗ[ℂ] Op ι).toContinuousLinearMap

def kernelMoment (v : ℝ) : ℝ := ∫ t : ℝ, ‖kernel t‖ * Real.exp (v*|t|)

theorem kernelMoment_nonneg (v : ℝ) : 0 ≤ kernelMoment v :=
  integral_nonneg fun _ => by positivity

theorem timeFilt_antico_bound {H : Op ι} (hH : H.IsHermitian) (a B : Op ι)
    {C v : ℝ} (h : ∀ t : ℝ, ‖Acmt (heis H t a) B‖ ≤ C*Real.exp (v*|t|)) :
    ‖Acmt (timeFilt H a) B‖ ≤ C * kernelMoment v := by
  let F := acmtCLM B
  have hF : ∀ A : Op ι, F A = Acmt A B := fun _ => rfl
  change ‖F (∫ t : ℝ, kernel t • heis H t a)‖ ≤ _
  rw [← F.integral_comp_comm (timeFilt_integrable hH a)]
  apply (norm_integral_le_integral_norm _).trans
  rw [kernelMoment,← integral_const_mul]
  refine integral_mono (F.integrable_comp (timeFilt_integrable hH a)).norm
    ((kernel_moment_integrable v).const_mul C) (fun t => ?_)
  rw [map_smul,norm_smul,hF]
  calc
    _ ≤ ‖kernel t‖ * (C*Real.exp (v*|t|)) :=
      mul_le_mul_of_nonneg_left (h t) (norm_nonneg _)
    _ = _ := by ring

theorem heis_anticmt_diff_norm {H : Op ι} (hH : H.IsHermitian)
    (a b : Op ι) (t u : ℝ) :
    ‖Acmt (heis H t a) (heis H u b)‖ = ‖Acmt (heis H (t-u) a) b‖ := by
  have h : heis H u (Acmt (heis H (t-u) a) b) =
      Acmt (heis H t a) (heis H u b) := by
    simp only [Acmt,heis_add_op,heis_mul,heis_add]
    rw [show u+(t-u) = t by ring]
  rw [← h,heis_norm hH]

theorem acmt_swap (A B : Op ι) : Acmt A B = Acmt B A := by
  simp [Acmt,add_comm]

/-- A graded LR estimate survives two Gaussian time filters with the same
distance decay. Applied with C=C₀ exp(-μ dist(x,y)), this is a uniform
spatially summable filtered CAR bound. -/
theorem timeFilt_antico_double_bound {H : Op ι} (hH : H.IsHermitian) (a b : Op ι)
    {C v : ℝ} (hC : 0 ≤ C) (hv : 0 ≤ v)
    (h : ∀ t : ℝ, ‖Acmt (heis H t a) b‖ ≤ C*Real.exp (v*|t|)) :
    ‖Acmt (timeFilt H a) (timeFilt H b)‖ ≤ C * (kernelMoment v)^2 := by
  have hh (u : ℝ) : ‖Acmt (timeFilt H a) (heis H u b)‖ ≤
      (C * Real.exp (v*|u|))*kernelMoment v := by
    apply timeFilt_antico_bound hH
    intro t
    rw [heis_anticmt_diff_norm hH]
    apply (h (t-u)).trans
    rw [mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.exp_le_exp.mpr
    have habs : |t-u| ≤ |t| + |u| := by
      simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le t 0 u
    calc
      _ ≤ v*(|t|+|u|) := mul_le_mul_of_nonneg_left habs hv
      _ = _ := by ring
  rw [acmt_swap]
  calc
    _ ≤ (C*kernelMoment v)*kernelMoment v := by
      apply timeFilt_antico_bound hH
      intro u
      rw [acmt_swap]
      exact (hh u).trans_eq (by ring)
    _ = _ := by ring

#print axioms gauss_fourier
#print axioms timeFilt_eq_filt
#print axioms timeFilt_antico_double_bound


/-- Real spectral weights imply the adjoint uses the reversed generator. -/
theorem star_filt_neg (k : ι → ℝ) (a : Op ι) :
    star (filt k a) = filt (fun i => -k i) (star a) := by
  ext i j
  simp only [filt,Matrix.of_apply,Matrix.star_apply,star_mul,Complex.star_def,Complex.conj_ofReal]
  rw [show -k j - -k i = k i-k j by ring]
  ring

/-- Two independently signed real-time generators with a microscopic product
envelope. This version handles adjoints of the filtered probes (which use
the sign-reversed generator, not the same Gaussian spectral filter). -/
theorem timeFilt_pair_bound {H₁ H₂ : Op ι}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (a b : Op ι)
    {C v : ℝ}
    (h : ∀ t u : ℝ, ‖Acmt (heis H₁ t a) (heis H₂ u b)‖ ≤
      C*Real.exp (v*|t|)*Real.exp (v*|u|)) :
    ‖Acmt (timeFilt H₁ a) (timeFilt H₂ b)‖ ≤ C*(kernelMoment v)^2 := by
  have hh (u : ℝ) : ‖Acmt (timeFilt H₁ a) (heis H₂ u b)‖ ≤
      (C*Real.exp (v*|u|))*kernelMoment v := by
    apply timeFilt_antico_bound h₁
    intro t
    exact (h t u).trans_eq (by ring)
  rw [acmt_swap]
  calc
    _ ≤ (C*kernelMoment v)*kernelMoment v := by
      apply timeFilt_antico_bound h₂
      intro u
      rw [acmt_swap]
      exact (hh u).trans_eq (by ring)
    _ = _ := by ring

#print axioms timeFilt_pair_bound
#print axioms star_filt_neg

end Hubbard.Ward.Compressibility

