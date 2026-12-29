module
public import NoGo.WardGibbs

@[expose] public section
noncomputable section
namespace Hubbard.Ward.Compressibility
open Matrix Finset Hubbard.Ward.Spectral
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A Gaussian modular filter (dimensionless energy transfer). -/
def gauss (s : ℝ) : ℝ := Real.exp (-s/4 - s^2)

theorem gauss_pos (s : ℝ) : 0 < gauss s := Real.exp_pos _

theorem gauss_neg (s : ℝ) : gauss (-s) = Real.exp (s/2) * gauss s := by
  rw [gauss,gauss,← Real.exp_add]
  congr 1
  ring

def filt (k : ι → ℝ) (a : Op ι) : Op ι :=
  Matrix.of fun i j => (gauss (k j-k i):ℂ)*a i j

def halfWeight (k : ι → ℝ) : Op ι :=
  diagonal fun i => (Real.exp (k i/2):ℂ)

def weight (k : ι → ℝ) : Op ι :=
  diagonal fun i => (Real.exp (k i):ℂ)

theorem halfWeight_star (k : ι → ℝ) :
    star (halfWeight k) = halfWeight k := by
  ext i j
  by_cases h : i = j
  · subst j
    simp only [halfWeight,Matrix.star_apply,Matrix.diagonal_apply_eq,Complex.star_def,Complex.conj_ofReal]
  · simp [halfWeight,Matrix.star_apply,Matrix.diagonal_apply,h,Ne.symm h]

theorem halfWeight_sq (k : ι → ℝ) : halfWeight k * halfWeight k = weight k := by
  simp only [halfWeight,weight,Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  rw [← Complex.ofReal_mul,← Real.exp_add]
  congr 2
  ring

theorem gauss_modular_scalar (x y : ℝ) :
    gauss (y-x) * Real.exp (y/2) = Real.exp (x/2) * gauss (x-y) := by
  rw [gauss,gauss,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

/-- Exact spectral modular partner, not a Gibbs commutativity hypothesis on a. -/
theorem partner_mul_half (k : ι → ℝ) (a : Op ι) :
    filt k (star a) * halfWeight k = halfWeight k * star (filt k a) := by
  ext i j
  rw [halfWeight,Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [filt,Matrix.of_apply,Matrix.star_apply,star_mul,Complex.star_def,Complex.conj_ofReal]
  calc
    _ = ((gauss (k j-k i)*Real.exp (k j/2):ℝ):ℂ)*starRingEnd ℂ (a j i) := by
      push_cast
      ring
    _ = _ := by rw [gauss_modular_scalar]; push_cast; ring

theorem modular_sandwich (k : ι → ℝ) (a : Op ι) :
    halfWeight k * (star (filt k a)*filt k a) * halfWeight k =
      filt k (star a) * weight k * star (filt k (star a)) := by
  have h := partner_mul_half k a
  have h' := congrArg star h
  simp only [star_mul, halfWeight_star, star_star] at h'
  calc
    _ = (halfWeight k * star (filt k a)) * (filt k a * halfWeight k) := by noncomm_ring
    _ = _ := by rw [← h,← h',← halfWeight_sq]; noncomm_ring

theorem state_trace (k : ι → ℝ) (X : Op ι) :
    state k X = Matrix.trace (X * weight k) / (Z k : ℂ) := by
  rw [state_apply]
  simp only [Matrix.trace,Matrix.diag,weight,Matrix.mul_diagonal,prob,Complex.ofReal_div,Finset.sum_div]
  exact sum_congr rfl fun _ _ => by ring

def kms (k : ι → ℝ) (X Y : Op ι) : ℂ :=
  Matrix.trace (halfWeight k * X * halfWeight k * Y) / (Z k : ℂ)

/-- State identity underlying the finite-volume KMS odd-filter variance argument. -/
theorem kms_quadratic_partner (k : ι → ℝ) (a X : Op ι) :
    kms k (star (filt k a) * filt k a) X =
      state k (star (filt k (star a)) * X * filt k (star a)) := by
  rw [kms,modular_sandwich,state_trace]
  congr 1
  calc
    _ = Matrix.trace ((filt k (star a)*weight k) * (star (filt k (star a))*X)) := by rw [mul_assoc]
    _ = Matrix.trace ((star (filt k (star a))*X)*(filt k (star a)*weight k)) :=
      Matrix.trace_mul_comm _ _
    _ = _ := by simp only [mul_assoc]

def balance (k : ι → ℝ) (a : Op ι) :=
  star (filt k a) * filt k a - star (filt k (star a)) * filt k (star a)

theorem kms_sub_left (k : ι → ℝ) (X Y C : Op ι) :
    kms k (X-Y) C = kms k X C - kms k Y C := by
  simp [kms, mul_sub, sub_mul, Matrix.trace_sub, sub_div]

theorem balance_herm (k : ι → ℝ) (a : Op ι) :
    star (balance k a) = balance k a := by
  simp [balance,star_mul]

theorem balance_identity (k : ι → ℝ) (a B : Op ι) :
    kms k (balance k a) B + state k (balance k a * B) =
      state k (star (filt k (star a)) * (B * filt k (star a) - filt k (star a) * B)
        - star (filt k a) * (B * filt k a - filt k a * B)) := by
  rw [balance,kms_sub_left,kms_quadratic_partner,kms_quadratic_partner,star_star]
  simp only [mul_sub,sub_mul,map_sub,mul_assoc]
  ring


theorem kms_one_right (k : ι → ℝ) (X : Op ι) :
    kms k X 1 = state k X := by
  rw [kms,mul_one,state_trace,← halfWeight_sq]
  congr 1
  calc
    _ = Matrix.trace (halfWeight k * (X * halfWeight k)) := by rw [mul_assoc]
    _ = Matrix.trace ((X * halfWeight k)*halfWeight k) := Matrix.trace_mul_comm _ _
    _ = _ := by rw [mul_assoc]

theorem state_balance_zero (k : ι → ℝ) (a : Op ι) :
    state k (balance k a) = 0 := by
  have h := kms_quadratic_partner k a (1:Op ι)
  rw [kms_one_right, mul_one] at h
  rw [balance,map_sub,h,sub_self]

theorem sandwich_entry (k : ι → ℝ) (X : Op ι) (i j : ι) :
    (halfWeight k * X * halfWeight k) i j =
      (Real.exp (k i/2):ℂ)* X i j * (Real.exp (k j/2):ℂ) := by
  simp [halfWeight]

/-- The symmetric KMS squared form is positive, proved by its exact spectral weights. -/
theorem kms_nonneg (k : ι → ℝ) (X : Op ι) (hX : star X = X) :
    0 ≤ kms k X X := by
  have h : Matrix.trace (halfWeight k*X*halfWeight k*X) =
      ((∑ i, ∑ j, Real.exp (k i/2)*Real.exp (k j/2)*‖X i j‖^2:ℝ):ℂ) := by
    simp only [Matrix.trace,Matrix.diag,Complex.ofReal_sum,Complex.ofReal_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [sandwich_entry,sqNormC]
    have hs : star (X i j) = X j i := by
      simpa only [Matrix.star_apply] using congrArg (fun M : Op ι => M j i) hX
    rw [hs]
    ring
  rw [kms,h,← Complex.ofReal_div]
  apply Complex.nonneg_iff.mpr
  constructor
  · rw [Complex.ofReal_re]
    apply div_nonneg _ (Z_nonneg k)
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (sq_nonneg _)
  · exact (Complex.ofReal_im _).symm

/-- For an operator commuting with the Gibbs weight, the KMS form reduces
to the ordinary expectation. No simultaneous diagonalization is needed. -/
theorem kms_commuting_right (k : ι → ℝ) (X N : Op ι)
    (hN : Commute N (halfWeight k)) :
    kms k X N = state k (X*N) := by
  rw [kms,state_trace,← halfWeight_sq]
  congr 1
  calc
    _ = Matrix.trace (halfWeight k * (X*halfWeight k*N)) := by congr 1; noncomm_ring
    _ = Matrix.trace ((X*halfWeight k*N)*halfWeight k) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((X*N)*(halfWeight k*halfWeight k)) := by
      rw [mul_assoc X (halfWeight k) N,← hN.eq]
      congr 1
      noncomm_ring

/-- Spectral filter retention on a compact energy interval. -/
theorem gauss_lower {R s : ℝ} (hR : 0 ≤ R) (hs : |s| ≤ R) :
    Real.exp (-R/4-R^2) ≤ gauss s := by
  rw [gauss]
  apply Real.exp_le_exp.mpr
  have h := abs_le.mp hs
  have h2 := mul_nonneg (sub_nonneg.mpr h.2) (by linarith : 0 ≤ R+s)
  nlinarith


/-- Exact charge covariance for the modularly filtered odd probe. -/
theorem balance_charge (k : ι → ℝ) (a N : Op ι) (q : ℂ)
    (hN : Commute N (halfWeight k))
    (hA : N * filt k a = filt k a * N + q • filt k a)
    (hD : N * filt k (star a) = filt k (star a) * N - q • filt k (star a)) :
    state k (balance k a * N) = -q * state k (star (filt k a) * filt k a) := by
  have hr : state k (star (filt k a)*filt k a) =
      state k (star (filt k (star a))*filt k (star a)) :=
    sub_eq_zero.mp (by simpa only [balance,map_sub] using state_balance_zero k a)
  have h := kms_sub_left k (star (filt k a)*filt k a)
    (star (filt k (star a))*filt k (star a)) N
  rw [← balance,kms_commuting_right k _ N hN,kms_quadratic_partner,kms_quadratic_partner,star_star] at h
  have h₁ : star (filt k (star a))*N*filt k (star a) =
      star (filt k (star a))*filt k (star a)*N - q •
        (star (filt k (star a))*filt k (star a)) := by
    rw [mul_assoc,hD,mul_sub,mul_smul_comm,← mul_assoc]
  have h₂ : star (filt k a)*N*filt k a =
      star (filt k a)*filt k a*N + q • (star (filt k a)*filt k a) := by
    rw [mul_assoc,hA,mul_add,mul_smul_comm,← mul_assoc]
  rw [h₁,h₂] at h
  simp only [balance,sub_mul,map_sub,map_add,map_smul,smul_eq_mul] at h ⊢
  rw [← hr] at h
  linear_combination h / 2

variable {M : Type} [Fintype M]

def balanceSum (k : ι → ℝ) (a : M → Op ι) : Op ι :=
  ∑ m, balance k (a m)

theorem balanceSum_star (k : ι → ℝ) (a : M → Op ι) :
    star (balanceSum k a) = balanceSum k a := by
  simp [balanceSum,star_sum,balance_herm]

theorem balanceSum_state_zero (k : ι → ℝ) (a : M → Op ι) :
    state k (balanceSum k a) = 0 := by simp [balanceSum,map_sum,state_balance_zero]

theorem kms_sum_left (k : ι → ℝ) (X : M → Op ι) (B : Op ι) :
    kms k (∑ m, X m) B = ∑ m, kms k (X m) B := by
  simp only [kms,Finset.mul_sum,Finset.sum_mul,Matrix.trace_sum,Finset.sum_div]

theorem balanceSum_identity (k : ι → ℝ) (a : M → Op ι) :
    kms k (balanceSum k a) (balanceSum k a) + state k (balanceSum k a * balanceSum k a) =
      ∑ m, state k (star (filt k (star (a m))) *
          (balanceSum k a * filt k (star (a m)) - filt k (star (a m)) * balanceSum k a)
        - star (filt k (a m)) *
          (balanceSum k a * filt k (a m) - filt k (a m) * balanceSum k a)) := by
  conv_lhs =>
    arg 1
    arg 2
    rw [balanceSum]
  conv_lhs =>
    arg 2
    arg 2
    arg 1
    rw [balanceSum]
  rw [kms_sum_left,Finset.sum_mul,map_sum,← Finset.sum_add_distrib]
  exact sum_congr rfl fun m _ => balance_identity k (a m) (balanceSum k a)

#print axioms partner_mul_half
#print axioms kms_nonneg
#print axioms balanceSum_identity
#print axioms balance_charge

end Hubbard.Ward.Compressibility

