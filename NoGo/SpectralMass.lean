module
public import NoGo.Compressibility

@[expose] public section
noncomputable section
namespace Hubbard.Ward.Compressibility
open Matrix Finset Hubbard.Ward.Spectral
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem commute_diag_energy {k : ι → ℝ} {N : Op ι}
    (hN : Commute N (Hubbard.Ward.Spectral.diag k)) {i j : ι} (hij : N i j ≠ 0) :
    k i = k j := by
  have h := congrArg (fun X : Op ι => X i j) hN.eq
  simp only [Hubbard.Ward.Spectral.diag,Matrix.mul_diagonal,Matrix.diagonal_mul] at h
  have hz : N i j * ((k j:ℂ)-(k i:ℂ)) = 0 := by linear_combination h
  have h' := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hij)
  exact_mod_cast h'.symm

theorem commute_halfWeight_of_diag {k : ι → ℝ} {N : Op ι}
    (hN : Commute N (Hubbard.Ward.Spectral.diag k)) :
    Commute N (halfWeight k) := by
  change N * halfWeight k = halfWeight k * N
  ext i j
  simp only [halfWeight,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases h : N i j = 0
  · simp [h]
  · rw [commute_diag_energy hN h,mul_comm]

theorem filt_add (k : ι → ℝ) (a b : Op ι) : filt k (a+b) = filt k a + filt k b := by
  ext i j; simp [filt,mul_add]

theorem filt_sub (k : ι → ℝ) (a b : Op ι) : filt k (a-b) = filt k a - filt k b := by
  ext i j; simp [filt,mul_sub]

theorem filt_smul (k : ι → ℝ) (q : ℂ) (a : Op ι) : filt k (q • a) = q • filt k a := by
  ext i j
  simp only [filt,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem filt_comm_left {k : ι → ℝ} {N : Op ι}
    (hN : Commute N (Hubbard.Ward.Spectral.diag k)) (a : Op ι) : filt k (N*a) = N*filt k a := by
  ext i j
  simp only [filt,Matrix.of_apply,Matrix.mul_apply,Finset.mul_sum]
  refine sum_congr rfl fun l _ => ?_
  by_cases h : N i l = 0
  · simp [h]
  · rw [commute_diag_energy hN h]; ring

theorem filt_comm_right {k : ι → ℝ} {N : Op ι}
    (hN : Commute N (Hubbard.Ward.Spectral.diag k)) (a : Op ι) : filt k (a*N) = filt k a*N := by
  ext i j
  simp only [filt,Matrix.of_apply,Matrix.mul_apply,Finset.mul_sum]
  refine sum_congr rfl fun l _ => ?_
  by_cases h : N l j = 0
  · simp [h]
  · rw [commute_diag_energy hN h]; ring

theorem filt_charge {k : ι → ℝ} {N : Op ι} (hN : Commute N (Hubbard.Ward.Spectral.diag k))
    (a : Op ι) (q : ℂ) (h : N*a = a*N + q • a) :
    N*filt k a = filt k a*N + q • filt k a := by
  simpa only [filt_comm_left hN,filt_add,filt_comm_right hN,filt_smul] using congrArg (filt k) h

theorem filt_charge_partner {k : ι → ℝ} {N : Op ι} (hN : Commute N (Hubbard.Ward.Spectral.diag k))
    (a : Op ι) (q : ℝ) (h : N*a = a*N + (q:ℂ) • a) (hstar : star N = N) :
    N*filt k (star a) = filt k (star a)*N - (q:ℂ) • filt k (star a) := by
  have h' := congrArg star h
  simp only [star_mul,star_add,star_smul,Complex.star_def,Complex.conj_ofReal,hstar] at h'
  have hh : N*star a = star a*N + (-((q:ℂ))) • star a := by
    rw [neg_smul,← sub_eq_add_neg]
    exact eq_sub_of_add_eq h'.symm
  simpa only [neg_smul,← sub_eq_add_neg] using filt_charge hN (star a) (-(q:ℂ)) hh

/-- A pointwise Chebyshev lower bound for Gaussian weight on transferred energies. -/
theorem gauss_cheb {R : ℝ} (hR : 0 < R) (s : ℝ) :
    Real.exp (-R/4-R^2)^2 * (1-s^2/R^2) ≤ gauss s ^ 2 := by
  by_cases hs : |s| ≤ R
  · have h₁ : 1-s^2/R^2 ≤ 1 := sub_le_self _ (div_nonneg (sq_nonneg _) (sq_nonneg _))
    have h₂ : Real.exp (-R/4-R^2)^2 ≤ gauss s^2 := by
      apply pow_le_pow_left₀ (Real.exp_pos _).le (gauss_lower hR.le hs) 2
    calc
      _ ≤ Real.exp (-R/4-R^2)^2 * 1 :=
        mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
      _ ≤ _ := by simpa using h₂
  · have hs' : R ≤ |s| := le_of_not_ge hs
    have hS : R^2 ≤ s^2 := by
      rw [← sq_abs s]; exact pow_le_pow_left₀ hR.le hs' 2
    have h₁ : 1-s^2/R^2 ≤ 0 := by
      have := (le_div_iff₀ (sq_pos_of_pos hR)).mpr (by simpa using hS : 1*R^2 ≤ s^2)
      linarith
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h₁).trans (sq_nonneg _)

/-- The Gibbs second moment of the dimensionless energy commutator, evaluated
exactly by spectral matrix elements. -/
def transferMass2 (k : ι → ℝ) (a : Op ι) : ℝ :=
  ∑ i, ∑ j, prob k j * ((k j-k i)^2 * ‖a i j‖^2)

theorem transferMass2_eq (k : ι → ℝ) (a : Op ι) :
    transferMass2 k a = ‖state k (star (Hubbard.Ward.Spectral.diag k*a -
      a*Hubbard.Ward.Spectral.diag k) * (Hubbard.Ward.Spectral.diag k*a -
      a*Hubbard.Ward.Spectral.diag k))‖ := by
  rw [right_sq,transferMass2]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Hubbard.Ward.Spectral.diag,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  rw [mul_comm (a i j) (↑(k j):ℂ),← sub_mul,← Complex.ofReal_sub,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [show (k i-k j)^2 = (k j-k i)^2 by ring]

/-- Filtering retains a strictly positive portion of the bare CAR probe's
thermal mass whenever its local energy commutator is bounded. -/
theorem filt_mass_lower (k : ι → ℝ) (a : Op ι) {R : ℝ} (hR : 0 < R) :
    Real.exp (-R/4-R^2)^2 *
        (‖state k (star a*a)‖ - transferMass2 k a/R^2) ≤
      ‖state k (star (filt k a)*filt k a)‖ := by
  rw [right_sq,right_sq,transferMass2]
  let c : ℝ := Real.exp (-R/4-R^2)^2
  have h : c*(∑ i, ∑ j, prob k j*‖a i j‖^2) -
      c*((∑ i, ∑ j, prob k j*((k j-k i)^2*‖a i j‖^2))/R^2) ≤
      ∑ i, ∑ j, prob k j*‖filt k a i j‖^2 := by
    calc
      _ = ∑ i, ∑ j, (prob k j*‖a i j‖^2)*(c*(1-(k j-k i)^2/R^2)) := by
        simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_div]
        congr 1
        · apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
        · simp only [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
          apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
      _ ≤ _ := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        calc
          _ ≤ (prob k j*‖a i j‖^2)*gauss (k j-k i)^2 :=
            mul_le_mul_of_nonneg_left (gauss_cheb hR _) (mul_nonneg (prob_nonneg _ _) (sq_nonneg _))
          _ = _ := by
            simp only [filt,Matrix.of_apply,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
            ring
  simpa only [c,mul_sub] using h

theorem real_norm_of_positive {z : ℂ} (hz : 0 ≤ z) : ‖z‖ = z.re := by
  have h := Complex.nonneg_iff.mp hz
  rw [← Complex.abs_re_eq_norm.mpr h.2.symm,abs_of_nonneg h.1]

variable {M : Type} [Fintype M]

/-- Choose all particle or all hole probes together. The precise CAR ensures
that one family has at least half the total thermal mass. -/
theorem car_mass_half [Nonempty ι] (k : ι → ℝ) (a : M → Op ι)
    (hCAR : ∀ m, star (a m)*a m + a m*star (a m) = 1) :
    (Fintype.card M:ℝ)/2 ≤ ∑ m, ‖state k (star (a m)*a m)‖ ∨
      (Fintype.card M:ℝ)/2 ≤ ∑ m, ‖state k (a m*star (a m))‖ := by
  have h (m : M) : ‖state k (star (a m)*a m)‖ +
      ‖state k (a m*star (a m))‖ = 1 := by
    rw [real_norm_of_positive ((state k).map_nonneg (star_mul_self_nonneg (a m))),
      real_norm_of_positive ((state k).map_nonneg (by
        simpa only [star_star] using star_mul_self_nonneg (star (a m))))]
    have hc := congrArg Complex.re (congrArg (state k) (hCAR m))
    simpa only [map_add,Complex.add_re,state_one,Complex.one_re] using hc
  have hs : (∑ m, (‖state k (star (a m)*a m)‖ + ‖state k (a m*star (a m))‖)) =
      ∑ _ : M, (1:ℝ) := sum_congr rfl (fun m _ => h m)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hs
  by_cases hh : (Fintype.card M:ℝ)/2 ≤ ∑ m, ‖state k (star (a m)*a m)‖
  · exact Or.inl hh
  · exact Or.inr (by linarith [lt_of_not_ge hh])

#print axioms filt_charge
#print axioms filt_mass_lower
#print axioms car_mass_half

end Hubbard.Ward.Compressibility

