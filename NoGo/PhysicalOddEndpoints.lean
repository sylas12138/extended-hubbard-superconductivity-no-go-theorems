module
public import NoGo.PhysicalSpectralIntegral
public import NoGo.DensityOddLocal
@[expose] public section
noncomputable section
namespace Hubbard.Ward.Compressibility.Physical
open Hubbard.Ward Hubbard.Ward.Spectral Hubbard.Ward.Locality Hubbard.Density Hubbard.Ward.Torus Matrix Finset
local notation "Op" => Hubbard.Ward.Spectral.Op
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

section Dynamics
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Multiplying a finite generator by a real coefficient exactly rescales time. -/
theorem heis_scale (H X : Op ι) (r s : ℝ) : heis (r • H) s X = heis H (r*s) X := by
  have h : s • (Complex.I • (r • H)) = (r*s) • (Complex.I • H) := by
    simp only [rsmul_eq_csmul,smul_smul,Complex.ofReal_mul]
    congr 1
    ring
  simp only [heis,h]

/-- Norm of the graded bracket of two separately evolved probes equals that of
    the graded bracket at their relative time. -/
theorem two_time_acmt_norm {H : Op ι} (hH : H.IsHermitian) (X Y : Op ι) (s u : ℝ) :
    ‖Acmt (heis H s X) (heis H u Y)‖ = ‖Acmt (heis H (s-u) X) Y‖ := by
  have hh : heis H u (Acmt (heis H (s-u) X) Y) = Acmt (heis H s X) (heis H u Y) := by
    simp only [Acmt,heis_add_op,heis_mul,heis_add]
    rw [show u+(s-u)=s by ring]
  rw [← hh,heis_norm hH]
end Dynamics

section Hubbard
variable {L : ℕ} [NeZero L]

/-- The microscopic Lieb-Robinson speed in dimensionless time, uniform for T≥T0
    and |μ|≤μ0; arbitrary real signs with absolute value ≤1 are allowed below. -/
def endpointVelocity (t U μ0 T0 : ℝ) : ℝ :=
  LocalHam.lrVel 1 2 (32* |t|+9* |U|+6*μ0) 1 / T0

theorem endpointVelocity_nonneg (t U μ0 T0 : ℝ) (hμ0 : 0 ≤ μ0) (hT0 : 0 < T0) :
    0 ≤ endpointVelocity t U μ0 T0 :=
  div_nonneg (LocalHam.lrVel_nonneg (by positivity)) hT0.le

/-- Actual two-generator pointwise graded LR bound for all pairs of physical
    CAR probes, including the same-site case and opposite signs of the two
    dimensionless generators. -/
theorem physical_twoGen_gradedLR (t U μ μ0 T T0 : ℝ)
    (hT0 : 0 < T0) (hT : T0 ≤ T) (hμ : |μ| ≤ μ0)
    (σ1 σ2 s u : ℝ) (hσ1 : |σ1| ≤ 1) (hσ2 : |σ2| ≤ 1)
    (da db : Bool) (a b : Mode L) :
    ‖Acmt (heis ((σ1/T) • (hubbardH0 L t U - μ • totalCharge L)) s (densityOdd da a))
          (heis ((σ2/T) • (hubbardH0 L t U - μ • totalCharge L)) u (densityOdd db b))‖ ≤
      2 * Real.exp (-((torusGraph L).dist a.1 b.1 : ℝ)) *
        Real.exp (endpointVelocity t U μ0 T0 * (|s|+|u|)) := by
  let H := hubbardH0 L t U - μ • totalCharge L
  let τ := (σ1/T)*s-(σ2/T)*u
  let va := LocalHam.lrVel 1 2 (32* |t|+9* |U|+6* |μ|) 1
  let vM := LocalHam.lrVel 1 2 (32* |t|+9* |U|+6*μ0) 1
  have hTpos := hT0.trans_le hT
  have hμ0 := (abs_nonneg μ).trans hμ
  have hH : H.IsHermitian := (hubbardH0_isHermitian t U).sub (isHermitian_rsmul totalCharge_isHermitian μ)
  have hv0 : 0 ≤ va := LocalHam.lrVel_nonneg (by positivity)
  have hvM : 0 ≤ vM := LocalHam.lrVel_nonneg (by positivity)
  have hv := endpointVelocity_nonneg t U μ0 T0 hμ0 hT0
  have hvle : va ≤ vM := by
    unfold va vM LocalHam.lrVel
    gcongr
  have hs1 : |σ1/T| ≤ 1/T0 := by
    rw [abs_div,abs_of_pos hTpos]
    exact (div_le_div_of_nonneg_right hσ1 hTpos.le).trans (one_div_le_one_div_of_le hT0 hT)
  have hs2 : |σ2/T| ≤ 1/T0 := by
    rw [abs_div,abs_of_pos hTpos]
    exact (div_le_div_of_nonneg_right hσ2 hTpos.le).trans (one_div_le_one_div_of_le hT0 hT)
  have hτ : |τ| ≤ (|s|+|u|)/T0 := by
    have htri : |τ| ≤ |(σ1/T)*s|+|(σ2/T)*u| := by
      simpa only [τ,sub_zero,zero_sub,abs_neg] using abs_sub_le ((σ1/T)*s) 0 ((σ2/T)*u)
    rw [abs_mul,abs_mul] at htri
    calc |τ| ≤ |σ1/T| * |s| + |σ2/T| * |u| := htri
         _ ≤ (1/T0)* |s|+(1/T0)* |u| := add_le_add
           (mul_le_mul_of_nonneg_right hs1 (abs_nonneg _)) (mul_le_mul_of_nonneg_right hs2 (abs_nonneg _))
         _ = _ := by ring
  have htime : va* |τ| ≤ endpointVelocity t U μ0 T0*(|s|+|u|) := by
    calc _ ≤ vM*((|s|+|u|)/T0) := mul_le_mul hvle hτ (abs_nonneg _) hvM
         _ = _ := by unfold vM endpointVelocity; ring
  change ‖Acmt (heis ((σ1/T) • H) s (densityOdd da a)) (heis ((σ2/T) • H) u (densityOdd db b))‖ ≤ _
  simp only [heis_scale]
  rw [two_time_acmt_norm hH]
  change ‖Acmt (heis H τ (densityOdd da a)) (densityOdd db b)‖ ≤ _
  have hn : 2*‖densityOdd da a‖*‖densityOdd db b‖ ≤ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (densityOdd_norm_le da a) (by norm_num : (0:ℝ)≤2)
    have h2 := densityOdd_norm_le db b
    calc _ ≤ (2*1)*1 := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
         _ = _ := by norm_num
  by_cases hab : a.1 = b.1
  · have hd : (torusGraph L).dist a.1 b.1 = 0 := by rw [hab,(torusGraph L).dist_self]
    rw [hd,Nat.cast_zero,neg_zero,Real.exp_zero,mul_one]
    calc _ ≤ 2*‖heis H τ (densityOdd da a)‖*‖densityOdd db b‖ := norm_acmt_le _ _
         _ ≤ 2 := by rw [heis_norm hH]; exact hn
         _ ≤ _ := by have h := Real.one_le_exp_iff.mpr (mul_nonneg hv (by positivity : 0 ≤ |s|+|u|)); linarith
  · have hLR := density_gradedLR t U μ τ da db a b hab 1 zero_le_one
    have hLR' : ‖Acmt (heis H τ (densityOdd da a)) (densityOdd db b)‖ ≤
      2*‖densityOdd da a‖*‖densityOdd db b‖ * (Real.exp (va* |τ|)-1) *
       Real.exp (-((torusGraph L).dist a.1 b.1 : ℝ)) := by
         simpa only [H,va,neg_one_mul] using hLR
    have hE : 0 ≤ Real.exp (va* |τ|)-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hv0 (abs_nonneg _)))
    calc _ ≤ _ := hLR'
         _ ≤ 2 * Real.exp (va* |τ|) * Real.exp (-((torusGraph L).dist a.1 b.1 : ℝ)) := by
           apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
           exact mul_le_mul hn (sub_le_self _ zero_le_one) hE (by norm_num)
         _ ≤ 2 * Real.exp (endpointVelocity t U μ0 T0*(|s|+|u|)) *
            Real.exp (-((torusGraph L).dist a.1 b.1 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htime) (by norm_num)) (Real.exp_pos _).le
         _ = _ := by ring

/-- The same endpoint bound in the Boltzmann spectral coordinates used by
    the Gaussian multiplier (all quantities are the transport of the physical CAR). -/
theorem spectral_twoGen_gradedLR (t U μ μ0 T T0 : ℝ)
    (hT0 : 0 < T0) (hT : T0 ≤ T) (hμ : |μ| ≤ μ0)
    (σ1 σ2 s u : ℝ) (hσ1 : |σ1| ≤ 1) (hσ2 : |σ2| ≤ 1)
    (da db : Bool) (a b : Mode L) :
    ‖Acmt (heis ((-σ1) • Hubbard.Ward.Spectral.diag (hubbardK (L:=L) t U T μ)) s
          (hubbardPull t U T μ (densityOdd da a)))
          (heis ((-σ2) • Hubbard.Ward.Spectral.diag (hubbardK (L:=L) t U T μ)) u
          (hubbardPull t U T μ (densityOdd db b)))‖ ≤
      2 * Real.exp (-((torusGraph L).dist a.1 b.1 : ℝ)) *
        Real.exp (endpointVelocity t U μ0 T0 * (|s|+|u|)) := by
  let H := hubbardH0 L t U - μ • totalCharge L
  let hA := hubbardBoltzmann_herm (L:=L) t U T μ
  have hscale (σ : ℝ) : (σ/T) • H = (-σ) • hubbardBoltzmann L t U T μ := by
    unfold hubbardBoltzmann H
    rw [smul_smul]
    congr 1; ring
  have hpull (σ : ℝ) : pull hA ((σ/T) • H) = (-σ) • Hubbard.Ward.Spectral.diag (hubbardK (L:=L) t U T μ) := by
    rw [hscale,pull_rsmul,pull_diag]
  have hheis (σ v : ℝ) (X : Op (Fock L)) :
      pull hA (heis ((σ/T) • H) v X) = heis ((-σ) • Hubbard.Ward.Spectral.diag (hubbardK (L:=L) t U T μ)) v (pull hA X) := by
    rw [pull_heis,hpull]
  change ‖Acmt (heis ((-σ1) • Hubbard.Ward.Spectral.diag (hubbardK (L:=L) t U T μ)) s (pull hA (densityOdd da a)))
      (heis ((-σ2) • Hubbard.Ward.Spectral.diag (hubbardK (L:=L) t U T μ)) u (pull hA (densityOdd db b)))‖ ≤ _
  rw [← hheis,← hheis,Acmt,pull_anticommutator_norm]
  exact physical_twoGen_gradedLR t U μ μ0 T T0 hT0 hT hμ σ1 σ2 s u hσ1 hσ2 da db a b

/-- Summability of the actual distance kernel over two spin modes per site. -/
theorem mode_exp_row (a : Mode L) :
    (∑ b : Mode L, Real.exp (-((torusGraph L).dist a.1 b.1 : ℝ))) ≤
      2*MetricGraph.expSumBound 4 2 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  simp_rw [← two_mul]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [neg_one_mul] using (torusGraph L).sum_exp_dist_le (torusGraph_polyGrowth L)
      (γ:=1) zero_lt_one a.1) (by norm_num)

#print axioms heis_scale
#print axioms physical_twoGen_gradedLR
#print axioms spectral_twoGen_gradedLR
#print axioms mode_exp_row
end Hubbard
end Hubbard.Ward.Compressibility.Physical
