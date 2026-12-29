module
public import NoGo.PhysicalFilterBridge
public import NoGo.PhysicalOddEndpoints
public import NoGo.DensityFilteredRows
public import NoGo.PhysicalVarianceAssembly

@[expose] public section
noncomputable section
namespace Hubbard.Ward.Compressibility.Physical
open Hubbard.Ward Hubbard.Ward.Spectral Hubbard.Ward.Locality Hubbard.Ward.Torus Hubbard.Density Matrix Finset Set MeasureTheory
local notation "Op" => Hubbard.Ward.Spectral.Op
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {L : ℕ} [NeZero L]

theorem member_spectralOdd_eq (t U T μ : ℝ) (d₀ d : Bool) (a : Mode L) :
    member (hubbardK (L:=L) t U T μ) (spectralOdd t U T μ d₀) d a =
      filt (hubbardK (L:=L) t U T μ) (spectralOdd t U T μ (if d then !d₀ else d₀) a) := by
  cases d <;> simp [member,spectralOdd_star]

def filterMass : ℝ := ∫ t : ℝ, ‖kernel t‖

theorem filterMass_nonneg : 0 ≤ filterMass := integral_nonneg fun _ => norm_nonneg _

theorem hubbard_member_norm (t U T μ : ℝ) (d₀ d : Bool) (a : Mode L) :
    ‖member (hubbardK (L:=L) t U T μ) (spectralOdd t U T μ d₀) d a‖ ≤ filterMass := by
  rw [member_spectralOdd_eq]
  let da := if d then !d₀ else d₀
  have hn := pull_filt_norm_bound (hubbardBoltzmann_herm (L:=L) t U T μ) (densityOdd da a)
  change ‖filt (hubbardK (L:=L) t U T μ) (spectralOdd t U T μ da a)‖ ≤ filterMass * ‖densityOdd da a‖ at hn
  apply hn.trans
  exact (mul_le_mul_of_nonneg_left (densityOdd_norm_le da a) filterMass_nonneg).trans_eq (mul_one _)

theorem neg_diag_neg (k : Fock L → ℝ) :
    -Hubbard.Ward.Spectral.diag (fun i => -k i) = Hubbard.Ward.Spectral.diag k := by
  ext i j
  by_cases h : i=j
  · subst j; simp [Hubbard.Ward.Spectral.diag]
  · simp [Hubbard.Ward.Spectral.diag,h]

/-- All signs of the true odd CAR family, in the actual Boltzmann spectrum,
have the microscopic Gaussian-filtered exponential distance estimate. -/
theorem hubbard_endpoint_bound (t U T μ T₀ μ₀ : ℝ)
    (hT₀ : 0<T₀) (hT : T₀≤T) (hμ : |μ|≤μ₀)
    (d₀ d s e : Bool) (i j : Mode L) :
    ‖anti (endpoint (hubbardK (L:=L) t U T μ) (spectralOdd t U T μ d₀) d s i)
      (member (hubbardK (L:=L) t U T μ) (spectralOdd t U T μ d₀) e j)‖ ≤
      (2*Real.exp (-((torusGraph L).dist i.1 j.1:ℝ))) *
        (kernelMoment (endpointVelocity t U μ₀ T₀))^2 := by
  let k := hubbardK (L:=L) t U T μ
  let da := if d then !d₀ else d₀
  let db := if e then !d₀ else d₀
  let v := endpointVelocity t U μ₀ T₀
  let c := 2*Real.exp (-((torusGraph L).dist i.1 j.1:ℝ))
  unfold endpoint
  rw [member_spectralOdd_eq,member_spectralOdd_eq]
  change ‖Acmt (if s then star (filt k (spectralOdd t U T μ da i)) else
        filt k (spectralOdd t U T μ da i))
      (filt k (spectralOdd t U T μ db j))‖ ≤ c*(kernelMoment v)^2
  cases s
  · simp only [Bool.false_eq_true,ite_false]
    simp_rw [← timeFilt_eq_filt]
    apply timeFilt_pair_bound (spectral_neg_diag_herm k) (spectral_neg_diag_herm k)
    intro τ υ
    have h := spectral_twoGen_gradedLR t U μ μ₀ T T₀ hT₀ hT hμ
      1 1 τ υ (by norm_num) (by norm_num) da db i j
    rw [mul_add,Real.exp_add] at h
    simpa only [neg_one_smul,spectralOdd,k,c,v,mul_assoc] using h
  · simp only [ite_true,star_filt_neg,spectralOdd_star]
    simp_rw [← timeFilt_eq_filt]
    apply timeFilt_pair_bound (spectral_neg_diag_herm (fun i => -k i)) (spectral_neg_diag_herm k)
    intro τ υ
    have h := spectral_twoGen_gradedLR t U μ μ₀ T T₀ hT₀ hT hμ
      (-1) 1 τ υ (by norm_num) (by norm_num) (!da) db i j
    rw [mul_add,Real.exp_add] at h
    rw [neg_diag_neg]
    simpa only [neg_neg,one_smul,neg_one_smul,spectralOdd,k,c,v,mul_assoc] using h

/-- Final actual microscopic input: no positive-compressibility or clustering
assumption. Uniformity follows only from the explicit local Hamiltonian,
CAR, Gaussian integral, and torus polynomial growth. -/
theorem actual_uniformPhysicalFilteredBounds (t U : ℝ) :
    UniformPhysicalFilteredBounds t U := by
  intro T₀ Tmax μ₀ hT₀ hTmax hμ₀
  let v := endpointVelocity t U μ₀ T₀
  let C := 2*(kernelMoment v)^2
  refine ⟨filteredUniformP filterMass,filteredUniformP_pos filterMass_nonneg,
    filteredUniformR C 1,filteredUniformR_pos (by positivity) (by norm_num),?_⟩
  intro n T hT μ hμ
  let L := evenSize n
  let w : Mode L → Mode L → ℝ := fun i j =>
    (2*Real.exp (-((torusGraph L).dist i.1 j.1:ℝ)))*(kernelMoment v)^2
  refine ⟨w,?_,?_,?_⟩
  · intro d₀ d i
    exact (hubbard_member_norm t U T μ d₀ d i).trans (by unfold filteredUniformP; linarith)
  · intro d₀ d s e i j
    exact hubbard_endpoint_bound t U T μ T₀ μ₀ hT₀ hT.1 (abs_le.mpr hμ) d₀ d s e i j
  · intro j
    exact physicalGaussian_row (kernelMoment v) j

/-- Uniform positive compressibility of the actual finite-temperature full
Fock Hubbard Hamiltonian (at zero diagonal hopping) on even square tori. -/
theorem actual_uniformChargeVariance (t U : ℝ) : UniformChargeVariance t U :=
  uniformChargeVariance_of_filtered (actual_uniformPhysicalFilteredBounds t U)

theorem actual_uniformQuadraticConvexity (t U : ℝ) : UniformQuadraticConvexity t U :=
  uniformQuadraticConvexity_of_chargeVariance (actual_uniformChargeVariance t U)

#print axioms hubbard_endpoint_bound
#print axioms actual_uniformPhysicalFilteredBounds
#print axioms actual_uniformChargeVariance
#print axioms actual_uniformQuadraticConvexity

end Hubbard.Ward.Compressibility.Physical

