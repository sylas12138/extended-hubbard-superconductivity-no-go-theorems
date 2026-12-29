module
public import NoGo.ExtensiveVariance
public import NoGo.PhysicalSpectralBridge
public import NoGo.DensityVarianceConvex
public import NoGo.DensityOddEnergy

@[expose] public section
noncomputable section
namespace Hubbard.Ward.Compressibility.Physical
open Hubbard.Ward Hubbard.Ward.Spectral Hubbard.Density Matrix NormedSpace Finset Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {L : ℕ} [NeZero L]

/-- The actual odd CAR probes in the Boltzmann eigenbasis. -/
def spectralOdd (t U T μ : ℝ) (dag : Bool) (a : Mode L) : Op (Fock L) :=
  hubbardPull t U T μ (densityOdd dag a)

theorem spectralOdd_star (t U T μ : ℝ) (d : Bool) (a : Mode L) :
    star (spectralOdd t U T μ d a) = spectralOdd t U T μ (!d) a := by
  cases d <;> simp [spectralOdd,densityOdd,← map_star,cre,Matrix.star_eq_conjTranspose,Matrix.mul_assoc]

def oddSign (d : Bool) : ℂ := if d then 1 else -1

theorem spectralOdd_charge (t U T μ : ℝ) (d : Bool) (a : Mode L) :
    hubbardPull t U T μ (totalCharge L) * spectralOdd t U T μ d a =
      spectralOdd t U T μ d a * hubbardPull t U T μ (totalCharge L) +
        oddSign d • spectralOdd t U T μ d a := by
  cases d
  · exact hubbardSpectral_ann_charge t U T μ a
  · exact hubbardSpectral_cre_charge t U T μ a

theorem spectralOdd_star_charge (t U T μ : ℝ) (d : Bool) (a : Mode L) :
    hubbardPull t U T μ (totalCharge L) * star (spectralOdd t U T μ d a) =
      star (spectralOdd t U T μ d a) * hubbardPull t U T μ (totalCharge L) -
        oddSign d • star (spectralOdd t U T μ d a) := by
  rw [spectralOdd_star]
  cases d
  · simpa [oddSign,sub_eq_add_neg] using spectralOdd_charge t U T μ true a
  · simpa [oddSign,sub_eq_add_neg] using spectralOdd_charge t U T μ false a

/-- At least one of the two whole physical charge-changing families
has half of the available bare spectral mass. -/
theorem spectralOdd_mass (t U T μ : ℝ) :
    ∃ d : Bool, (Fintype.card (Mode L):ℝ)/2 ≤
      ∑ a : Mode L, ‖state (hubbardK (L := L) t U T μ)
        (star (spectralOdd t U T μ d a)*spectralOdd t U T μ d a)‖ := by
  let k := hubbardK (L := L) t U T μ
  let a := spectralOdd (L := L) t U T μ
  have hsum : (∑ i : Mode L, (‖state k (star (a false i)*a false i)‖ +
        ‖state k (star (a true i)*a true i)‖)) = (Fintype.card (Mode L):ℝ) := by
    calc
      _ = ∑ _i : Mode L, (1:ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        have h := hubbardSpectral_car_mass t U T μ i
        change ‖state k (star (a false i)*a false i)‖ +
          ‖state k (a false i*star (a false i))‖ = 1 at h
        simpa only [spectralOdd_star t U T μ false i,spectralOdd_star t U T μ true i,
          Bool.not_false, Bool.not_true,a] using h
      _ = _ := by simp
  rw [Finset.sum_add_distrib] at hsum
  by_cases hh : (Fintype.card (Mode L):ℝ)/2 ≤
      ∑ i : Mode L, ‖state k (star (a false i)*a false i)‖
  · exact ⟨false,hh⟩
  · exact ⟨true,by linarith⟩

/-- Intensive commutator scale for the dimensionless Boltzmann generator,
uniform on positive-temperature, bounded-chemical-potential windows. -/
def physicalEnergyScale (t U T₀ μ₀ : ℝ) :=
  (32*|t|+9*|U|+6*μ₀)/T₀

theorem spectralOdd_energy_bound (t U T μ T₀ μ₀ : ℝ) (hT₀ : 0<T₀)
    (hT : T₀≤T) (hμ₀ : 0≤μ₀) (hμ : |μ|≤μ₀) (d : Bool) (a : Mode L) :
    ‖Hubbard.Ward.Spectral.diag (hubbardK (L:=L) t U T μ) * spectralOdd t U T μ d a -
      spectralOdd t U T μ d a * Hubbard.Ward.Spectral.diag (hubbardK (L:=L) t U T μ)‖ ≤
      physicalEnergyScale t U T₀ μ₀ := by
  unfold spectralOdd
  rw [pull_energy_commutator_norm]
  unfold hubbardBoltzmann physicalEnergyScale
  have hTp : 0<T := hT₀.trans_le hT
  rw [smul_mul_assoc,mul_smul_comm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ (1/T:ℝ))]
  have hE := densityOdd_energy_bound t U μ d a
  calc
    _ ≤ (1/T)*(32*|t|+9*|U|+6*|μ|) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ ≤ (1/T)*(32*|t|+9*|U|+6*μ₀) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ (1/T₀)*(32*|t|+9*|U|+6*μ₀) :=
      mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hT₀ hT) (by positivity)
    _ = _ := by ring

/-- Close all spectral/state/particle-hole/local-energy parts of the actual
Hubbard variance bound. The only pending inputs are the explicitly identified
filtered member norm and summable graded-CAR row estimates. -/
theorem hubbard_variance_of_filtered_bounds (t U T μ T₀ μ₀ P R : ℝ)
    (hT₀ : 0<T₀) (hT : T₀≤T) (hμ₀ : 0≤μ₀) (hμ : |μ|≤μ₀)
    (hP : 0<P) (hR : 0<R) (w : Mode L → Mode L → ℝ)
    (hn : ∀ d₀ d i, ‖member (hubbardK (L:=L) t U T μ) (spectralOdd t U T μ d₀) d i‖≤P)
    (hanti : ∀ d₀ d s e i j,
      ‖anti (endpoint (hubbardK (L:=L) t U T μ) (spectralOdd t U T μ d₀) d s i)
        (member (hubbardK (L:=L) t U T μ) (spectralOdd t U T μ d₀) e j)‖ ≤ w i j)
    (hrow : ∀ j, ∑ i, w i j ≤ R) :
    ((retained (physicalEnergyScale t U T₀ μ₀))^2 / (8*P^2*R)) * ((L:ℝ)^2) ≤
      gibbsExp (hubbardBoltzmann L t U T μ) (totalCharge L*totalCharge L) -
        (gibbsExp (hubbardBoltzmann L t U T μ) (totalCharge L))^2 := by
  obtain ⟨d₀,hmass⟩ := spectralOdd_mass (L:=L) t U T μ
  have hq : ‖oddSign d₀‖ = 1 := by cases d₀ <;> simp [oddSign]
  have hE : 0 ≤ physicalEnergyScale t U T₀ μ₀ := by unfold physicalEnergyScale; positivity
  have h := physical_spectral_var_lower (hubbardK (L:=L) t U T μ)
    (spectralOdd t U T μ d₀) (hubbardPull t U T μ (totalCharge L)) (oddSign d₀)
    (gibbsExp (hubbardBoltzmann L t U T μ) (totalCharge L):ℂ)
    _ P R hE hP hR hq (hubbardSpectral_charge_commute t U T μ)
    (spectralOdd_charge t U T μ d₀) (spectralOdd_star_charge t U T μ d₀)
    hmass (spectralOdd_energy_bound t U T μ T₀ μ₀ hT₀ hT hμ₀ hμ d₀)
    w (hn d₀) (hanti d₀) hrow
  rw [hubbardSpectral_variance] at h
  refine le_trans ?_ h
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Hubbard.Density.card_mode]
  push_cast
  nlinarith [sq_nonneg (L:ℝ)]

/-- Uniform bounds on actual filtered odd members and their CAR
anticommutators. This is the final physical input to be supplied by
graded Lieb-Robinson and the Gaussian time integral, not a hypothesis
of the intended finished theorem. -/
def UniformPhysicalFilteredBounds (t U : ℝ) : Prop :=
  ∀ T₀ Tmax μ₀ : ℝ, 0<T₀ → T₀≤Tmax → 0<μ₀ →
    ∃ P>0, ∃ R>0, ∀ k : ℕ, ∀ T∈Icc T₀ Tmax, ∀ μ∈Icc (-μ₀) μ₀,
      let L := evenSize k
      ∃ w : Mode L → Mode L → ℝ,
        (∀ d₀ d i, ‖member (hubbardK (L:=L) t U T μ) (spectralOdd t U T μ d₀) d i‖ ≤ P) ∧
        (∀ d₀ d s e i j, ‖anti (endpoint (hubbardK (L:=L) t U T μ) (spectralOdd t U T μ d₀) d s i)
          (member (hubbardK (L:=L) t U T μ) (spectralOdd t U T μ d₀) e j)‖ ≤ w i j) ∧
        (∀ j, ∑ i, w i j ≤ R)

/-- The exact finite-volume compressibility premise of #108 follows from
the actual filtered graded-CAR estimate, with no infinite-volume
KMS state, thermodynamic strict-convexity or clustering assumption. -/
theorem uniformChargeVariance_of_filtered {t U : ℝ}
    (hf : UniformPhysicalFilteredBounds t U) : UniformChargeVariance t U := by
  intro T₀ Tmax μ₀ hT₀ hT hμ₀
  obtain ⟨P,hP,R,hR,hf⟩ := hf T₀ Tmax μ₀ hT₀ hT hμ₀
  let c := (retained (physicalEnergyScale t U T₀ μ₀))^2/(8*P^2*R)
  have hc : 0<c := by dsimp [c]; positivity [retained_pos (physicalEnergyScale t U T₀ μ₀)]
  refine ⟨c,hc,?_⟩
  intro k T hTm μ hμ
  obtain ⟨w,hn,ha,hr⟩ := hf k T hTm μ hμ
  exact hubbard_variance_of_filtered_bounds t U T μ T₀ μ₀ P R hT₀ hTm.1 hμ₀.le
    (abs_le.mpr hμ) hP hR w hn ha hr

#print axioms spectralOdd_mass
#print axioms spectralOdd_energy_bound
#print axioms hubbard_variance_of_filtered_bounds
#print axioms uniformChargeVariance_of_filtered
end Hubbard.Ward.Compressibility.Physical

