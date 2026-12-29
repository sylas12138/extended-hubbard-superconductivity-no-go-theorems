module
public import NoGo.DensityHubbard
public import NoGo.SpinResponsePath
public import NoGo.LocalityDynamics
public import NoGo.Compressibility
@[expose] public section
noncomputable section
namespace Hubbard.Ward.Compressibility.Physical
open Hubbard.Ward Hubbard.Ward.Spectral Hubbard.Density Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

section Generic
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : Spectral.Op ι} (hA : A.IsHermitian)

/-- Pull back a matrix to a fixed eigenbasis of the Boltzmann generator. -/
abbrev pull := (adjointBy hA.eigenvectorUnitary).symm

theorem pull_diag : pull hA A = Hubbard.Ward.Spectral.diag hA.eigenvalues := by
  have hh := congrArg (fun X : Op ι => (adjointBy hA.eigenvectorUnitary).symm X) (spectral_eq hA)
  simpa only [StarAlgEquiv.symm_apply_apply] using hh

theorem pull_state_trace (X : Op ι) :
    state hA.eigenvalues (pull hA X) = trace (X * exp A) / (partOp A : ℂ) := by
  let U := hA.eigenvectorUnitary
  let k := hA.eigenvalues
  let Y : Op ι := pull hA X
  change state k Y = trace (X * exp A) / (partOp A : ℂ)
  have hs : A = adjointBy U (Hubbard.Ward.Spectral.diag k) := spectral_eq hA
  have hx : X = adjointBy U Y := (StarAlgEquiv.apply_symm_apply _ _).symm
  have hz : partOp A = Z k := by rw [hs,partOp_adjointBy,partOp_diagR]
  have ht : trace (X*exp A) = trace (Y*exp (Hubbard.Ward.Spectral.diag k)) := by
    rw [hs,hx,exp_adjointBy,← map_mul,tr_adjointBy]
  rw [ht,hz,trace_mean]

theorem pull_state_re (X : Op ι) :
    (state hA.eigenvalues (pull hA X)).re = gibbsExp A X := by
  rw [pull_state_trace,Complex.div_ofReal_re]
  rfl

theorem norm_eq_re_of_pos {z : ℂ} (hz : 0 ≤ z) : ‖z‖ = z.re := by
  have h := congrArg Complex.re (Complex.eq_coe_norm_of_nonneg hz)
  simpa only [Complex.ofReal_re] using h.symm

theorem pull_state_sq_norm (X : Op ι) :
    ‖state hA.eigenvalues (star (pull hA X) * pull hA X)‖ = gibbsExp A (star X * X) := by
  rw [norm_eq_re_of_pos ((state hA.eigenvalues).map_nonneg (star_mul_self_nonneg (pull hA X)))]
  rw [← map_star,← map_mul,pull_state_re]

theorem pull_centered_variance [Nonempty ι] (N : Op ι) (hN : N.IsHermitian) :
    ‖state hA.eigenvalues (star (pull hA N - (gibbsExp A N : ℂ) • 1) *
          (pull hA N - (gibbsExp A N : ℂ) • 1))‖ =
      gibbsExp A (N * N) - (gibbsExp A N)^2 := by
  let k := hA.eigenvalues
  let X : Op ι := pull hA N
  let m := gibbsExp A N
  let Y : Op ι := X - (m : ℂ) • 1
  have hx : star X = X := by
    exact (isHermitian_adjointBy_symm hA.eigenvectorUnitary hN).eq
  have hy : star Y = Y := by simp [Y,star_sub,star_smul,Complex.star_def,hx]
  have hp : 0 ≤ state k (star Y * Y) := (state k).map_nonneg (star_mul_self_nonneg Y)
  have hXm : (state k X).re = m := pull_state_re hA N
  have hXX : (state k (X*X)).re = gibbsExp A (N*N) := by
    change (state k (pull hA N * pull hA N)).re = _
    rw [← map_mul,pull_state_re]
  change ‖state k (star Y * Y)‖ = gibbsExp A (N*N)-m^2
  rw [norm_eq_re_of_pos hp,hy]
  simp only [Y,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
    smul_smul,map_sub,map_smul,smul_eq_mul,state_one,Complex.sub_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    mul_zero,one_mul,mul_one,hXm,hXX]
  ring

theorem pull_rnorm [Nonempty ι] (N : Op ι) (hN : N.IsHermitian) :
    Thermal.rnorm (state hA.eigenvalues) (pull hA N - (gibbsExp A N : ℂ) • 1) =
      Real.sqrt (gibbsExp A (N*N) - (gibbsExp A N)^2) := by
  rw [Thermal.rnorm,pull_centered_variance hA N hN]

theorem pull_commute (N : Op ι) (hN : Commute N A) :
    Commute (pull hA N) (Hubbard.Ward.Spectral.diag hA.eigenvalues) := by
  rw [← pull_diag hA]
  change pull hA N * pull hA A = pull hA A * pull hA N
  rw [← map_mul,← map_mul,hN.eq]

theorem pull_norm [Nonempty ι] (X : Op ι) : ‖pull hA X‖ = ‖X‖ := by
  rw [pull,SpinResponse.adjointBy_symm_eq,SpinResponse.norm_adjointBy]

theorem pull_commutator (X Y : Op ι) :
    pull hA (X*Y - Y*X) = pull hA X * pull hA Y - pull hA Y * pull hA X := by
  simp only [map_sub,map_mul]

theorem pull_energy_commutator_norm [Nonempty ι] (X : Op ι) :
    ‖Hubbard.Ward.Spectral.diag hA.eigenvalues*pull hA X -
      pull hA X*Hubbard.Ward.Spectral.diag hA.eigenvalues‖ = ‖A*X-X*A‖ := by
  rw [← pull_diag hA,← pull_commutator,pull_norm]

theorem pull_exp (X : Op ι) : pull hA (exp X) = exp (pull hA X) := by
  simp only [pull,SpinResponse.adjointBy_symm_eq,exp_adjointBy]

theorem pull_rsmul (r : ℝ) (X : Op ι) : pull hA (r • X) = r • pull hA X := by
  rw [rsmul_eq_csmul,rsmul_eq_csmul,map_smul]

/-- Exact time-evolution covariance for any finite Hamiltonian and probe. -/
theorem pull_heis (H X : Op ι) (s : ℝ) :
    pull hA (Hubbard.Ward.Locality.heis H s X) =
      Hubbard.Ward.Locality.heis (pull hA H) s (pull hA X) := by
  simp only [Hubbard.Ward.Locality.heis,map_mul,pull_exp,map_neg,pull_rsmul,map_smul]

theorem pull_charge_relation (N X : Op ι) (q : ℂ) (h : N*X = X*N + q • X) :
    pull hA N * pull hA X = pull hA X * pull hA N + q • pull hA X := by
  simpa only [map_mul,map_add,map_smul] using congrArg (pull hA) h

end Generic

section Hubbard
variable {L : ℕ} [NeZero L]

/-- Dimensionless Boltzmann generator of the actual centered grand-canonical Hubbard model. -/
def hubbardBoltzmann (L : ℕ) [NeZero L] (t U T μ : ℝ) : Op (Fock L) :=
  (-(1/T)) • (hubbardH0 L t U - μ • totalCharge L)

theorem hubbardBoltzmann_herm (t U T μ : ℝ) : (hubbardBoltzmann L t U T μ).IsHermitian :=
  isHermitian_rsmul ((hubbardH0_isHermitian t U).sub (isHermitian_rsmul totalCharge_isHermitian μ)) _

theorem hubbardBoltzmann_commute (t U T μ : ℝ) : Commute (totalCharge L) (hubbardBoltzmann L t U T μ) := by
  unfold hubbardBoltzmann
  exact ((commute_totalCharge_hubbardH0 t U).sub_right ((Commute.refl _).smul_right μ)).smul_right (-(1/T))

abbrev hubbardPull (t U T μ : ℝ) := pull (hubbardBoltzmann_herm (L := L) t U T μ)
abbrev hubbardK (t U T μ : ℝ) := (hubbardBoltzmann_herm (L := L) t U T μ).eigenvalues

theorem hubbardSpectral_state (t U T μ : ℝ) (X : Op (Fock L)) :
    (state (hubbardK (L:=L) t U T μ) (hubbardPull t U T μ X)).re =
      gibbsExp (hubbardBoltzmann L t U T μ) X := pull_state_re _ X

theorem hubbardSpectral_charge_commute (t U T μ : ℝ) :
    Commute (hubbardPull (L:=L) t U T μ (totalCharge L))
      (Hubbard.Ward.Spectral.diag (hubbardK (L:=L) t U T μ)) :=
  pull_commute _ _ (hubbardBoltzmann_commute t U T μ)

theorem hubbardSpectral_variance (t U T μ : ℝ) :
    ‖state (hubbardK (L:=L) t U T μ) (star (hubbardPull t U T μ (totalCharge L) -
      (gibbsExp (hubbardBoltzmann L t U T μ) (totalCharge L) : ℂ) • 1) *
      (hubbardPull t U T μ (totalCharge L) -
      (gibbsExp (hubbardBoltzmann L t U T μ) (totalCharge L) : ℂ) • 1))‖ =
    gibbsExp (hubbardBoltzmann L t U T μ) (totalCharge L * totalCharge L) -
      (gibbsExp (hubbardBoltzmann L t U T μ) (totalCharge L))^2 :=
  pull_centered_variance _ _ totalCharge_isHermitian

theorem hubbardSpectral_rnorm (t U T μ : ℝ) :
    Thermal.rnorm (state (hubbardK (L:=L) t U T μ)) (hubbardPull t U T μ (totalCharge L) -
      (gibbsExp (hubbardBoltzmann L t U T μ) (totalCharge L) : ℂ) • 1) =
      Real.sqrt (gibbsExp (hubbardBoltzmann L t U T μ) (totalCharge L*totalCharge L) -
        (gibbsExp (hubbardBoltzmann L t U T μ) (totalCharge L))^2) :=
  pull_rnorm _ _ totalCharge_isHermitian

/-- Actual annihilation lowers the centered total charge by exactly one. -/
theorem ann_charge_raw (a : Mode L) : totalCharge L * ann a = ann a * totalCharge L + (-1 : ℂ) • ann a := by
  rw [totalCharge_eq_diagR]
  ext R S
  simp only [Hubbard.Density.diagR,Hubbard.Ward.Spectral.diag,Matrix.diagonal_mul,Matrix.mul_diagonal,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases h : a ∈ S ∧ R = S.erase a
  · rcases h with ⟨ha,rfl⟩
    have hc : ((S.erase a).card : ℂ) = (S.card : ℂ)-1 := by
      have h := card_erase_add_one ha
      have h' : ((S.erase a).card : ℂ) + 1 = (S.card : ℂ) := by exact_mod_cast h
      linear_combination h'
    push_cast
    rw [hc]
    ring
  · simp [ann,h]

/-- Actual creation raises the centered total charge by exactly one. -/
theorem cre_charge_raw (a : Mode L) : totalCharge L * cre a = cre a * totalCharge L + (1 : ℂ) • cre a := by
  rw [totalCharge_eq_diagR]
  ext R S
  simp only [Hubbard.Density.diagR,Hubbard.Ward.Spectral.diag,Matrix.diagonal_mul,Matrix.mul_diagonal,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases h : a ∉ S ∧ R = insert a S
  · rcases h with ⟨ha,rfl⟩
    have hc : ((insert a S).card : ℂ) = (S.card : ℂ)+1 := by exact_mod_cast card_insert_of_notMem ha
    push_cast
    rw [hc]
    ring
  · simp [cre_apply,h]

theorem hubbardSpectral_ann_charge (t U T μ : ℝ) (a : Mode L) :
    hubbardPull t U T μ (totalCharge L) * hubbardPull t U T μ (ann a) =
      hubbardPull t U T μ (ann a) * hubbardPull t U T μ (totalCharge L) +
        (-1 : ℂ) • hubbardPull t U T μ (ann a) := pull_charge_relation _ _ _ _ (ann_charge_raw a)

theorem hubbardSpectral_cre_charge (t U T μ : ℝ) (a : Mode L) :
    hubbardPull t U T μ (totalCharge L) * hubbardPull t U T μ (cre a) =
      hubbardPull t U T μ (cre a) * hubbardPull t U T μ (totalCharge L) +
        (1 : ℂ) • hubbardPull t U T μ (cre a) := pull_charge_relation _ _ _ _ (cre_charge_raw a)

/-- In any fixed spectral basis the two positive bare CAR thermal masses sum to one. -/
theorem hubbardSpectral_car_mass (t U T μ : ℝ) (a : Mode L) :
    let X := hubbardPull t U T μ (ann a)
    let k := hubbardK (L:=L) t U T μ
    ‖state k (star X * X)‖ + ‖state k (X * star X)‖ = 1 := by
  intro X k
  have hx : star X * X + X * star X = 1 := by
    change star (hubbardPull t U T μ (ann a)) * hubbardPull t U T μ (ann a) +
      hubbardPull t U T μ (ann a) * star (hubbardPull t U T μ (ann a)) = 1
    have h := congrArg (hubbardPull t U T μ) (car_same a)
    simpa only [map_add,map_mul,map_one,cre,← Matrix.star_eq_conjTranspose,map_star] using h
  have h₁ := (state k).map_nonneg (star_mul_self_nonneg X)
  have h₂ := (state k).map_nonneg (mul_star_self_nonneg X)
  rw [norm_eq_re_of_pos h₁,norm_eq_re_of_pos h₂,← Complex.add_re,← map_add,hx,state_one]
  norm_num

#print axioms pull_state_trace
#print axioms pull_centered_variance
#print axioms pull_commute
#print axioms pull_heis
#print axioms hubbardSpectral_variance
#print axioms hubbardSpectral_ann_charge
#print axioms hubbardSpectral_cre_charge
#print axioms hubbardSpectral_car_mass
end Hubbard
end Hubbard.Ward.Compressibility.Physical
