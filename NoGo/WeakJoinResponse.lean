module

public import NoGo.WeakJoinNambu
public import NoGo.ThermoForm
public import NoGo.WeakPeierls

@[expose] public section

/-!
# Physical charge response form, gauge invariance, and exact Peierls curvature (§4)

Working in the eigenbasis of the unperturbed Nambu Hamiltonian `K₀ = -β H_aux(1, 0)`,
we construct the physical charge response bilinear form `chargeR : Form (Edge L)` via
`ThermoForm.response` and prove:
1. Uniform operator-norm diamagnetic bound `‖T_charge e‖ ≤ 2 * β * J`, independent of
   `L, ε, γ`.
2. `SecondTaylor (W_link β t t' U_int μ) (chargeR β t t' U_int μ)`.
3. Exact charge gauge invariance `(square L).Response (chargeR β t t' U_int μ) (2 * β * J)`
   (including diagonal `t'` links and nonzero `μ`).
4. Exact physical Peierls curvature `Curvature (free β Z_phys) (4 * diagR chargeR (probe L n) / β)`
   using real-hopping time-reversal evenness `Z_phys'(0) = 0`.
-/

noncomputable section
namespace Hubbard.Ward.Weak

open Matrix Finset Filter Topology NormedSpace Spectral Geometry Torus
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

section UnperturbedBasis

variable {L : ℕ} [NeZero L]

/-- Unperturbed Boltzmann exponent `K₀ = -β H_aux(1, 0)` on the full Fock space. -/
def K0 (β t t' U_int μ : ℝ) : Op (FockL L) :=
  (-β) • H_aux (L := L) t t' U_int μ 1 0

theorem K0_herm (β t t' U_int μ : ℝ) : (K0 (L := L) β t t' U_int μ).IsHermitian :=
  isHermitian_rsmul (H_aux_zero_herm t t' U_int μ 1) (-β)

/-- Fixed unitary diagonalizing `K₀`. -/
def diagU (β t t' U_int μ : ℝ) : unitary (Op (FockL L)) :=
  (K0_herm (L := L) β t t' U_int μ).eigenvectorUnitary

/-- Eigenvalues of `K₀` on the full Fock space. -/
def eig (β t t' U_int μ : ℝ) : FockL L → ℝ :=
  (K0_herm (L := L) β t t' U_int μ).eigenvalues

/-- Change-of-basis `StarAlgEquiv` into the eigenbasis of `K₀`. -/
def toDiag (β t t' U_int μ : ℝ) : Op (FockL L) ≃⋆ₐ[ℂ] Op (FockL L) :=
  (adjointBy (diagU (L := L) β t t' U_int μ)).symm

theorem toDiag_K0 (β t t' U_int μ : ℝ) :
    toDiag (L := L) β t t' U_int μ (K0 (L := L) β t t' U_int μ) =
      Spectral.diag (eig (L := L) β t t' U_int μ) := by
  have h := (K0_herm (L := L) β t t' U_int μ).spectral_theorem
  change K0 (L := L) β t t' U_int μ =
    adjointBy (diagU (L := L) β t t' U_int μ) (Spectral.diag (eig (L := L) β t t' U_int μ)) at h
  rw [toDiag, h, StarAlgEquiv.symm_apply_apply]

theorem toDiag_herm (β t t' U_int μ : ℝ) {A : Op (FockL L)} (hA : A.IsHermitian) :
    (toDiag (L := L) β t t' U_int μ A).IsHermitian := by
  change star (toDiag (L := L) β t t' U_int μ A) = toDiag (L := L) β t t' U_int μ A
  rw [← map_star]
  exact congrArg _ hA.eq

theorem toDiag_rsmul (β t t' U_int μ : ℝ) (r : ℝ) (A : Op (FockL L)) :
    toDiag (L := L) β t t' U_int μ (r • A) = r • toDiag (L := L) β t t' U_int μ A := by
  rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul]

theorem toDiag_exp (β t t' U_int μ : ℝ) (A : Op (FockL L)) :
    exp (toDiag (L := L) β t t' U_int μ A) = toDiag (L := L) β t t' U_int μ (exp A) := by
  let +nondep : NormedAlgebra ℚ (Op (FockL L)) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Op (FockL L))
  have hc : Continuous (toDiag (L := L) β t t' U_int μ) :=
    (toDiag (L := L) β t t' U_int μ).toAlgEquiv.toLinearEquiv.continuous_of_finiteDimensional
  exact (map_exp ((toDiag (L := L) β t t' U_int μ).toAlgEquiv.toAlgHom.restrictScalars ℚ) hc A).symm

theorem trace_toDiag (β t t' U_int μ : ℝ) (A : Op (FockL L)) :
    trace (toDiag (L := L) β t t' U_int μ A) = trace A := by
  have h := tr_adjointBy (diagU (L := L) β t t' U_int μ) (toDiag (L := L) β t t' U_int μ A)
  rw [toDiag, StarAlgEquiv.apply_symm_apply] at h
  exact h.symm

theorem trace_exp_toDiag (β t t' U_int μ : ℝ) (A : Op (FockL L)) :
    trace (exp (toDiag (L := L) β t t' U_int μ A)) = trace (exp A) := by
  rw [toDiag_exp, trace_toDiag]

theorem Z_eig_eq (β t t' U_int μ : ℝ) :
    (Z (eig (L := L) β t t' U_int μ) : ℂ) = Z_link (L := L) β t t' U_int μ 1 := by
  rw [← trace_diag, ← toDiag_K0 β t t' U_int μ, trace_exp_toDiag]
  rfl

theorem norm_unitary_le_one {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (U : unitary (Op κ)) : ‖(U : Op κ)‖ ≤ 1 := by
  have h1 : ‖(1 : Op κ)‖ ≤ 1 := by
    have hsq : ‖(1 : Op κ)‖ * ‖(1 : Op κ)‖ = ‖(1 : Op κ)‖ := by
      have := CStarRing.norm_star_mul_self (x := (1 : Op κ))
      rw [star_one, one_mul] at this
      exact this.symm
    have hn : 0 ≤ ‖(1 : Op κ)‖ := norm_nonneg _
    nlinarith
  have hsq : ‖(U : Op κ)‖ * ‖(U : Op κ)‖ = ‖(1 : Op κ)‖ := by
    have := CStarRing.norm_star_mul_self (x := (U : Op κ))
    rw [U.property.1] at this
    exact this.symm
  have hn : 0 ≤ ‖(U : Op κ)‖ := norm_nonneg _
  nlinarith

theorem norm_toDiag_le (β t t' U_int μ : ℝ) (A : Op (FockL L)) :
    ‖toDiag (L := L) β t t' U_int μ A‖ ≤ ‖A‖ := by
  let U := diagU (L := L) β t t' U_int μ
  have hU : ‖(U : Op (FockL L))‖ ≤ 1 := norm_unitary_le_one U
  have hUs : ‖star (U : Op (FockL L))‖ ≤ 1 := by rwa [norm_star]
  have heq : toDiag (L := L) β t t' U_int μ A = star (U : Op (FockL L)) * A * (U : Op (FockL L)) := by
    apply (adjointBy U).injective
    change adjointBy U ((adjointBy U).symm A) = adjointBy U (star (U : Op (FockL L)) * A * (U : Op (FockL L)))
    rw [StarAlgEquiv.apply_symm_apply, adjointBy, Unitary.conjStarAlgAut_apply]
    simp only [Matrix.mul_assoc, U.property.2, Matrix.mul_one]
    rw [← Matrix.mul_assoc (U : Op (FockL L)), U.property.2, Matrix.one_mul]
  rw [heq]
  calc
    ‖star (U : Op (FockL L)) * A * (U : Op (FockL L))‖
        ≤ ‖star (U : Op (FockL L))‖ * ‖A‖ * ‖(U : Op (FockL L))‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖A‖ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hUs (norm_nonneg _)) hU (norm_nonneg _)
            (mul_nonneg zero_le_one (norm_nonneg _))
    _ = ‖A‖ := by ring

end UnperturbedBasis

section ChargeNorms

theorem norm_one_M2 : ‖(1 : M₂)‖ ≤ 1 := by
  have hsq : ‖(1 : M₂)‖ * ‖(1 : M₂)‖ = ‖(1 : M₂)‖ := by
    have := CStarRing.norm_star_mul_self (x := (1 : M₂))
    rw [star_one, one_mul] at this
    exact this.symm
  have hn : 0 ≤ ‖(1 : M₂)‖ := norm_nonneg _
  nlinarith

theorem norm_σz_le_one : ‖σz‖ ≤ 1 := by
  have hstar : star σz = σz := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [σz, Matrix.star_apply]
  have hsq : ‖σz‖ * ‖σz‖ = ‖(1 : M₂)‖ := by
    have := CStarRing.norm_star_mul_self (x := σz)
    rw [hstar, z_sq] at this
    exact this.symm
  have hn : 0 ≤ ‖σz‖ := norm_nonneg _
  nlinarith [norm_one_M2]

theorem az_sq : az * az = (-1 / 4 : ℂ) • (1 : M₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [az, Matrix.mul_apply, Fin.sum_univ_two, div_mul_div_comm] <;> ring

theorem norm_L0_le {t t' J : ℝ} (ht : |t| ≤ J) (ht' : |t'| ≤ J) (d : Dir) :
    ‖L0 t t' d‖ ≤ J := by
  unfold L0
  cases d.1
  · simp only [Bool.false_eq_true, ite_false, norm_smul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs]
    calc |t| * ‖(1 : M₂)‖ ≤ |t| * 1 := mul_le_mul_of_nonneg_left norm_one_M2 (abs_nonneg _)
      _ = |t| := mul_one _
      _ ≤ J := ht
  · simp only [ite_true, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    calc |t'| * ‖σz‖ ≤ |t'| * 1 := mul_le_mul_of_nonneg_left norm_σz_le_one (abs_nonneg _)
      _ = |t'| := mul_one _
      _ ≤ J := ht'

end ChargeNorms

section ChargeResponse

variable {L : ℕ} [NeZero L]

/-- First-derivative charge current operator on edge `e` (before basis rotation). -/
def X_charge_raw (β t t' : ℝ) (e : Edge L) : Op (FockL L) :=
  (-β) • (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * az) +
    (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * az))ᴴ)

/-- Second-derivative diamagnetic operator on edge `e` (before basis rotation). -/
def T_charge_raw (β t t' : ℝ) (e : Edge L) : Op (FockL L) :=
  (-β) • (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * (az * az)) +
    (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * (az * az)))ᴴ)

/-- First-derivative charge current operator on edge `e` in the `K₀` eigenbasis. -/
def X_charge (β t t' U_int μ : ℝ) (e : Edge L) : Op (FockL L) :=
  toDiag (L := L) β t t' U_int μ (X_charge_raw β t t' e)

/-- Second-derivative diamagnetic operator on edge `e` in the `K₀` eigenbasis. -/
def T_charge (β t t' U_int μ : ℝ) (e : Edge L) : Op (FockL L) :=
  toDiag (L := L) β t t' U_int μ (T_charge_raw β t t' e)

/-- Physical charge response bilinear form `R(h, k) = -D²W((h c, 0), (k c, 0))`. -/
def chargeR (β t t' U_int μ : ℝ) : Form (Edge L) :=
  Spectral.response (eig (L := L) β t t' U_int μ)
    (X_charge (L := L) β t t' U_int μ) (T_charge (L := L) β t t' U_int μ)

theorem X_charge_herm (β t t' U_int μ : ℝ) (e : Edge L) :
    (X_charge (L := L) β t t' U_int μ e).IsHermitian := by
  apply toDiag_herm
  apply isHermitian_rsmul
  simp [Matrix.IsHermitian, add_comm]

theorem T_charge_norm_le {β t t' U_int μ J : ℝ} (hβ : 0 ≤ β)
    (ht : |t| ≤ J) (ht' : |t'| ≤ J) (e : Edge L) :
    ‖T_charge (L := L) β t t' U_int μ e‖ ≤ 2 * β * J := by
  apply (norm_toDiag_le β t t' U_int μ _).trans
  rw [T_charge_raw, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hβ]
  have h1 : ‖L0 t t' e.2 * (az * az)‖ ≤ J / 4 := by
    rw [az_sq, Matrix.mul_smul, Matrix.mul_one, norm_smul]
    have hq : ‖(-1 / 4 : ℂ)‖ = 1 / 4 := by
      rw [show (-1 / 4 : ℂ) = ((-1 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
      norm_num
    rw [hq]
    linarith [norm_L0_le ht ht' e.2]
  have h2 : ‖siteBilin (L := L) e.1 (e.1 + disp e.2) (L0 t t' e.2 * (az * az)) +
      (siteBilin (L := L) e.1 (e.1 + disp e.2) (L0 t t' e.2 * (az * az)))ᴴ‖ ≤ 2 * J := by
    apply (norm_add_le _ _).trans
    rw [← Matrix.star_eq_conjTranspose, norm_star]
    linarith [norm_siteBilin_le (L := L) e.1 (e.1 + disp e.2) (L0 t t' e.2 * (az * az)), h1]
  have h3 := mul_le_mul_of_nonneg_left h2 hβ
  linarith

/-- One-parameter charge-ray Hamiltonian in the `K₀` eigenbasis. -/
def A_ray (β t t' U_int μ : ℝ) (h : Edge L → ℂ) (s : ℝ) : Op (FockL L) :=
  toDiag (L := L) β t t' U_int μ ((-β) • H_aux (L := L) t t' U_int μ (ray (charge h) s) 0)

/-- Exact first derivative `B_ray(s) = d/ds A_ray(s)`. -/
def B_ray (β t t' U_int μ : ℝ) (h : Edge L → ℂ) (s : ℝ) : Op (FockL L) :=
  toDiag (L := L) β t t' U_int μ ((-β) • ∑ e : Edge L,
    (h e).re • (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * (az * exp ((s * (h e).re) • az))) +
      (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * (az * exp ((s * (h e).re) • az))))ᴴ))

theorem A_ray_zero (β t t' U_int μ : ℝ) (h : Edge L → ℂ) :
    A_ray (L := L) β t t' U_int μ h 0 = Spectral.diag (eig (L := L) β t t' U_int μ) := by
  simp only [A_ray, ray_zero]
  exact toDiag_K0 β t t' U_int μ

theorem A_ray_herm (β t t' U_int μ : ℝ) (h : Edge L → ℂ) (s : ℝ) :
    (A_ray (L := L) β t t' U_int μ h s).IsHermitian :=
  toDiag_herm β t t' U_int μ (isHermitian_rsmul (H_aux_zero_herm t t' U_int μ _) (-β))

theorem B_ray_zero (β t t' U_int μ : ℝ) {h : Edge L → ℂ} (hh : RealField h) :
    B_ray (L := L) β t t' U_int μ h 0 = W h (X_charge (L := L) β t t' U_int μ) := by
  simp only [B_ray, zero_mul, zero_smul, exp_zero, Matrix.mul_one, Finset.smul_sum,
    map_sum, toDiag_rsmul, W, X_charge, X_charge_raw]
  refine sum_congr rfl fun e _ => ?_
  rw [smul_comm (-β), ← Complex.coe_smul, field_re hh e]

theorem hasDerivAt_A_ray (β t t' U_int μ : ℝ) (h : Edge L → ℂ) (s : ℝ) :
    HasDerivAt (A_ray (L := L) β t t' U_int μ h) (B_ray (L := L) β t t' U_int μ h s) s := by
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  let toDiagCLM : Op (FockL L) →L[ℝ] Op (FockL L) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => toDiag (L := L) β t t' U_int μ ((-β) • X)
        map_add' := fun X Y => by rw [smul_add, map_add]
        map_smul' := fun r X => by
          simp only [RingHom.id_apply, smul_comm r (-β), toDiag_rsmul] }
  have hedge (e : Edge L) :
      HasDerivAt (fun u : ℝ => auxHopEdge (L := L) t t' (ray (charge h) u) 0 e)
        ((h e).re • (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * (az * exp ((s * (h e).re) • az))) +
          (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * (az * exp ((s * (h e).re) • az))))ᴴ)) s := by
    let phi_e : M₂ →L[ℝ] Op (FockL L) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M => siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * M) +
            (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * M))ᴴ
          map_add' := fun M N => by
            simp only [Matrix.mul_add, siteBilin_add, Matrix.conjTranspose_add]; abel
          map_smul' := fun r M => by
            simp only [RingHom.id_apply, Matrix.mul_smul, siteBilin_rsmul,
              Matrix.conjTranspose_smul, star_trivial, smul_add] }
    have hexp : HasDerivAt (fun u : ℝ => exp ((u * (h e).re) • az))
        ((h e).re • (az * exp ((s * (h e).re) • az))) s := by
      have h1 := hasDerivAt_exp_smul_const ((h e).re • az) s
      have heq : (fun u : ℝ => exp (u • ((h e).re • az))) =
          (fun u : ℝ => exp ((u * (h e).re) • az)) := by
        funext u; rw [smul_smul]
      rw [heq] at h1
      have hc : exp ((s * (h e).re) • az) * az = az * exp ((s * (h e).re) • az) :=
        ((Commute.refl az).smul_left (s * (h e).re)).exp_left.eq
      convert h1 using 1
      rw [smul_smul, Matrix.mul_smul, hc]
    have hc := phi_e.hasFDerivAt.comp_hasDerivAt s hexp
    have hfun : (phi_e ∘ fun u : ℝ => exp ((u * (h e).re) • az)) =
        (fun u : ℝ => auxHopEdge (L := L) t t' (ray (charge h) u) 0 e) := by
      funext u
      simp only [Function.comp_apply, phi_e, auxHopEdge, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, neg_zero, exp_zero, Matrix.one_mul,
        Matrix.mul_one, ray, Pi.coe_exp, Pi.smul_apply, charge, smul_smul]
    rw [hfun] at hc
    simpa only [phi_e, map_smul, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk] using hc
  have hsum : HasDerivAt (fun u : ℝ => H_aux (L := L) t t' U_int μ (ray (charge h) u) 0)
      (∑ e : Edge L, (h e).re • (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * (az * exp ((s * (h e).re) • az))) +
        (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * (az * exp ((s * (h e).re) • az))))ᴴ)) s := by
    have hs := HasDerivAt.fun_sum (u := univ) (fun e _ => hedge e)
    simpa only [H_aux, add_zero] using hs.add_const (∑ z : Cell L, auxSite U_int μ 0 z)
  exact toDiagCLM.hasFDerivAt.comp_hasDerivAt s hsum

theorem hasDerivAt_B_ray_zero (β t t' U_int μ : ℝ) (h : Edge L → ℂ) :
    HasDerivAt (B_ray (L := L) β t t' U_int μ h)
      (∑ e : Edge L, ((h e).re ^ 2) • T_charge (L := L) β t t' U_int μ e) 0 := by
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  let toDiagCLM : Op (FockL L) →L[ℝ] Op (FockL L) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => toDiag (L := L) β t t' U_int μ ((-β) • X)
        map_add' := fun X Y => by rw [smul_add, map_add]
        map_smul' := fun r X => by
          simp only [RingHom.id_apply, smul_comm r (-β), toDiag_rsmul] }
  have hedge (e : Edge L) :
      HasDerivAt
        (fun u : ℝ => (h e).re •
          (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * (az * exp ((u * (h e).re) • az))) +
           (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * (az * exp ((u * (h e).re) • az))))ᴴ))
        (((h e).re ^ 2) •
          (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * (az * az)) +
           (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * (az * az)))ᴴ)) 0 := by
    let phi_e : M₂ →L[ℝ] Op (FockL L) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M => (h e).re •
            (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * (az * M)) +
             (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * (az * M)))ᴴ)
          map_add' := fun M N => by
            simp only [Matrix.mul_add, siteBilin_add, Matrix.conjTranspose_add, smul_add]; abel
          map_smul' := fun r M => by
            simp only [RingHom.id_apply, Matrix.mul_smul, siteBilin_rsmul,
              Matrix.conjTranspose_smul, star_trivial, smul_add, smul_comm r] }
    have hexp : HasDerivAt (fun u : ℝ => exp ((u * (h e).re) • az)) ((h e).re • az) 0 := by
      have h1 := hasDerivAt_exp_smul_const ((h e).re • az) (0 : ℝ)
      have heq : (fun u : ℝ => exp (u • ((h e).re • az))) =
          (fun u : ℝ => exp ((u * (h e).re) • az)) := by
        funext u; rw [smul_smul]
      rw [heq] at h1
      simpa only [zero_smul, exp_zero, Matrix.one_mul] using h1
    have hc := phi_e.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hexp
    have hval : phi_e ((h e).re • az) =
        ((h e).re ^ 2) •
          (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * (az * az)) +
           (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * (az * az)))ᴴ) := by
      rw [map_smul]
      simp only [phi_e, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        smul_smul, sq]
    rw [hval] at hc
    exact hc
  have hsum := HasDerivAt.fun_sum (u := univ) (fun e _ => hedge e)
  have hcomp := toDiagCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hsum
  have hval :
      toDiagCLM (∑ e : Edge L, ((h e).re ^ 2) •
        (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * (az * az)) +
         (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * (az * az)))ᴴ)) =
      ∑ e : Edge L, ((h e).re ^ 2) • T_charge (L := L) β t t' U_int μ e := by
    simp only [toDiagCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      map_sum, T_charge, T_charge_raw]
    refine sum_congr rfl fun e _ => ?_
    rw [smul_comm (-β), toDiag_rsmul]
  rw [hval] at hcomp
  exact hcomp

/-- Two-step L'Hôpital limit for a real `C^2` function vanishing to order 1 at `0`. -/
theorem taylor_two_real {f f₁ : ℝ → ℝ} {c : ℝ}
    (h₁ : ∀ t, HasDerivAt f (f₁ t) t) (h₂ : HasDerivAt f₁ c 0)
    (z₀ : f 0 = 0) (z₁ : f₁ 0 = 0) :
    Tendsto (fun t : ℝ => (t ^ 2)⁻¹ * f t) (𝓝[≠] 0) (𝓝 (c / 2)) := by
  have hne : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  have hstep1 : Tendsto (fun t : ℝ => f₁ t / (2 * t)) (𝓝[≠] 0) (𝓝 (c / 2)) := by
    have hs := h₂.tendsto_slope.div_const 2
    refine hs.congr' (Eventually.of_forall fun t => ?_)
    rw [slope_def_field, z₁, sub_zero, sub_zero]
    field_simp
  have hstep0 : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[≠] 0) (𝓝 (c / 2)) := by
    have hg : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
      simpa only [z₀] using (h₁ 0).continuousAt.continuousWithinAt (s := ({0}ᶜ : Set ℝ)) |>.tendsto
    have hdg (t : ℝ) : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      convert (hasDerivAt_id' t).pow 2 using 1; ring
    have hg0 : Tendsto (fun s : ℝ => s ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((hdg 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
    exact HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall h₁) (Eventually.of_forall hdg)
      (hne.mono fun t ht => mul_ne_zero (by norm_num) ht) hg hg0 hstep1
  refine hstep0.congr' (Eventually.of_forall fun t => ?_)
  rw [div_eq_inv_mul]

/-- Exact `SecondTaylor` for `W_link` and `chargeR`. -/
theorem W_link_secondTaylor (β t t' U_int μ : ℝ) :
    SecondTaylor (W_link (L := L) β t t' U_int μ) (chargeR (L := L) β t t' U_int μ) := by
  intro h hh
  let ev := eig (L := L) β t t' U_int μ
  let A := A_ray (L := L) β t t' U_int μ h
  let B := B_ray (L := L) β t t' U_int μ h
  let Tsum := ∑ e : Edge L, ((h e).re ^ 2) • T_charge (L := L) β t t' U_int μ e
  have hZeq : ∀ s : ℝ, Z_link (L := L) β t t' U_int μ (zPath h s) = trace (exp (A s)) :=
    fun s => (trace_exp_toDiag β t t' U_int μ _).symm
  have hreal : ∀ s : ℝ, trace (exp (A s)) = ((trace (exp (A s))).re : ℂ) := by
    intro s
    have hconj := trace_exp_hermitian_conj (A_ray_herm β t t' U_int μ h s)
    apply Complex.ext
    · simp
    · have him := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at him
      simp only [Complex.ofReal_im]
      linarith
  let f (s : ℝ) : ℝ := (trace (exp (A s))).re / Z ev - 1
  let f₁ (s : ℝ) : ℝ := (trace (B s * exp (A s))).re / Z ev
  have hd₁ (s : ℝ) : HasDerivAt f (f₁ s) s := by
    have ht := real_deriv (trace_exp_hasDeriv (hasDerivAt_A_ray β t t' U_int μ h s)
      (A_ray_herm β t t' U_int μ h s))
    exact (ht.div_const (Z ev)).sub_const 1
  have hd₂ : HasDerivAt f₁
      ((trace (Tsum * exp (A 0) + B 0 * fderiv ℝ exp (A 0) (B 0))).re / Z ev) 0 := by
    have hm := real_deriv (trace_exp_mixed (hasDerivAt_A_ray β t t' U_int μ h 0)
      (hasDerivAt_B_ray_zero β t t' U_int μ h))
    exact hm.div_const (Z ev)
  have hf_even : ∀ s : ℝ, f (-s) = f s := by
    intro s
    have h1 := Z_link_conjL (L := L) β t t' U_int μ (zPath h s)
    rw [zPath, conjL_ray_charge] at h1
    have h2 : Z_link (L := L) β t t' U_int μ (zPath h (-s)) =
        Z_link (L := L) β t t' U_int μ (zPath h s) := h1
    simp only [f, ← hZeq, h2]
  have hz₀ : f 0 = 0 := by
    simp only [f, A, A_ray_zero, trace_diag, Complex.ofReal_re]
    exact sub_eq_zero.mpr (div_self (Z_pos ev).ne')
  have hz₁ : f₁ 0 = 0 := by
    have h0 : HasDerivAt f (f₁ 0) (-(0 : ℝ)) := by simpa using hd₁ 0
    have hneg : HasDerivAt (fun s => f (-s)) (-f₁ 0) 0 := by
      simpa [Function.comp_def] using h0.comp (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).neg
    have heq : (fun s => f (-s)) = f := funext hf_even
    rw [heq] at hneg
    have huniq := (hd₁ 0).unique hneg
    linarith
  have hB0_herm : (B 0).IsHermitian := by
    change (B_ray (L := L) β t t' U_int μ h 0).IsHermitian
    rw [B_ray_zero β t t' U_int μ hh]
    have hW : (W h (X_charge (L := L) β t t' U_int μ))ᴴ =
        W (star h) (X_charge (L := L) β t t' U_int μ) :=
      (star_dir h (X_charge_herm β t t' U_int μ)).symm
    change (W h (X_charge (L := L) β t t' U_int μ))ᴴ = W h (X_charge (L := L) β t t' U_int μ)
    rw [hW, hh]
  have hc_val :
      (trace (Tsum * exp (A 0) + B 0 * fderiv ℝ exp (A 0) (B 0))).re / Z ev =
      -(chargeR (L := L) β t t' U_int μ h h).re := by
    have hA0 : A 0 = Spectral.diag ev := A_ray_zero β t t' U_int μ h
    have hB0 : B 0 = W h (X_charge (L := L) β t t' U_int μ) := B_ray_zero β t t' U_int μ hh
    rw [hA0, normalized_second ev hB0_herm Tsum, hB0]
    have hR : chargeR (L := L) β t t' U_int μ h h =
        ((-(contact ev (T_charge β t t' U_int μ) h + duhamel ev (W h (X_charge β t t' U_int μ))) : ℝ) : ℂ) := by
      have := response_diag ev (T_charge β t t' U_int μ) (X_charge_herm β t t' U_int μ) h
      rwa [hh] at this
    rw [hR, Complex.ofReal_re, neg_neg]
    congr 1
    simp only [Tsum, map_sum, Complex.re_sum, contact]
    refine sum_congr rfl fun e _ => ?_
    have hnorm : ‖h e‖ ^ 2 = (h e).re ^ 2 := by
      conv_lhs => rw [← field_re hh e]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    have hsmul : state ev (((h e).re ^ 2) • T_charge (L := L) β t t' U_int μ e) =
        (((h e).re ^ 2 : ℝ) : ℂ) * state ev (T_charge (L := L) β t t' U_int μ e) := by
      rw [← Complex.coe_smul, map_smul, smul_eq_mul]
    rw [hsmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hR_real : ((chargeR (L := L) β t t' U_int μ h h).re : ℂ) =
      chargeR (L := L) β t t' U_int μ h h := by
    have := response_diag ev (T_charge β t t' U_int μ) (X_charge_herm β t t' U_int μ) h
    rw [hh] at this
    change ((response ev (X_charge β t t' U_int μ) (T_charge β t t' U_int μ) h h).re : ℂ) =
      response ev (X_charge β t t' U_int μ) (T_charge β t t' U_int μ) h h
    rw [this, Complex.ofReal_re]
  have hlimR := taylor_two_real hd₁ hd₂ hz₀ hz₁
  rw [hc_val] at hlimR
  have hlimC := (Complex.continuous_ofReal.tendsto _).comp hlimR
  have htarget : (((-(chargeR (L := L) β t t' U_int μ h h).re / 2 : ℝ) : ℂ)) =
      -(chargeR (L := L) β t t' U_int μ h h) / 2 := by
    push_cast
    rw [hR_real]
  rw [htarget] at hlimC
  refine hlimC.congr' (Eventually.of_forall fun s => ?_)
  have hZne : (Z ev : ℂ) ≠ 0 := by exact_mod_cast (Z_pos ev).ne'
  simp only [Function.comp_apply, diffRay, W_link, ← Z_eig_eq β t t' U_int μ, hZeq s, f]
  rw [Complex.real_smul, hreal s]
  change (((s ^ 2)⁻¹ * ((trace (exp (A s))).re / Z ev - 1) : ℝ) : ℂ) =
    (((s ^ 2)⁻¹ : ℝ) : ℂ) * (((trace (exp (A s))).re : ℂ) / (Z ev : ℂ) - (Z ev : ℂ) / (Z ev : ℂ))
  rw [div_self hZne]
  push_cast
  rfl

theorem chargeR_symm (β t t' U_int μ : ℝ) (x y : Edge L → ℂ) :
    chargeR (L := L) β t t' U_int μ x y = chargeR (L := L) β t t' U_int μ y x :=
  response_symm _ _ _ x y

/-- Physical charge response satisfies the full `(square L).Response` contract with
uniform diamagnetic constant `2 * β * J`, independent of `L, ε, γ`. -/
theorem chargeR_response {β t t' U_int μ J : ℝ} (hβ : 0 ≤ β) (hJ : 0 ≤ J)
    (ht : |t| ≤ J) (ht' : |t'| ≤ J) :
    (square L).Response (chargeR (L := L) β t t' U_int μ) (2 * β * J) := by
  have hgauge : ∀ (f : Cell L → ℂ) (a : Edge L → ℂ), RealField f → RealField a →
      chargeR (L := L) β t t' U_int μ (a + (square L).d f) (a + (square L).d f) =
        chargeR (L := L) β t t' U_int μ a a := by
    intro f a hf ha
    have hdf : RealField ((square L).d f) := by
      unfold RealField at *; rw [← (square L).d_star, hf]
    have h1 := W_link_secondTaylor (L := L) β t t' U_int μ (a + (square L).d f) (ha.plus hdf)
    have h2 := W_link_secondTaylor (L := L) β t t' U_int μ a ha
    have heq : diffRay (W_link (L := L) β t t' U_int μ) (a + (square L).d f) =
        diffRay (W_link (L := L) β t t' U_int μ) a := by
      funext s
      simp only [diffRay, W_link, zPath, Z_link_charge_gauge]
    rw [heq] at h1
    have hu := tendsto_nhds_unique h1 h2
    linear_combination -2 * hu
  have hL : ∀ f a, chargeR (L := L) β t t' U_int μ ((square L).d f) a = 0 :=
    gauge_forms (square L) (chargeR β t t' U_int μ) (chargeR_symm β t t' U_int μ) hgauge
  refine ⟨by positivity, ?_, hL, ?_⟩
  · intro h
    exact response_upper (eig β t t' U_int μ) (X_charge_herm β t t' U_int μ)
      (T_charge_norm_le hβ ht ht') h
  · intro f a
    rw [chargeR_symm]
    exact hL f a

/-- Exact physical free-energy curvature at `θ = 0` for any real link profile `h : Edge L → ℝ`
(including diagonal `t'` links and nonzero `μ`). -/
theorem phys_curvature (he : Even L) (hL : 2 ≤ L) {β : ℝ} (hβ : 0 < β)
    (t t' U_int μ : ℝ) (h : Edge L → ℝ) :
    Curvature (free β (Z_phys (L := L) β t t' U_int μ h))
      (4 * diagR (chargeR (L := L) β t t' U_int μ) (fun e => (h e : ℂ)) / β) := by
  let ev := eig (L := L) β t t' U_int μ
  let hc : Edge L → ℂ := fun e => (h e : ℂ)
  have hhc : RealField hc := by
    unfold RealField; funext e; simp [hc]
  let A (θ : ℝ) : Op (FockL L) := A_ray (L := L) β t t' U_int μ hc (-2 * θ)
  let B (θ : ℝ) : Op (FockL L) := (-2 : ℝ) • B_ray (L := L) β t t' U_int μ hc (-2 * θ)
  let T0 : Op (FockL L) := (4 : ℝ) • ∑ e : Edge L, ((hc e).re ^ 2) • T_charge (L := L) β t t' U_int μ e
  have hpart : part A = Z_phys (L := L) β t t' U_int μ h := by
    funext θ
    rw [Z_phys_eq_Z_link he hL, part]
    change (trace (exp (A_ray (L := L) β t t' U_int μ hc (-2 * θ)))).re = _
    rw [A_ray, trace_exp_toDiag]
    rfl
  have hAh : ∀ θ, (A θ).IsHermitian := fun θ => A_ray_herm β t t' U_int μ hc (-2 * θ)
  have hdA (θ : ℝ) : HasDerivAt A (B θ) θ := by
    have hlin : HasDerivAt (fun s : ℝ => (-2 : ℝ) * s) (-2) θ := by
      simpa using (hasDerivAt_id' θ).const_mul (-2 : ℝ)
    exact (hasDerivAt_A_ray β t t' U_int μ hc (-2 * θ)).scomp θ hlin
  have hdB : HasDerivAt B T0 0 := by
    have hlin : HasDerivAt (fun s : ℝ => (-2 : ℝ) * s) (-2) (0 : ℝ) := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (-2 : ℝ)
    have h0 : HasDerivAt (B_ray (L := L) β t t' U_int μ hc)
        (∑ e : Edge L, ((hc e).re ^ 2) • T_charge (L := L) β t t' U_int μ e) ((-2 : ℝ) * 0) := by
      simpa only [mul_zero] using hasDerivAt_B_ray_zero β t t' U_int μ hc
    have h1 := h0.scomp (0 : ℝ) hlin
    have h2 := h1.const_smul (-2 : ℝ)
    have hT0 : (-2 : ℝ) • ((-2 : ℝ) • ∑ e : Edge L, ((hc e).re ^ 2) • T_charge (L := L) β t t' U_int μ e) = T0 := by
      simp only [T0, smul_smul]; norm_num
    rw [hT0] at h2
    exact h2
  have hcurv := part_curvature β hAh hdA hdB
  -- First derivative vanishes by exact real-hopping evenness `Z_phys(-θ) = Z_phys(θ)`
  have hfirst_zero : (trace (B 0 * exp (A 0))).re = 0 := by
    have hdZ (θ : ℝ) : HasDerivAt (Z_phys (L := L) β t t' U_int μ h)
        (trace (B θ * exp (A θ))).re θ := by
      rw [← hpart]
      exact real_deriv (trace_exp_hasDeriv (hdA θ) (hAh θ))
    have h0 : HasDerivAt (Z_phys (L := L) β t t' U_int μ h)
        (trace (B 0 * exp (A 0))).re (-(0 : ℝ)) := by simpa using hdZ 0
    have hneg : HasDerivAt (fun θ => Z_phys (L := L) β t t' U_int μ h (-θ))
        (-(trace (B 0 * exp (A 0))).re) 0 := by
      simpa [Function.comp_def] using h0.comp (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).neg
    have hev : (fun θ => Z_phys (L := L) β t t' U_int μ h (-θ)) =
        Z_phys (L := L) β t t' U_int μ h := funext (Z_phys_even he hL β t t' U_int μ h)
    rw [hev] at hneg
    have huniq := (hdZ 0).unique hneg
    linarith
  have hA0 : A 0 = Spectral.diag ev := by
    simp only [A, mul_zero, A_ray_zero, ev]
  have hpart0 : part A 0 = Z ev := by
    rw [part, hA0, trace_diag, Complex.ofReal_re]
  have hB0_eq : B 0 = (-2 : ℝ) • W hc (X_charge (L := L) β t t' U_int μ) := by
    simp only [B, mul_zero, B_ray_zero β t t' U_int μ hhc]
  have hB0_herm : (W hc (X_charge (L := L) β t t' U_int μ)).IsHermitian := by
    change (W hc (X_charge (L := L) β t t' U_int μ))ᴴ = W hc (X_charge (L := L) β t t' U_int μ)
    rw [← star_dir hc (X_charge_herm β t t' U_int μ), hhc]
  have hsec :
      (trace (T0 * exp (A 0) + B 0 * fderiv ℝ exp (A 0) (B 0))).re / Z ev =
      -4 * diagR (chargeR (L := L) β t t' U_int μ) hc := by
    rw [hA0, hB0_eq]
    have h1 :
        T0 * exp (Spectral.diag ev) +
          ((-2 : ℝ) • W hc (X_charge (L := L) β t t' U_int μ)) *
            fderiv ℝ exp (Spectral.diag ev) ((-2 : ℝ) • W hc (X_charge (L := L) β t t' U_int μ)) =
        (4 : ℝ) • ((∑ e : Edge L, ((hc e).re ^ 2) • T_charge (L := L) β t t' U_int μ e) *
          exp (Spectral.diag ev) +
          W hc (X_charge (L := L) β t t' U_int μ) *
            fderiv ℝ exp (Spectral.diag ev) (W hc (X_charge (L := L) β t t' U_int μ))) := by
      simp only [T0, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
      norm_num
    rw [h1, ← Complex.coe_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_div_assoc,
      normalized_second ev hB0_herm]
    have hR := response_diag ev (T_charge β t t' U_int μ) (X_charge_herm β t t' U_int μ) hc
    rw [diagR, chargeR, hR, Complex.ofReal_re]
    have hcon : (state ev (∑ e : Edge L, ((hc e).re ^ 2) • T_charge (L := L) β t t' U_int μ e)).re =
        contact ev (T_charge (L := L) β t t' U_int μ) hc := by
      simp only [map_sum, Complex.re_sum, contact]
      refine sum_congr rfl fun e _ => ?_
      have hnorm : ‖hc e‖ ^ 2 = (hc e).re ^ 2 := by
        conv_lhs => rw [← field_re hhc e]
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hnorm, ← Complex.coe_smul, map_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hcon]
    ring
  have hval :
      -(((trace (T0 * exp (A 0) + B 0 * fderiv ℝ exp (A 0) (B 0))).re * part A 0 -
        (trace (B 0 * exp (A 0))).re * (trace (B 0 * exp (A 0))).re) / (part A 0) ^ 2) / β =
      4 * diagR (chargeR (L := L) β t t' U_int μ) hc / β := by
    rw [hfirst_zero, mul_zero, sub_zero, hpart0]
    have hZne : Z ev ≠ 0 := (Z_pos ev).ne'
    have hdiv :
        (trace (T0 * exp (A 0) + B 0 * fderiv ℝ exp (A 0) (B 0))).re * Z ev / Z ev ^ 2 =
        (trace (T0 * exp (A 0) + B 0 * fderiv ℝ exp (A 0) (B 0))).re / Z ev := by
      field_simp
    rw [hdiv, hsec]
    ring
  rw [hval, hpart] at hcurv
  exact hcurv

theorem phys_probe_eq (he : Even L) (hL : 2 ≤ L) {β : ℝ} (hβ : 0 < β)
    (t t' U_int μ : ℝ) (n : ℕ) {a : ℝ}
    (ha : Curvature (free β (Z_phys (L := L) β t t' U_int μ (peierls L n))) a) :
    β * a = 4 * diagR (chargeR (L := L) β t t' U_int μ) (probe L n) := by
  have hc := phys_curvature he hL hβ t t' U_int μ (peierls L n)
  have heq : a = 4 * diagR (chargeR (L := L) β t t' U_int μ) (probe L n) / β :=
    curvature_unique ha hc
  rw [heq, mul_div_cancel₀ _ hβ.ne']

#print axioms W_link_secondTaylor
#print axioms chargeR_response
#print axioms phys_curvature
#print axioms phys_probe_eq

end ChargeResponse

end Hubbard.Ward.Weak
