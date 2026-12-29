module
public import NoGo.SpectralMass
public import NoGo.FilteredRowBound

@[expose] public section
noncomputable section
namespace Hubbard.Ward.Compressibility
open Matrix Finset Hubbard.Ward.Spectral
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {M : Type} [Fintype M] [Nonempty M]

theorem mass2_le_of_comm_norm (k : ι → ℝ) (a : Op ι) {E : ℝ}
    (hE : 0 ≤ E)
    (h : ‖Hubbard.Ward.Spectral.diag k*a - a*Hubbard.Ward.Spectral.diag k‖ ≤ E) :
    transferMass2 k a ≤ E^2 := by
  let X := Hubbard.Ward.Spectral.diag k*a - a*Hubbard.Ward.Spectral.diag k
  rw [transferMass2_eq]
  change ‖state k (star X*X)‖ ≤ _
  calc
    _ ≤ ‖star X*X‖ := Thermal.contract (state k) (state_one k) _
    _ ≤ ‖star X‖ * ‖X‖ := norm_mul_le _ _
    _ ≤ E^2 := by rw [norm_star,← sq]; exact pow_le_pow_left₀ (norm_nonneg _) h 2

def retained (E : ℝ) : ℝ :=
  let R := 2*(E+1)
  Real.exp (-R/4-R^2)^2 / 4

theorem retained_pos (E : ℝ) : 0 < retained E := by
  unfold retained
  dsimp
  positivity

/-- An extensive bare spectral mass and an intensive local commutator scale
imply an extensive filtered spectral mass. -/
theorem extensive_filtered_mass (k : ι → ℝ) (a : M → Op ι) {E : ℝ}
    (hE : 0 ≤ E)
    (hmass : (Fintype.card M:ℝ)/2 ≤ ∑ i, ‖state k (star (a i)*a i)‖)
    (henergy : ∀ i, ‖Hubbard.Ward.Spectral.diag k*(a i) -
      (a i)*Hubbard.Ward.Spectral.diag k‖ ≤ E) :
    retained E * (Fintype.card M:ℝ) ≤
      ∑ i, ‖state k (star (filt k (a i))*filt k (a i))‖ := by
  let R := 2*(E+1)
  have hR : 0 < R := by dsimp [R]; positivity
  let c := Real.exp (-R/4-R^2)^2
  have hc : 0 ≤ c := sq_nonneg _
  have hratio : E^2/R^2 ≤ 1/4 := by
    apply (div_le_iff₀ (sq_pos_of_pos hR)).mpr
    dsimp [R]
    nlinarith
  have hmass2 (i : M) : transferMass2 k (a i)/R^2 ≤ 1/4 :=
    (div_le_div_of_nonneg_right (mass2_le_of_comm_norm k (a i) hE (henergy i))
      (sq_nonneg _)).trans hratio
  have hSum : ∑ i : M, transferMass2 k (a i)/R^2 ≤ (Fintype.card M:ℝ)/4 := by
    calc
      _ ≤ ∑ _ : M, (1/4:ℝ) := sum_le_sum fun i _ => hmass2 i
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring
  have hL : retained E * (Fintype.card M:ℝ) =
      c * ((Fintype.card M:ℝ)/4) := by
    unfold retained c R
    dsimp
    ring
  rw [hL]
  calc
    _ ≤ c * ((∑ i, ‖state k (star (a i)*a i)‖) -
      (∑ i, transferMass2 k (a i)/R^2)) :=
      mul_le_mul_of_nonneg_left (by linarith) hc
    _ = ∑ i, c*(‖state k (star (a i)*a i)‖ - transferMass2 k (a i)/R^2) := by
      simp only [mul_sub,Finset.mul_sum,Finset.sum_sub_distrib]
    _ ≤ _ := sum_le_sum fun i _ => filt_mass_lower k (a i) hR

theorem norm_sum_positive_state (k : ι → ℝ) (X : M → Op ι) :
    ‖∑ i, state k (star (X i)*X i)‖ =
      ∑ i, ‖state k (star (X i)*X i)‖ := by
  have hpos (i : M) : 0 ≤ state k (star (X i)*X i) :=
    (state k).map_nonneg (star_mul_self_nonneg _)
  rw [real_norm_of_positive (sum_nonneg fun i _ => hpos i)]
  simp_rw [real_norm_of_positive (hpos _)]
  exact Complex.re_sum _ _

/-- The actual spectral state covariance is extensive under a local energy
bound and an independently proved filtered CAR row bound. No assumption on
the pressure derivative or on an infinite Gibbs state appears here. -/
theorem physical_spectral_var_lower (k : ι → ℝ) (a : M → Op ι) (N : Op ι)
    (q m : ℂ) (E P R : ℝ) (hE : 0 ≤ E) (hP : 0 < P) (hR : 0 < R)
    (hq : ‖q‖=1)
    (hcomm : Commute N (Hubbard.Ward.Spectral.diag k))
    (hA : ∀ i, N*a i = a i*N + q • a i)
    (hD : ∀ i, N*star (a i) = star (a i)*N - q • star (a i))
    (hmass : (Fintype.card M:ℝ)/2 ≤ ∑ i, ‖state k (star (a i)*a i)‖)
    (henergy : ∀ i, ‖Hubbard.Ward.Spectral.diag k*a i - a i*Hubbard.Ward.Spectral.diag k‖ ≤ E)
    (w : M → M → ℝ)
    (hn : ∀ d i, ‖member k a d i‖ ≤ P)
    (hanti : ∀ d s e i j, ‖anti (endpoint k a d s i) (member k a e j)‖ ≤ w i j)
    (hrow : ∀ j, ∑ i, w i j ≤ R) :
    ((retained E)^2 / (8*P^2*R)) * (Fintype.card M:ℝ) ≤
      ‖state k (star (N-m • 1)*(N-m • 1))‖ := by
  have hc := balanceSum_charge_CS k a N q m (commute_halfWeight_of_diag hcomm)
    (fun i => filt_charge hcomm _ q (hA i))
    (fun i => by
      have hi : N*star (a i) = star (a i)*N + (-q) • star (a i) := by
        simpa only [neg_smul,← sub_eq_add_neg] using hD i
      simpa only [neg_smul,← sub_eq_add_neg] using filt_charge hcomm _ (-q) hi)
  rw [norm_mul,hq,one_mul,norm_sum_positive_state] at hc
  have hV := balanceSum_variance_row_bound k a w hP.le hR.le hn hanti hrow
  let n : ℝ := Fintype.card M
  have hn' : 0 < n := by change 0 < (Fintype.card M:ℝ); exact_mod_cast (Fintype.card_pos (α := M))
  have hC : 0 < 8*P^2*R := by positivity
  have hm := extensive_filtered_mass k a hE hmass henergy
  let B := balanceSum k a
  let S := N-m • (1:Op ι)
  let V : ℝ := ‖state k (star S*S)‖
  have hcs : retained E*n ≤ Real.sqrt (n*(8*P^2*R))*Real.sqrt V := by
    have hcs0 : retained E*n ≤ Real.sqrt ‖state k (B*B)‖ * Real.sqrt V := hm.trans hc
    exact hcs0.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hV) (Real.sqrt_nonneg _))
  have hsq := pow_le_pow_left₀ (mul_nonneg (retained_pos E).le hn'.le) hcs 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ n*(8*P^2*R)),
    Real.sq_sqrt (norm_nonneg _)] at hsq
  change ((retained E)^2 / (8*P^2*R))*n ≤ V
  have hsq' : n*((retained E)^2*n) ≤ n*((8*P^2*R)*V) := by
    convert hsq using 1 <;> ring
  have hb := le_of_mul_le_mul_left hsq' hn'
  calc
    _ = ((retained E)^2*n)/(8*P^2*R) := by ring
    _ ≤ V := (div_le_iff₀ hC).mpr (by simpa only [mul_comm V] using hb)

#print axioms physical_spectral_var_lower

end Hubbard.Ward.Compressibility

