module
public import NoGo.PureCoeff
public import NoGo.Covariance
@[expose] public section

/-! # SU(2) invariance of vacuum coefficients for spin-scalar operators

An operator is a spin-SU(2) scalar if it commutes with every Fock-space
unitary implementing a spin rotation in SU(2). Using the inverse frame and
the vacuum-fixing spin rotation, the vacuum coefficients of any spin-scalar
operator form a spin-invariant tensor for every fixed site tuple.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended
open Matrix Finset Rotation
variable {Δ n p : ℕ} {G : Graph Δ} {A B : Op G}

/-- An operator on the spinful Fock space is a spin-SU(2) scalar if it
commutes with every Fock unitary implementing an SU(2) spin frame. -/
def SpinScalar (A : Op G) : Prop :=
  ∀ (S : Frame) (W : Op G), Implements (spin G) S.matrix W → Commute A W

lemma SpinScalar.of_su2 (h : ∀ (S : Mat Spin) (W : Op G),
    Sᴴ * S = 1 → S.det = 1 → Implements (spin G) S W → Commute A W) :
    SpinScalar A :=
  fun S W hW => h S.matrix W S.columns S.det hW

lemma Frame.of_su2 {S : Mat Spin} (hu : Sᴴ * S = 1) (hd : S.det = 1) :
    ∃ F : Frame, F.matrix = S := by
  have h00 : star (S 0 0) * S 0 0 + star (S 1 0) * S 1 0 = 1 := by
    simpa [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two] using
      congrArg (fun M : Mat Spin => M 0 0) hu
  have h01 : star (S 0 0) * S 0 1 + star (S 1 0) * S 1 1 = 0 := by
    simpa [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two] using
      congrArg (fun M : Mat Spin => M 0 1) hu
  have h10 : star (S 0 1) * S 0 0 + star (S 1 1) * S 1 0 = 0 := by
    simpa [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two] using
      congrArg (fun M : Mat Spin => M 1 0) hu
  have h11 : star (S 0 1) * S 0 1 + star (S 1 1) * S 1 1 = 1 := by
    simpa [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two] using
      congrArg (fun M : Mat Spin => M 1 1) hu
  have hdet : S 0 0 * S 1 1 - S 0 1 * S 1 0 = 1 := by
    simpa [det_fin_two] using hd
  have h11_eq : S 1 1 = star (S 0 0) := by
    linear_combination -S 1 1 * h00 + star (S 0 0) * hdet + S 1 0 * h01
  have h10_eq : S 1 0 = -star (S 0 1) := by
    linear_combination -S 1 0 * h11 - star (S 0 1) * hdet + S 1 1 * h10
  have hnorm : ‖S 0 0‖ ^ 2 + ‖S 0 1‖ ^ 2 = 1 := by
    have hre : (star (S 0 0) * S 0 0 + star (S 1 0) * S 1 0).re = 1 := by
      rw [h00, Complex.one_re]
    have hsq (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [Complex.add_re, hsq, hsq, h10_eq, norm_neg, norm_star] at hre
    exact hre
  refine ⟨⟨S 0 0, S 0 1, hnorm⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Frame.matrix, Frame.entry, h10_eq, h11_eq]

lemma spinScalar_iff_su2 :
    SpinScalar A ↔
      ∀ (S : Mat Spin) (W : Op G),
        Sᴴ * S = 1 → S.det = 1 → Implements (spin G) S W → Commute A W := by
  refine ⟨?_, SpinScalar.of_su2⟩
  intro hA S W hu hd hW
  obtain ⟨F, rfl⟩ := Frame.of_su2 hu hd
  exact hA F W hW

lemma SpinScalar.zero : SpinScalar (0 : Op G) :=
  fun _ _ _ => Commute.zero_left _

lemma SpinScalar.one : SpinScalar (1 : Op G) :=
  fun _ _ _ => Commute.one_left _

lemma SpinScalar.add (hA : SpinScalar A) (hB : SpinScalar B) : SpinScalar (A + B) :=
  fun S W hW => (hA S W hW).add_left (hB S W hW)

lemma SpinScalar.scale (hA : SpinScalar A) (z : ℂ) : SpinScalar (z • A) :=
  fun S W hW => (hA S W hW).smul_left z

lemma SpinScalar.mul (hA : SpinScalar A) (hB : SpinScalar B) : SpinScalar (A * B) :=
  fun S W hW => (hA S W hW).mul_left (hB S W hW)

lemma SpinScalar.singletBond (i j : Site G) : SpinScalar (singletBond i j) :=
  fun S _ hW => hW.singlet_comm S.det i j

lemma SpinScalar.signal (f : Fin p → Orbital G) : SpinScalar (signal f) :=
  fun _ _ hW => signal_invariant hW f

/-- The inverse (conjugate-transpose) SU(2) frame of S. -/
def Frame.inv (S : Frame) : Frame :=
  ⟨star S.a, -S.b, by rw [norm_star, norm_neg]; exact S.norm⟩

lemma Frame.inv_entry (S : Frame) (s t : Spin) :
    star (S.inv.entry s t) = S.entry t s := by
  fin_cases s <;> fin_cases t <;> simp [Frame.inv, Frame.entry]

lemma cre_rotate_inv {S : Frame} {W : Op G} (h : Implements (spin G) S.inv.matrix W)
    (i : Site G) (s : Spin) :
    cre (i, s) * W = ∑ t, S.entry t s • (W * cre (i, t)) := by
  rw [h.cre_rotate]
  refine sum_congr rfl (fun t _ => ?_)
  simp only [Frame.matrix, Matrix.of_apply, S.inv_entry]

lemma creWord_rotate_inv {S : Frame} {W : Op G} (h : Implements (spin G) S.inv.matrix W)
    (j : Fin n → Site G) (i : Spins n) :
    creWord j i * W = ∑ σ : Spins n, (∏ k, S.entry (σ k) (i k)) • (W * creWord j σ) := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique]
    simp [creWord]
  | succ n ih =>
    rw [creWord, mul_assoc, ih, sum_spins]
    simp only [Finset.mul_sum, mul_smul_comm, ← mul_assoc, cre_rotate_inv h,
      Finset.sum_mul, smul_mul_assoc, Finset.smul_sum, smul_smul,
      Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [sum_comm]
    refine sum_congr rfl (fun s _ => sum_congr rfl (fun σ' _ => ?_))
    rw [mul_comm (∏ k, _), mul_assoc]
    rfl

/-- Every fixed-site slice of the vacuum coefficients of a spin-SU(2)-scalar
operator is a spin-invariant tensor in the sense of NoGo.Invariant. -/
theorem SpinScalar.vacCoeff_invariant (hA : SpinScalar A) (j : Fin n → Site G) :
    SpinInvariant (vacCoeff A j) := by
  intro S i
  obtain ⟨W, _, hW, _, hbasis, _⟩ := spin_rotation G S.inv.columns
  have hvac : W (vac G) = vac G := hbasis []
  have hcomm : A * W = W * A := (hA S.inv W hW).eq
  have hact : creWord j i (vac G) =
      ∑ σ : Spins n, (∏ k, S.entry (σ k) (i k)) • W (creWord j σ (vac G)) := by
    have he := DFunLike.congr_fun (creWord_rotate_inv hW j i) (vac G)
    simp only [mul_apply_eq_comp, hvac, LinearMap.sum_apply, LinearMap.smul_apply] at he
    exact he
  have hA_W (v : State G) : A (W v) = W (A v) := DFunLike.congr_fun hcomm v
  conv_rhs => rw [vacCoeff, hact, map_sum]
  simp only [map_smul, hA_W, ov_sum, ov_smul]
  refine sum_congr rfl (fun σ _ => ?_)
  rw [mul_comm, vacCoeff]
  congr 1
  rw [← hW.unitary (vac G) (A (creWord j σ (vac G))), hvac]

end Hubbard.GraphPair.Reflect.Extended
