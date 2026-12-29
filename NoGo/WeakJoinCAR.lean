module

public import NoGo.ThermoJet
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Concrete finite-mode CAR Fock algebra and quadratic unitary conjugation

This module builds the explicit finite-dimensional CAR creation and
annihilation matrices on `Finset α`, proves all canonical anticommutation
relations and operator-norm bounds `‖c a‖ ≤ 1`, and proves the exact
quadratic-fermion conjugation identity
`exp (quadGen a M) * quadGen a A * exp (-quadGen a M) = quadGen a (exp M * A * exp (-M))`.
-/

noncomputable section
namespace Hubbard.Ward.Weak

open Matrix Finset NormedSpace Spectral
open scoped Matrix.Norms.L2Operator

section EntryConj

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Entrywise complex conjugation on finite matrices, matching `Geometry.bar`. -/
def entryConj (A : Op ι) : Op ι := (Aᴴ)ᵀ

omit [Fintype ι] [DecidableEq ι] in
theorem entryConj_apply (A : Op ι) (i j : ι) :
    entryConj A i j = star (A i j) := by
  simp only [entryConj, Matrix.transpose_apply, Matrix.conjTranspose_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem entryConj_add (A B : Op ι) :
    entryConj (A + B) = entryConj A + entryConj B := by
  ext i j
  simp only [entryConj_apply, Matrix.add_apply, star_add]

omit [Fintype ι] [DecidableEq ι] in
theorem entryConj_sub (A B : Op ι) :
    entryConj (A - B) = entryConj A - entryConj B := by
  ext i j
  simp only [entryConj_apply, Matrix.sub_apply, star_sub]

omit [Fintype ι] [DecidableEq ι] in
theorem entryConj_neg (A : Op ι) :
    entryConj (-A) = -entryConj A := by
  ext i j
  simp only [entryConj_apply, Matrix.neg_apply, star_neg]

omit [Fintype ι] [DecidableEq ι] in
theorem entryConj_smul (z : ℂ) (A : Op ι) :
    entryConj (z • A) = star z • entryConj A := by
  ext i j
  simp only [entryConj_apply, Matrix.smul_apply, smul_eq_mul, star_mul']

omit [Fintype ι] [DecidableEq ι] in
theorem entryConj_rsmul (r : ℝ) (A : Op ι) :
    entryConj (r • A) = r • entryConj A := by
  ext i j
  simp only [entryConj_apply, Matrix.smul_apply, Complex.real_smul, star_mul',
    Complex.star_def, Complex.conj_ofReal]

omit [Fintype ι] [DecidableEq ι] in
theorem entryConj_sum {κ : Type*} (s : Finset κ) (f : κ → Op ι) :
    entryConj (∑ k ∈ s, f k) = ∑ k ∈ s, entryConj (f k) := by
  ext i j
  simp only [entryConj_apply, Matrix.sum_apply, star_sum]

omit [DecidableEq ι] in
theorem entryConj_mul (A B : Op ι) :
    entryConj (A * B) = entryConj A * entryConj B := by
  rw [entryConj, Matrix.conjTranspose_mul, Matrix.transpose_mul, entryConj, entryConj]

omit [Fintype ι] in
theorem entryConj_one : entryConj (1 : Op ι) = 1 := by
  simp [entryConj]

omit [Fintype ι] [DecidableEq ι] in
theorem entryConj_conjTranspose (A : Op ι) :
    entryConj Aᴴ = (entryConj A)ᴴ := by
  ext i j
  simp only [entryConj_apply, Matrix.conjTranspose_apply]

theorem entryConj_exp (A : Op ι) :
    entryConj (exp A) = exp (entryConj A) := by
  rw [entryConj, ← Matrix.star_eq_conjTranspose, star_exp,
    Matrix.star_eq_conjTranspose, ← Matrix.exp_transpose, entryConj]

omit [DecidableEq ι] in
theorem trace_entryConj (A : Op ι) :
    trace (entryConj A) = star (trace A) := by
  simp only [trace, Matrix.diag_apply, entryConj_apply, star_sum]

theorem trace_exp_hermitian_conj {A : Op ι} (hA : A.IsHermitian) :
    star (trace (exp A)) = trace (exp A) := by
  have h : A = adjointBy hA.eigenvectorUnitary (Spectral.diag hA.eigenvalues) :=
    hA.spectral_theorem
  rw [h, exp_adjointBy, tr_adjointBy, diag_exp]
  simp only [trace, Matrix.diag_apply, Spectral.diag, diagonal_apply_eq,
    star_sum, Complex.star_def, Complex.conj_ofReal]

theorem trace_exp_entryConj {A : Op ι} (hA : A.IsHermitian) :
    trace (exp (entryConj A)) = trace (exp A) := by
  rw [← entryConj_exp, trace_entryConj, trace_exp_hermitian_conj hA]

end EntryConj

section AbstractCAR

variable {α ι : Type} [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- Abstract finite-dimensional CAR annihilation operators on `Op ι`. -/
structure CARFamily (a : α → Op ι) : Prop where
  aa : ∀ x y, a x * a y + a y * a x = 0
  adag : ∀ x y, a x * (a y)ᴴ + (a y)ᴴ * a x = if x = y then 1 else 0

variable {a : α → Op ι}

theorem CARFamily.dag_dag (h : CARFamily a) (x y : α) :
    (a x)ᴴ * (a y)ᴴ + (a y)ᴴ * (a x)ᴴ = 0 := by
  have hh := congrArg Matrix.conjTranspose (h.aa y x)
  simpa only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_zero] using hh

theorem CARFamily.dag_a (h : CARFamily a) (x y : α) :
    (a x)ᴴ * a y + a y * (a x)ᴴ = if x = y then 1 else 0 := by
  rw [add_comm, h.adag y x]
  by_cases hxy : x = y <;> simp [hxy, eq_comm]

theorem CARFamily.sq_zero (h : CARFamily a) (x : α) : a x * a x = 0 := by
  have hh := h.aa x x
  have h2 : (2 : ℂ) • (a x * a x) = 0 := by
    rw [two_smul]
    exact hh
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

theorem CARFamily.dag_sq_zero (h : CARFamily a) (x : α) : (a x)ᴴ * (a x)ᴴ = 0 := by
  have hh := h.dag_dag x x
  have h2 : (2 : ℂ) • ((a x)ᴴ * (a x)ᴴ) = 0 := by
    rw [two_smul]
    exact hh
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

omit [DecidableEq α] [DecidableEq ι] in
theorem CARFamily.num_herm (x : α) : ((a x)ᴴ * a x).IsHermitian := by
  simp [Matrix.IsHermitian, Matrix.conjTranspose_mul]

theorem CARFamily.num_idem (h : CARFamily a) (x : α) :
    ((a x)ᴴ * a x) * ((a x)ᴴ * a x) = (a x)ᴴ * a x := by
  have h1 : a x * (a x)ᴴ = 1 - (a x)ᴴ * a x := eq_sub_of_add_eq (by simpa using h.adag x x)
  calc
    ((a x)ᴴ * a x) * ((a x)ᴴ * a x)
        = (a x)ᴴ * (a x * (a x)ᴴ) * a x := by simp only [Matrix.mul_assoc]
    _ = (a x)ᴴ * (1 - (a x)ᴴ * a x) * a x := by rw [h1]
    _ = (a x)ᴴ * a x - ((a x)ᴴ * (a x)ᴴ) * (a x * a x) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = (a x)ᴴ * a x := by rw [h.dag_sq_zero, h.sq_zero, Matrix.zero_mul, sub_zero]

theorem CARFamily.num_comm (h : CARFamily a) (x y : α) :
    ((a x)ᴴ * a x) * ((a y)ᴴ * a y) = ((a y)ᴴ * a y) * ((a x)ᴴ * a x) := by
  by_cases hxy : x = y
  · subst hxy; rfl
  have h1 : a x * (a y)ᴴ = -(a y)ᴴ * a x := by
    have := h.adag x y
    simp only [hxy, ite_false] at this
    simpa [Matrix.neg_mul] using eq_neg_of_add_eq_zero_left this
  have h2 : (a x)ᴴ * (a y)ᴴ = -(a y)ᴴ * (a x)ᴴ := by
    simpa [Matrix.neg_mul] using eq_neg_of_add_eq_zero_left (h.dag_dag x y)
  have h3 : a x * a y = -a y * a x := by
    simpa [Matrix.neg_mul] using eq_neg_of_add_eq_zero_left (h.aa x y)
  have h4 : (a x)ᴴ * a y = -a y * (a x)ᴴ := by
    have := h.dag_a x y
    simp only [hxy, ite_false] at this
    simpa [Matrix.neg_mul] using eq_neg_of_add_eq_zero_left this
  calc
    ((a x)ᴴ * a x) * ((a y)ᴴ * a y)
        = (a x)ᴴ * (a x * (a y)ᴴ) * a y := by simp only [Matrix.mul_assoc]
    _ = -((a x)ᴴ * (a y)ᴴ) * (a x * a y) := by
        rw [h1]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(-(a y)ᴴ * (a x)ᴴ) * (-a y * a x) := by rw [h2, h3]
    _ = -((a y)ᴴ * ((a x)ᴴ * a y) * a x) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    _ = (a y)ᴴ * a y * ((a x)ᴴ * a x) := by
        rw [h4]
        simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]

theorem CARFamily.norm_num_le_one (h : CARFamily a) (x : α) :
    ‖(a x)ᴴ * a x‖ ≤ 1 := by
  let P := (a x)ᴴ * a x
  have hstar : star P = P := (CARFamily.num_herm (a:=a) x).eq
  have hsq : ‖P‖ * ‖P‖ = ‖P‖ := by
    have := CStarRing.norm_star_mul_self (x := P)
    rw [hstar, h.num_idem x] at this
    exact this.symm
  have hn : 0 ≤ ‖P‖ := norm_nonneg P
  nlinarith

theorem CARFamily.norm_le_one (h : CARFamily a) (x : α) : ‖a x‖ ≤ 1 := by
  have hsq : ‖a x‖ * ‖a x‖ = ‖(a x)ᴴ * a x‖ := (CStarRing.norm_star_mul_self (x := a x)).symm
  have hn : 0 ≤ ‖a x‖ := norm_nonneg _
  nlinarith [h.norm_num_le_one x]

theorem CARFamily.norm_dag_le_one (h : CARFamily a) (x : α) : ‖(a x)ᴴ‖ ≤ 1 := by
  rw [← Matrix.star_eq_conjTranspose, norm_star]
  exact h.norm_le_one x

theorem CARFamily.norm_bilin_le_one (h : CARFamily a) (x y : α) :
    ‖(a x)ᴴ * a y‖ ≤ 1 := by
  calc
    ‖(a x)ᴴ * a y‖ ≤ ‖(a x)ᴴ‖ * ‖a y‖ := norm_mul_le _ _
    _ ≤ 1 * 1 := mul_le_mul (h.norm_dag_le_one x) (h.norm_le_one y) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Commutator of two fermionic bilinears. -/
theorem CARFamily.comm_bilin (h : CARFamily a) (x y u v : α) :
    ((a x)ᴴ * a y) * ((a u)ᴴ * a v) - ((a u)ᴴ * a v) * ((a x)ᴴ * a y) =
      (if y = u then (a x)ᴴ * a v else 0) - (if x = v then (a u)ᴴ * a y else 0) := by
  have h1 : a y * (a u)ᴴ = (if y = u then 1 else 0) - (a u)ᴴ * a y :=
    eq_sub_of_add_eq (h.adag y u)
  have h2 : (a x)ᴴ * (a u)ᴴ = -(a u)ᴴ * (a x)ᴴ := by
    simpa [Matrix.neg_mul] using eq_neg_of_add_eq_zero_left (h.dag_dag x u)
  have h3 : a y * a v = -a v * a y := by
    simpa [Matrix.neg_mul] using eq_neg_of_add_eq_zero_left (h.aa y v)
  have h4 : (a x)ᴴ * a v = (if x = v then 1 else 0) - a v * (a x)ᴴ :=
    eq_sub_of_add_eq (h.dag_a x v)
  calc
    ((a x)ᴴ * a y) * ((a u)ᴴ * a v) - ((a u)ᴴ * a v) * ((a x)ᴴ * a y)
        = (a x)ᴴ * (a y * (a u)ᴴ) * a v - (a u)ᴴ * a v * (a x)ᴴ * a y := by
            simp only [Matrix.mul_assoc]
    _ = (a x)ᴴ * ((if y = u then 1 else 0) - (a u)ᴴ * a y) * a v -
          (a u)ᴴ * a v * (a x)ᴴ * a y := by rw [h1]
    _ = (if y = u then (a x)ᴴ * a v else 0) - ((a x)ᴴ * (a u)ᴴ) * (a y * a v) -
          (a u)ᴴ * a v * (a x)ᴴ * a y := by
            split_ifs <;> simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = (if y = u then (a x)ᴴ * a v else 0) - (-(a u)ᴴ * (a x)ᴴ) * (-a v * a y) -
          (a u)ᴴ * a v * (a x)ᴴ * a y := by rw [h2, h3]
    _ = (if y = u then (a x)ᴴ * a v else 0) - (a u)ᴴ * ((a x)ᴴ * a v) * a y -
          (a u)ᴴ * a v * (a x)ᴴ * a y := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    _ = (if y = u then (a x)ᴴ * a v else 0) -
          (a u)ᴴ * ((if x = v then 1 else 0) - a v * (a x)ᴴ) * a y -
          (a u)ᴴ * a v * (a x)ᴴ * a y := by rw [h4]
    _ = (if y = u then (a x)ᴴ * a v else 0) - (if x = v then (a u)ᴴ * a y else 0) := by
            split_ifs <;>
              simp only [Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul,
                Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, sub_zero, zero_sub] <;>
              abel

variable [Fintype α]

/-- Quadratic fermion operator `∑ x y, M x y • (a x)ᴴ * a y`. -/
def quadGen (a : α → Op ι) (M : Matrix α α ℂ) : Op ι :=
  ∑ x, ∑ y, M x y • ((a x)ᴴ * a y)

omit [DecidableEq α] [DecidableEq ι] in
theorem quadGen_add (a : α → Op ι) (M N : Matrix α α ℂ) :
    quadGen a (M + N) = quadGen a M + quadGen a N := by
  simp only [quadGen, Matrix.add_apply, add_smul, sum_add_distrib]

omit [DecidableEq α] [DecidableEq ι] in
theorem quadGen_sub (a : α → Op ι) (M N : Matrix α α ℂ) :
    quadGen a (M - N) = quadGen a M - quadGen a N := by
  simp only [quadGen, Matrix.sub_apply, sub_smul, sum_sub_distrib]

omit [DecidableEq α] [DecidableEq ι] in
theorem quadGen_neg (a : α → Op ι) (M : Matrix α α ℂ) :
    quadGen a (-M) = -quadGen a M := by
  simp only [quadGen, Matrix.neg_apply, neg_smul, sum_neg_distrib]

omit [DecidableEq α] [DecidableEq ι] in
theorem quadGen_smul (a : α → Op ι) (z : ℂ) (M : Matrix α α ℂ) :
    quadGen a (z • M) = z • quadGen a M := by
  simp only [quadGen, Matrix.smul_apply, smul_eq_mul, smul_sum, smul_smul]

omit [DecidableEq α] [DecidableEq ι] in
theorem quadGen_rsmul (a : α → Op ι) (r : ℝ) (M : Matrix α α ℂ) :
    quadGen a (r • M) = r • quadGen a M := by
  simp only [quadGen, Matrix.smul_apply, smul_sum, smul_assoc]

omit [DecidableEq α] [DecidableEq ι] in
theorem quadGen_conjTranspose (a : α → Op ι) (M : Matrix α α ℂ) :
    (quadGen a M)ᴴ = quadGen a Mᴴ := by
  simp only [quadGen, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
    simp only [Matrix.conjTranspose_apply]

theorem CARFamily.quadGen_comm (h : CARFamily a) (M A : Matrix α α ℂ) :
    quadGen a M * quadGen a A - quadGen a A * quadGen a M = quadGen a (M * A - A * M) := by
  have hmul (X Y : Matrix α α ℂ) :
      quadGen a X * quadGen a Y =
        ∑ p : α × α, ∑ q : α × α,
          (X p.1 p.2 * Y q.1 q.2) • (((a p.1)ᴴ * a p.2) * ((a q.1)ᴴ * a q.2)) := by
    rw [quadGen, quadGen]
    simp_rw [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul, Fintype.sum_prod_type]
  rw [hmul M A, hmul A M]
  have hswap :
      (∑ p : α × α, ∑ q : α × α,
        (A p.1 p.2 * M q.1 q.2) • (((a p.1)ᴴ * a p.2) * ((a q.1)ᴴ * a q.2))) =
      ∑ p : α × α, ∑ q : α × α,
        (M p.1 p.2 * A q.1 q.2) • (((a q.1)ᴴ * a q.2) * ((a p.1)ᴴ * a p.2)) := by
    rw [sum_comm]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [mul_comm]
  rw [hswap, ← sum_sub_distrib]
  have hcomb :
      (∑ p : α × α,
        ((∑ q : α × α, (M p.1 p.2 * A q.1 q.2) • ((a p.1)ᴴ * a p.2 * ((a q.1)ᴴ * a q.2))) -
          ∑ q : α × α, (M p.1 p.2 * A q.1 q.2) • ((a q.1)ᴴ * a q.2 * ((a p.1)ᴴ * a p.2)))) =
      (∑ p : α × α, ∑ q : α × α,
        (M p.1 p.2 * A q.1 q.2) • (if p.2 = q.1 then (a p.1)ᴴ * a q.2 else 0)) -
      (∑ p : α × α, ∑ q : α × α,
        (M p.1 p.2 * A q.1 q.2) • (if p.1 = q.2 then (a q.1)ᴴ * a p.2 else 0)) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [← smul_sub, h.comm_bilin, smul_sub]
  rw [hcomb]
  simp only [Fintype.sum_prod_type, quadGen, Matrix.sub_apply, sub_smul, sum_sub_distrib]
  congr 1
  · refine sum_congr rfl fun x _ => ?_
    have h1 :
        (∑ y, ∑ u, ∑ v, (M x y * A u v) • if y = u then (a x)ᴴ * a v else 0) =
        ∑ y, ∑ v, (M x y * A y v) • ((a x)ᴴ * a v) := by
      refine sum_congr rfl fun y _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      simp only [smul_ite, smul_zero, sum_ite_eq, mem_univ, ite_true]
    rw [h1, sum_comm]
    refine sum_congr rfl fun v _ => ?_
    simp only [Matrix.mul_apply, sum_smul]
  · have h2 :
        (∑ x, ∑ y, ∑ u, ∑ v, (M x y * A u v) • if x = v then (a u)ᴴ * a y else 0) =
        ∑ x, ∑ y, ∑ u, (M x y * A u x) • ((a u)ᴴ * a y) := by
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun u _ => ?_
      simp only [smul_ite, smul_zero, sum_ite_eq, mem_univ, ite_true]
    rw [h2]
    calc
      (∑ x, ∑ y, ∑ u, (M x y * A u x) • ((a u)ᴴ * a y))
          = ∑ x, ∑ u, ∑ y, (M x y * A u x) • ((a u)ᴴ * a y) :=
              sum_congr rfl fun x _ => sum_comm
      _ = ∑ u, ∑ x, ∑ y, (M x y * A u x) • ((a u)ᴴ * a y) := sum_comm
      _ = ∑ u, ∑ y, ∑ x, (M x y * A u x) • ((a u)ᴴ * a y) :=
              sum_congr rfl fun u _ => sum_comm
      _ = ∑ u, ∑ y, (A * M) u y • ((a u)ᴴ * a y) := by
              refine sum_congr rfl fun u _ => sum_congr rfl fun y _ => ?_
              simp only [Matrix.mul_apply, sum_smul]
              exact sum_congr rfl fun x _ => by rw [mul_comm]

/-- Unitary matrix exponential of a skew-Hermitian matrix. -/
def expUnitary {κ : Type} [Fintype κ] [DecidableEq κ] {Q : Op κ} (hQ : Qᴴ = -Q) :
    unitary (Op κ) :=
  ⟨exp Q, by
    let +nondep : NormedAlgebra ℚ (Op κ) := NormedAlgebra.restrictScalars ℚ ℝ (Op κ)
    have hstar : star (exp Q) = exp (-Q) := by
      rw [star_exp, Matrix.star_eq_conjTranspose, hQ]
    constructor
    · rw [hstar, ← exp_add_of_commute (Commute.refl Q).neg_left, neg_add_cancel, exp_zero]
    · rw [hstar, ← exp_add_of_commute (Commute.refl Q).neg_right, add_neg_cancel, exp_zero]⟩

theorem expUnitary_val {κ : Type} [Fintype κ] [DecidableEq κ] {Q : Op κ} (hQ : Qᴴ = -Q) :
    (expUnitary hQ : Op κ) = exp Q := rfl

theorem expUnitary_star {κ : Type} [Fintype κ] [DecidableEq κ] {Q : Op κ} (hQ : Qᴴ = -Q) :
    star (expUnitary hQ : Op κ) = exp (-Q) := by
  rw [expUnitary_val, star_exp, Matrix.star_eq_conjTranspose, hQ]

/-- Exact quadratic-fermion conjugation identity via ODE uniqueness:
`exp (quadGen a M) * quadGen a A * exp (-quadGen a M) = quadGen a (exp M * A * exp (-M))`. -/
theorem CARFamily.exp_quadGen_conj (h : CARFamily a) (M A : Matrix α α ℂ) :
    exp (quadGen a M) * quadGen a A * exp (-quadGen a M) =
      quadGen a (exp M * A * exp (-M)) := by
  let +nondep : NormedAlgebra ℚ (Op ι) := NormedAlgebra.restrictScalars ℚ ℝ (Op ι)
  let +nondep : NormedAlgebra ℚ (Matrix α α ℂ) := NormedAlgebra.restrictScalars ℚ ℝ (Matrix α α ℂ)
  let Q := quadGen a M
  let E_L (t : ℝ) : Op ι := exp (-(t • Q))
  let E_R (t : ℝ) : Op ι := exp (t • Q)
  let B (t : ℝ) : Matrix α α ℂ := exp (t • M) * A * exp (-(t • M))
  let φ (t : ℝ) : Op ι := E_L t * quadGen a (B t) * E_R t
  have hEL_comm (t : ℝ) : E_L t * Q = Q * E_L t :=
    ((Commute.refl Q).smul_left t).neg_left.exp_left.eq
  have hER_comm (t : ℝ) : E_R t * Q = Q * E_R t :=
    ((Commute.refl Q).smul_left t).exp_left.eq
  have hEL (t : ℝ) : HasDerivAt E_L (-Q * E_L t) t := by
    have h1 := hasDerivAt_exp_smul_const (-Q) t
    have heq : (fun s : ℝ => exp (s • (-Q))) = E_L := by
      funext s; simp only [E_L, smul_neg]
    rw [heq] at h1
    rw [show -Q * E_L t = E_L t * -Q by rw [Matrix.mul_neg, Matrix.neg_mul, hEL_comm]]
    simpa only [E_L, smul_neg] using h1
  have hER (t : ℝ) : HasDerivAt E_R (E_R t * Q) t :=
    hasDerivAt_exp_smul_const Q t
  have hB (t : ℝ) : HasDerivAt B (M * B t - B t * M) t := by
    have hM_comm : exp (t • M) * M = M * exp (t • M) :=
      ((Commute.refl M).smul_left t).exp_left.eq
    have h1 : HasDerivAt (fun s : ℝ => exp (s • M)) (M * exp (t • M)) t := by
      rw [← hM_comm]
      exact hasDerivAt_exp_smul_const M t
    have h2 : HasDerivAt (fun s : ℝ => exp (-(s • M))) (exp (-(t • M)) * (-M)) t := by
      have h' := hasDerivAt_exp_smul_const (-M) t
      have heq : (fun s : ℝ => exp (s • (-M))) = (fun s : ℝ => exp (-(s • M))) := by
        funext s; simp [smul_neg]
      rw [heq] at h'
      simpa only [smul_neg] using h'
    have hm := (h1.mul_const A).mul h2
    convert hm using 1
    simp only [B, Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]
  have hqB (t : ℝ) : HasDerivAt (fun s => quadGen a (B s)) (quadGen a (M * B t - B t * M)) t := by
    let L : Matrix α α ℂ →L[ℝ] Op ι :=
      LinearMap.toContinuousLinearMap
        { toFun := quadGen a
          map_add' := quadGen_add a
          map_smul' := fun r X => by simpa using quadGen_rsmul a r X }
    exact L.hasFDerivAt.comp_hasDerivAt t (hB t)
  have hφ (t : ℝ) : HasDerivAt φ 0 t := by
    have hm := ((hEL t).mul (hqB t)).mul (hER t)
    convert hm using 1
    have hcomm := h.quadGen_comm M (B t)
    calc
      (0 : Op ι)
          = E_L t * (quadGen a (M * B t - B t * M) - (Q * quadGen a (B t) - quadGen a (B t) * Q)) * E_R t := by
              rw [hcomm, sub_self, Matrix.mul_zero, Matrix.zero_mul]
      _ = (-Q * E_L t * quadGen a (B t) + E_L t * quadGen a (M * B t - B t * M)) * E_R t +
            E_L t * quadGen a (B t) * (E_R t * Q) := by
              have h1 : E_L t * (Q * quadGen a (B t)) * E_R t =
                  Q * E_L t * quadGen a (B t) * E_R t := by
                simp only [← Matrix.mul_assoc, hEL_comm]
              have h2 : E_L t * (quadGen a (B t) * Q) * E_R t =
                  E_L t * quadGen a (B t) * (E_R t * Q) := by
                rw [hER_comm]
                simp only [Matrix.mul_assoc]
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul,
                Matrix.neg_mul, h1, h2]
              abel
  have hconst : φ 1 = φ 0 := is_const_of_deriv_eq_zero
    (fun t => (hφ t).differentiableAt) (fun t => (hφ t).deriv) 1 0
  have h0 : φ 0 = quadGen a A := by
    simp [φ, E_L, E_R, B]
  rw [h0] at hconst
  have h1 : E_R 1 * E_L 1 = 1 := by
    simp only [E_R, E_L, one_smul]
    rw [← exp_add_of_commute (Commute.refl Q).neg_right, add_neg_cancel, exp_zero]
  have h2 : E_R 1 * E_L 1 = 1 ∧ E_L 1 * E_R 1 = 1 := by
    refine ⟨h1, ?_⟩
    simp only [E_R, E_L, one_smul]
    rw [← exp_add_of_commute (Commute.refl Q).neg_left, neg_add_cancel, exp_zero]
  have hmul := congrArg (fun X => E_R 1 * X * E_L 1) hconst
  simp only [φ, E_R, E_L, B, one_smul] at hmul ⊢
  calc
    exp Q * quadGen a A * exp (-Q)
        = exp Q * (exp (-Q) * quadGen a (exp M * A * exp (-M)) * exp Q) * exp (-Q) := hmul.symm
    _ = (exp Q * exp (-Q)) * quadGen a (exp M * A * exp (-M)) * (exp Q * exp (-Q)) := by
        simp only [Matrix.mul_assoc]
    _ = quadGen a (exp M * A * exp (-M)) := by
        have h1' : exp Q * exp (-Q) = 1 := by simpa [E_R, E_L] using h1
        rw [h1', Matrix.one_mul, Matrix.mul_one]

theorem CARFamily.adjointBy_quadGen (h : CARFamily a) {M : Matrix α α ℂ} (hM : Mᴴ = -M)
    (A : Matrix α α ℂ) :
    adjointBy (expUnitary (Q := quadGen a M) (by rw [quadGen_conjTranspose, hM, quadGen_neg]))
      (quadGen a A) =
    quadGen a (exp M * A * exp (-M)) := by
  rw [adjointBy, Unitary.conjStarAlgAut_apply, expUnitary_val, star_exp,
    Matrix.star_eq_conjTranspose, quadGen_conjTranspose, hM, quadGen_neg]
  exact h.exp_quadGen_conj M A

end AbstractCAR

section ConcreteFock

variable {α : Type} [LinearOrder α] [Fintype α]

/-- Occupation basis of the full fermionic Fock space over finite mode set `α`. -/
abbrev Fock (α : Type) := Finset α

/-- Jordan–Wigner parity sign for mode `a` on occupation configuration `S`. -/
def jwSign (a : α) (S : Fock α) : ℂ :=
  (-1 : ℂ) ^ (S.filter (fun b => b < a)).card

omit [Fintype α] in
theorem jwSign_sq (a : α) (S : Fock α) : jwSign a S * jwSign a S = 1 := by
  rw [jwSign, ← pow_add, ← two_mul, pow_mul]
  norm_num

omit [Fintype α] in
theorem jwSign_star (a : α) (S : Fock α) : star (jwSign a S) = jwSign a S := by
  simp [jwSign]

omit [Fintype α] in
theorem jwSign_insert_self (a : α) (S : Fock α) :
    jwSign a (insert a S) = jwSign a S := by
  unfold jwSign
  congr 2
  ext b
  simp only [mem_filter, mem_insert]
  exact ⟨fun ⟨h, hlt⟩ => ⟨h.resolve_left (ne_of_lt hlt), hlt⟩, fun ⟨hb, hlt⟩ => ⟨Or.inr hb, hlt⟩⟩

omit [Fintype α] in
theorem jwSign_erase_self (a : α) (S : Fock α) :
    jwSign a (S.erase a) = jwSign a S := by
  unfold jwSign
  congr 2
  ext b
  simp only [mem_filter, mem_erase]
  exact ⟨fun ⟨⟨_, hb⟩, hlt⟩ => ⟨hb, hlt⟩, fun ⟨hb, hlt⟩ => ⟨⟨ne_of_lt hlt, hb⟩, hlt⟩⟩

omit [Fintype α] in
theorem jwSign_insert_of_lt {a b : α} (hab : a < b) {S : Fock α} (ha : a ∉ S) :
    jwSign b (insert a S) = -jwSign b S := by
  unfold jwSign
  have hf : (insert a S).filter (· < b) = insert a (S.filter (· < b)) := by
    ext x
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨rfl | hx, hlt⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, hlt⟩
    · rintro (rfl | ⟨hx, hlt⟩)
      · exact ⟨Or.inl rfl, hab⟩
      · exact ⟨Or.inr hx, hlt⟩
  rw [hf, card_insert_of_notMem (by simp [ha]), pow_succ]
  ring

omit [Fintype α] in
theorem jwSign_insert_of_gt {a b : α} (hba : b < a) (S : Fock α) :
    jwSign b (insert a S) = jwSign b S := by
  unfold jwSign
  congr 2
  ext x
  simp only [mem_filter, mem_insert]
  constructor
  · rintro ⟨rfl | hx, hlt⟩
    · exact absurd (lt_trans hba hlt) (lt_irrefl b)
    · exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩
    exact ⟨Or.inr hx, hlt⟩

/-- Concrete annihilation matrix on `Op (Fock α)`. -/
def cOp (a : α) : Op (Fock α) :=
  Matrix.of fun S T => if a ∉ S ∧ T = insert a S then jwSign a S else 0

/-- Concrete creation matrix on `Op (Fock α)`. -/
def cdagOp (a : α) : Op (Fock α) := (cOp a)ᴴ

omit [Fintype α] in
theorem cOp_apply (a : α) (S T : Fock α) :
    cOp a S T = if a ∉ S ∧ T = insert a S then jwSign a S else 0 := rfl

omit [Fintype α] in
theorem cdagOp_apply (a : α) (S T : Fock α) :
    cdagOp a S T = if a ∈ S ∧ T = S.erase a then jwSign a S else 0 := by
  rw [cdagOp, Matrix.conjTranspose_apply, cOp_apply]
  split_ifs with h1 h2 h2
  · rcases h1 with ⟨haT, rfl⟩
    rw [jwSign_star, jwSign_insert_self]
  · exfalso
    rcases h1 with ⟨haT, rfl⟩
    exact h2 ⟨mem_insert_self a T, (erase_insert haT).symm⟩
  · exfalso
    rcases h2 with ⟨haS, rfl⟩
    exact h1 ⟨notMem_erase a S, (insert_erase haS).symm⟩
  · exact star_zero _

omit [Fintype α] in
theorem entryConj_cOp (a : α) : entryConj (cOp a) = cOp a := by
  ext S T
  rw [entryConj_apply, cOp_apply]
  split_ifs <;> simp [jwSign_star]

omit [Fintype α] in
theorem entryConj_cdagOp (a : α) : entryConj (cdagOp a) = cdagOp a := by
  rw [cdagOp, entryConj_conjTranspose, entryConj_cOp]

theorem cOp_mul_cOp_apply (a b : α) (S U : Fock α) :
    (cOp a * cOp b) S U =
      if a ∉ S ∧ b ∉ insert a S ∧ U = insert b (insert a S) then
        jwSign a S * jwSign b (insert a S)
      else 0 := by
  rw [Matrix.mul_apply]
  simp only [cOp_apply]
  by_cases ha : a ∉ S
  · have hsum :
        (∑ T : Fock α,
          (if a ∉ S ∧ T = insert a S then jwSign a S else 0) *
          (if b ∉ T ∧ U = insert b T then jwSign b T else 0)) =
        jwSign a S * (if b ∉ insert a S ∧ U = insert b (insert a S) then
          jwSign b (insert a S) else 0) := by
      rw [Finset.sum_eq_single (insert a S)]
      · simp [ha]
      · intro T _ hne
        simp [ha, hne]
      · intro h; exact absurd (mem_univ _) h
    rw [hsum]
    split_ifs <;> simp_all
  · simp [ha]

theorem cOp_mul_cdagOp_apply (a b : α) (S U : Fock α) :
    (cOp a * cdagOp b) S U =
      if a ∉ S ∧ b ∈ insert a S ∧ U = (insert a S).erase b then
        jwSign a S * jwSign b (insert a S)
      else 0 := by
  rw [Matrix.mul_apply]
  simp only [cOp_apply, cdagOp_apply]
  by_cases ha : a ∉ S
  · have hsum :
        (∑ T : Fock α,
          (if a ∉ S ∧ T = insert a S then jwSign a S else 0) *
          (if b ∈ T ∧ U = T.erase b then jwSign b T else 0)) =
        jwSign a S * (if b ∈ insert a S ∧ U = (insert a S).erase b then
          jwSign b (insert a S) else 0) := by
      rw [Finset.sum_eq_single (insert a S)]
      · simp [ha]
      · intro T _ hne
        simp [ha, hne]
      · intro h; exact absurd (mem_univ _) h
    rw [hsum]
    split_ifs <;> simp_all
  · simp [ha]

theorem cdagOp_mul_cOp_apply (a b : α) (S U : Fock α) :
    (cdagOp b * cOp a) S U =
      if b ∈ S ∧ a ∉ S.erase b ∧ U = insert a (S.erase b) then
        jwSign b S * jwSign a (S.erase b)
      else 0 := by
  rw [Matrix.mul_apply]
  simp only [cOp_apply, cdagOp_apply]
  by_cases hb : b ∈ S
  · have hsum :
        (∑ T : Fock α,
          (if b ∈ S ∧ T = S.erase b then jwSign b S else 0) *
          (if a ∉ T ∧ U = insert a T then jwSign a T else 0)) =
        jwSign b S * (if a ∉ S.erase b ∧ U = insert a (S.erase b) then
          jwSign a (S.erase b) else 0) := by
      rw [Finset.sum_eq_single (S.erase b)]
      · simp [hb]
      · intro T _ hne
        simp [hb, hne]
      · intro h; exact absurd (mem_univ _) h
    rw [hsum]
    split_ifs <;> simp_all
  · simp [hb]

/-- Exact CAR algebra for the concrete Fock-space annihilation matrices. -/
theorem concrete_car : CARFamily (cOp (α := α)) := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · ext S U
    simp only [Matrix.add_apply, Matrix.zero_apply, cOp_mul_cOp_apply]
    by_cases hab : a = b
    · subst hab
      simp
    · have hcond :
          (a ∉ S ∧ b ∉ insert a S ∧ U = insert b (insert a S)) ↔
          (b ∉ S ∧ a ∉ insert b S ∧ U = insert a (insert b S)) := by
        simp only [mem_insert, not_or]
        constructor
        · rintro ⟨ha, ⟨_, hb⟩, rfl⟩
          exact ⟨hb, ⟨hab, ha⟩, insert_comm b a S⟩
        · rintro ⟨hb, ⟨_, ha⟩, rfl⟩
          exact ⟨ha, ⟨Ne.symm hab, hb⟩, insert_comm a b S⟩
      split_ifs with h1 h2 h2
      · have ha : a ∉ S := h1.1
        have hb : b ∉ S := h2.1
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · rw [jwSign_insert_of_lt hlt ha, jwSign_insert_of_gt hlt S]
          ring
        · rw [jwSign_insert_of_gt hgt S, jwSign_insert_of_lt hgt hb]
          ring
      · exact absurd (hcond.mp h1) h2
      · exact absurd (hcond.mpr h2) h1
      · exact add_zero 0
  · ext S U
    simp only [Matrix.add_apply]
    change (cOp a * cdagOp b) S U + (cdagOp b * cOp a) S U =
      (if a = b then (1 : Op (Fock α)) else 0) S U
    rw [cOp_mul_cdagOp_apply, cdagOp_mul_cOp_apply]
    by_cases hab : a = b
    · subst hab
      simp only [ite_true, Matrix.one_apply, mem_insert_self, true_and, notMem_erase,
        not_false_eq_true]
      split_ifs with h1 h2 h3 h3 h2 h3 h3
      · exact absurd h2.1 h1.1
      · exact absurd h2.1 h1.1
      · rw [add_zero, jwSign_insert_self, jwSign_sq]
      · exfalso
        exact h3 (by rw [h1.2, erase_insert h1.1])
      · rw [zero_add, jwSign_erase_self, jwSign_sq]
      · exfalso
        exact h3 (by rw [h2.2, insert_erase h2.1])
      · exfalso
        subst h3
        by_cases ha : a ∈ S
        · exact h2 ⟨ha, (insert_erase ha).symm⟩
        · exact h1 ⟨ha, (erase_insert ha).symm⟩
      · exact add_zero 0
    · simp only [hab, ite_false, Matrix.zero_apply]
      have hie : (insert a S).erase b = insert a (S.erase b) := by
        ext x
        simp only [mem_erase, mem_insert]
        constructor
        · rintro ⟨hxb, rfl | hx⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxb, hx⟩
        · rintro (rfl | ⟨hxb, hx⟩)
          · exact ⟨hab, Or.inl rfl⟩
          · exact ⟨hxb, Or.inr hx⟩
      have hcond :
          (a ∉ S ∧ b ∈ insert a S ∧ U = (insert a S).erase b) ↔
          (b ∈ S ∧ a ∉ S.erase b ∧ U = insert a (S.erase b)) := by
        simp only [mem_insert, mem_erase, not_and, hie]
        constructor
        · rintro ⟨ha, rfl | hb, rfl⟩
          · exact absurd rfl hab
          · exact ⟨hb, fun _ => ha, rfl⟩
        · rintro ⟨hb, ha', rfl⟩
          have ha : a ∉ S := ha' hab
          exact ⟨ha, Or.inr hb, rfl⟩
      split_ifs with h1 h2 h2
      · have ha : a ∉ S := h1.1
        have hb : b ∈ S := h2.1
        have hS : S = insert b (S.erase b) := (insert_erase hb).symm
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · rw [jwSign_insert_of_lt hlt ha]
          have hja : jwSign a (S.erase b) = jwSign a S := by
            conv_rhs => rw [hS]
            exact (jwSign_insert_of_gt hlt (S.erase b)).symm
          rw [hja]
          ring
        · rw [jwSign_insert_of_gt hgt S]
          have hja : jwSign a S = -jwSign a (S.erase b) := by
            conv_lhs => rw [hS]
            exact jwSign_insert_of_lt hgt (notMem_erase b S)
          rw [hja]
          ring
      · exact absurd (hcond.mp h1) h2
      · exact absurd (hcond.mpr h2) h1
      · exact add_zero 0

#print axioms concrete_car
#print axioms CARFamily.exp_quadGen_conj
#print axioms CARFamily.norm_bilin_le_one
end ConcreteFock

end Hubbard.Ward.Weak
