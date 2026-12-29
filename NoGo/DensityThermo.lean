module

public import NoGo.ThermoHessian
public import NoGo.DensityStrip
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Real finite-volume grand-canonical thermodynamics (§6)

This module derives all finite-volume thermodynamic properties directly from
Hermitian matrices on a finite-dimensional Hilbert space `ι`:
* trace-exponential monotonicity and `β`-free perturbation Lipschitz bound in `t'`;
* exact Gibbs entropy derivative `∂_T p = S / V ∈ [0, log(|ι|) / V]` and the
  uniform `log 4` temperature Lipschitz constant for full spinful Fock space;
* exact first and second `μ`-derivatives via the Duhamel inner product,
  strict convexity in `μ`, and unique `μ_L` realizing every mean density
  `1 - δ ∈ (0, 2)`;
* evenness at `t' = 0` from a unitary particle-hole involution;
* verification that finite-dimensional Gibbs states satisfy `IsKMS`.
-/

noncomputable section
namespace Hubbard.Density
open NormedSpace Matrix Finset Filter Set Topology Hubbard.Ward.Spectral
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section Helpers

abbrev diagR (k : ι → ℝ) : Op ι := Hubbard.Ward.Spectral.diag k

omit [Fintype ι] [DecidableEq ι] in
lemma rsmul_eq_csmul (r : ℝ) (A : Op ι) : r • A = (r : ℂ) • A :=
  (IsScalarTower.algebraMap_smul ℂ r A).symm

lemma spectral_eq {A : Op ι} (hA : A.IsHermitian) :
    A = adjointBy hA.eigenvectorUnitary (diagR hA.eigenvalues) :=
  hA.spectral_theorem

lemma adjointBy_rsmul (U : unitary (Op ι)) (r : ℝ) (A : Op ι) :
    adjointBy U (r • A) = r • adjointBy U A := by
  rw [rsmul_eq_csmul, rsmul_eq_csmul, map_smul]

omit [Fintype ι] [DecidableEq ι] in
lemma isHermitian_rsmul {A : Op ι} (hA : A.IsHermitian) (r : ℝ) :
    (r • A).IsHermitian := by
  change (r • A)ᴴ = r • A
  rw [rsmul_eq_csmul, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

lemma isHermitian_adjointBy_symm (U : unitary (Op ι)) {A : Op ι} (hA : A.IsHermitian) :
    ((adjointBy U).symm A).IsHermitian := by
  change ((U : Op ι)ᴴ * A * (U : Op ι))ᴴ = (U : Op ι)ᴴ * A * (U : Op ι)
  simp [Matrix.mul_assoc, hA.eq]

omit [Fintype ι] in
lemma rsmul_diagR (r : ℝ) (k : ι → ℝ) :
    r • diagR k = diagR (fun i => r * k i) := by
  ext i j
  rw [rsmul_eq_csmul]
  by_cases h : i = j
  · subst h; simp [diagR, Hubbard.Ward.Spectral.diag]
  · simp [diagR, Hubbard.Ward.Spectral.diag, h]

omit [Fintype ι] in
lemma rsmul_one_eq_diagR (c : ℝ) :
    c • (1 : Op ι) = diagR (fun _ => c) := by
  ext i j
  rw [rsmul_eq_csmul]
  by_cases h : i = j
  · subst h; simp [diagR, Hubbard.Ward.Spectral.diag]
  · simp [diagR, Hubbard.Ward.Spectral.diag, h]

end Helpers

section TraceExp

/-- Real partition function `Re(Tr(exp A))`. For Hermitian `A`, `Tr(exp A)` is
real and strictly positive. -/
def partOp (A : Op ι) : ℝ := (trace (exp A)).re

lemma partOp_diagR (k : ι → ℝ) : partOp (diagR k) = Z k := by
  rw [partOp, diagR, trace_diag, Complex.ofReal_re]

lemma partOp_adjointBy (U : unitary (Op ι)) (A : Op ι) :
    partOp (adjointBy U A) = partOp A := by
  rw [partOp, exp_adjointBy, tr_adjointBy, partOp]

lemma partOp_pos [Nonempty ι] {A : Op ι} (hA : A.IsHermitian) :
    0 < partOp A := by
  rw [spectral_eq hA, partOp_adjointBy, partOp_diagR]
  exact Z_pos _

lemma partOp_add_smul_one (A : Op ι) (c : ℝ) :
    partOp (A + c • (1 : Op ι)) = Real.exp c * partOp A := by
  let +nondep : NormedAlgebra ℚ (Op ι) := NormedAlgebra.restrictScalars ℚ ℝ (Op ι)
  have hcomm : Commute A (c • (1 : Op ι)) := (Commute.one_right A).smul_right c
  have hexp1 : exp (c • (1 : Op ι)) = (Real.exp c : ℂ) • (1 : Op ι) := by
    rw [rsmul_one_eq_diagR, diagR, diag_exp]
    ext i j
    by_cases h : i = j
    · subst h; simp [Hubbard.Ward.Spectral.diag]
    · simp [Hubbard.Ward.Spectral.diag, h]
  rw [partOp, NormedSpace.exp_add_of_commute hcomm, hexp1, mul_smul_comm, mul_one,
    trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, partOp]

lemma trace_mul_exp_nonneg_of_posSemidef {A B : Op ι} (hA : A.IsHermitian)
    (hB : B.PosSemidef) : 0 ≤ (trace (B * exp A)).re := by
  let U := hA.eigenvectorUnitary
  let k := hA.eigenvalues
  let X : Op ι := (adjointBy U).symm B
  have hXeq : X = (U : Op ι)ᴴ * B * (U : Op ι) := rfl
  have hXpsd : X.PosSemidef := by
    rw [hXeq]
    exact hB.conjTranspose_mul_mul_same (U : Op ι)
  have htr : trace (B * exp A) = trace (X * exp (diagR k)) := by
    have hA' : A = adjointBy U (diagR k) := spectral_eq hA
    have hB' : B = adjointBy U X := (StarAlgEquiv.apply_symm_apply _ _).symm
    rw [hA', hB', exp_adjointBy, ← map_mul, tr_adjointBy]
  rw [htr, diagR, diag_exp]
  simp only [trace, Matrix.diag_apply, Hubbard.Ward.Spectral.diag, mul_diagonal,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  refine sum_nonneg fun i _ => mul_nonneg ?_ (Real.exp_pos _).le
  have hdi : 0 ≤ X i i := hXpsd.diag_nonneg
  exact (Complex.nonneg_iff.mp hdi).1

/-- Monotonicity of `Tr(exp A)` in the Loewner positive-semidefinite order. -/
theorem partOp_mono_posSemidef {A B : Op ι} (hA : A.IsHermitian) (hB : B.PosSemidef) :
    partOp A ≤ partOp (A + B) := by
  let f : ℝ → ℝ := fun s => partOp (A + s • B)
  have hderiv : ∀ s : ℝ, HasDerivAt f ((trace (B * exp (A + s • B))).re) s := by
    intro s
    have hpath : HasDerivAt (fun t : ℝ => A + t • B) B s := by
      simpa using ((hasDerivAt_id' s).smul_const B).const_add A
    have hh : (A + s • B).IsHermitian := hA.add (isHermitian_rsmul hB.isHermitian s)
    exact real_deriv (trace_exp_hasDeriv hpath hh)
  have hmono : Monotone f := by
    refine monotone_of_deriv_nonneg (fun s => (hderiv s).differentiableAt) fun s => ?_
    rw [(hderiv s).deriv]
    exact trace_mul_exp_nonneg_of_posSemidef (hA.add (isHermitian_rsmul hB.isHermitian s)) hB
  have h01 := hmono (zero_le_one : (0 : ℝ) ≤ 1)
  simpa [f] using h01

lemma norm_one_op_le : ‖(1 : Op ι)‖ ≤ 1 := by
  have hsq : ‖(1 : Op ι)‖ * ‖(1 : Op ι)‖ = ‖(1 : Op ι)‖ := by
    have h := (CStarRing.norm_star_mul_self (x := (1 : Op ι))).symm
    simpa using h
  nlinarith [norm_nonneg (1 : Op ι)]

lemma norm_unitary_le_one (U : unitary (Op ι)) : ‖(U : Op ι)‖ ≤ 1 := by
  have hsq : ‖(U : Op ι)‖ * ‖(U : Op ι)‖ = ‖star (U : Op ι) * (U : Op ι)‖ :=
    (CStarRing.norm_star_mul_self (x := (U : Op ι))).symm
  rw [U.property.1] at hsq
  have h1 : ‖(1 : Op ι)‖ ≤ 1 := norm_one_op_le
  nlinarith [norm_nonneg (U : Op ι)]

lemma norm_eigenvalue_le_norm {B : Op ι} (hB : B.IsHermitian) (i : ι) :
    |hB.eigenvalues i| ≤ ‖B‖ := by
  let U := hB.eigenvectorUnitary
  have hd : diagR hB.eigenvalues = star (U : Op ι) * B * (U : Op ι) := by
    have h := congrArg (adjointBy U).symm (spectral_eq hB)
    rw [StarAlgEquiv.symm_apply_apply] at h
    exact h.symm
  have h1 : |hB.eigenvalues i| = ‖diagR hB.eigenvalues i i‖ := by
    simp [diagR, Hubbard.Ward.Spectral.diag, Complex.norm_real]
  rw [h1]
  have hu := norm_unitary_le_one U
  have hbn := norm_nonneg B
  calc ‖diagR hB.eigenvalues i i‖ ≤ ‖diagR hB.eigenvalues‖ :=
        Matrix.norm_apply_le_l2_opNorm _ i i
    _ = ‖star (U : Op ι) * B * (U : Op ι)‖ := by rw [hd]
    _ ≤ ‖star (U : Op ι)‖ * ‖B‖ * ‖(U : Op ι)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = ‖(U : Op ι)‖ * ‖B‖ * ‖(U : Op ι)‖ := by rw [norm_star]
    _ ≤ 1 * ‖B‖ * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hu hbn) hu (norm_nonneg _) (by positivity)
    _ = ‖B‖ := by ring

omit [Fintype ι] in
lemma posSemidef_diagR_of_nonneg {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (diagR d).PosSemidef := by
  rw [diagR, Hubbard.Ward.Spectral.diag]
  exact Matrix.PosSemidef.diagonal fun i => Complex.nonneg_iff.mpr ⟨hd i, rfl⟩

lemma posSemidef_adjointBy (U : unitary (Op ι)) {X : Op ι} (hX : X.PosSemidef) :
    (adjointBy U X).PosSemidef := by
  have heq : adjointBy U X = (star (U : Op ι))ᴴ * X * star (U : Op ι) := by
    change (U : Op ι) * X * star (U : Op ι) = _
    rw [show (star (U : Op ι))ᴴ = (U : Op ι) from Matrix.conjTranspose_conjTranspose _]
  rw [heq]
  exact hX.conjTranspose_mul_mul_same (star (U : Op ι))

lemma norm_smul_one_sub_posSemidef {B : Op ι} (hB : B.IsHermitian) {M : ℝ} (hM : ‖B‖ ≤ M) :
    (M • (1 : Op ι) - B).PosSemidef := by
  let U := hB.eigenvectorUnitary
  let e := hB.eigenvalues
  have hB' : B = adjointBy U (diagR e) := spectral_eq hB
  have h1 : M • (1 : Op ι) = adjointBy U (diagR (fun _ => M)) := by
    rw [← rsmul_one_eq_diagR, adjointBy_rsmul, map_one]
  have hsub : diagR (fun _ : ι => M) - diagR e = diagR (fun i => M - e i) := by
    ext i j; by_cases h : i = j
    · subst h; simp [diagR, Hubbard.Ward.Spectral.diag]
    · simp [diagR, Hubbard.Ward.Spectral.diag, h]
  have heq : M • (1 : Op ι) - B = adjointBy U (diagR (fun i => M - e i)) := by
    rw [h1, hB', ← map_sub, hsub]
  rw [heq]
  refine posSemidef_adjointBy U (posSemidef_diagR_of_nonneg fun i => ?_)
  have hi := (abs_le.mp ((norm_eigenvalue_le_norm hB i).trans hM)).2
  dsimp [e]; linarith

/-- Operator-norm Lipschitz bound on `log Tr(exp A)` for Hermitian matrices. -/
theorem abs_log_partOp_sub_le [Nonempty ι] {A B : Op ι} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {M : ℝ} (hM : ‖B‖ ≤ M) :
    |Real.log (partOp (A + B)) - Real.log (partOp A)| ≤ M := by
  have h1 : (M • (1 : Op ι) - B).PosSemidef := norm_smul_one_sub_posSemidef hB hM
  have h2 : (M • (1 : Op ι) + B).PosSemidef := by
    simpa [sub_neg_eq_add] using
      norm_smul_one_sub_posSemidef hB.neg (by rwa [norm_neg])
  have hupper : partOp (A + B) ≤ Real.exp M * partOp A := by
    have hm := partOp_mono_posSemidef (hA.add hB) h1
    rw [show A + B + (M • (1 : Op ι) - B) = A + M • (1 : Op ι) by abel,
      partOp_add_smul_one] at hm
    exact hm
  have hlower : Real.exp (-M) * partOp A ≤ partOp (A + B) := by
    have hm := partOp_mono_posSemidef (hA.add (isHermitian_rsmul Matrix.isHermitian_one (-M))) h2
    rw [show A + (-M) • (1 : Op ι) + (M • (1 : Op ι) + B) = A + B by
          rw [neg_smul]; abel,
      partOp_add_smul_one] at hm
    exact hm
  have hpa : 0 < partOp A := partOp_pos hA
  have hpab : 0 < partOp (A + B) := partOp_pos (hA.add hB)
  rw [abs_le]
  constructor
  · have hl := Real.log_le_log (mul_pos (Real.exp_pos _) hpa) hlower
    rw [Real.log_mul (Real.exp_pos _).ne' hpa.ne', Real.log_exp] at hl
    linarith
  · have hu := Real.log_le_log hpab hupper
    rw [Real.log_mul (Real.exp_pos _).ne' hpa.ne', Real.log_exp] at hu
    linarith

end TraceExp

section PressureDefinitions

/-- Finite-volume pressure `p(T) = (T / V) * log Tr(exp(-H / T))`. -/
def pressure (V : ℝ) (H : Op ι) (T : ℝ) : ℝ :=
  (T / V) * Real.log (partOp ((-(1 / T)) • H))

/-- Grand-canonical pressure `p(T, μ, t')` for `H(μ, t') = H₀ + t' D - μ N`. -/
def gcPressure (V : ℝ) (H₀ D N : Op ι) (T μ t' : ℝ) : ℝ :=
  pressure V (H₀ + t' • D - μ • N) T

/-- Gibbs expectation value `⟨B⟩_A = Re(Tr(B exp A)) / Re(Tr(exp A))`. -/
def gibbsExp (A B : Op ι) : ℝ :=
  (trace (B * exp A)).re / partOp A

/-- Mean centered charge per site `⟨N⟩ / V` at `(T, μ)` for Hamiltonian `H - μ N`. -/
def meanCharge (V : ℝ) (H N : Op ι) (T μ : ℝ) : ℝ :=
  gibbsExp ((-(1 / T)) • (H - μ • N)) N / V

/-- Exact `β`-free perturbation Lipschitz bound in `t'` (§6):
`|p(T, μ, t'₁) - p(T, μ, t'₂)| ≤ (‖D‖ / V) * |t'₁ - t'₂|`. -/
theorem gcPressure_lip_pert [Nonempty ι] {V T : ℝ} (hV : 0 < V) (hT : 0 < T)
    {H₀ D N : Op ι} (hH₀ : H₀.IsHermitian) (hD : D.IsHermitian) (hN : N.IsHermitian)
    (μ t'₁ t'₂ : ℝ) :
    |gcPressure V H₀ D N T μ t'₁ - gcPressure V H₀ D N T μ t'₂| ≤
      (‖D‖ / V) * |t'₁ - t'₂| := by
  let A : Op ι := (-(1 / T)) • (H₀ + t'₂ • D - μ • N)
  let B : Op ι := (-(t'₁ - t'₂) / T) • D
  have hA : A.IsHermitian :=
    isHermitian_rsmul ((hH₀.add (isHermitian_rsmul hD t'₂)).sub (isHermitian_rsmul hN μ)) _
  have hB : B.IsHermitian := isHermitian_rsmul hD _
  have hAB : (-(1 / T)) • (H₀ + t'₁ • D - μ • N) = A + B := by
    simp only [A, B, smul_add, smul_sub, smul_smul]
    have hcoeff : -(1 / T) * t'₁ = -(1 / T) * t'₂ + -(t'₁ - t'₂) / T := by ring
    rw [hcoeff, add_smul]
    abel
  have hnorm : ‖B‖ ≤ (|t'₁ - t'₂| / T) * ‖D‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hT]
  have hlog := abs_log_partOp_sub_le hA hB hnorm
  rw [gcPressure, gcPressure, pressure, pressure, hAB, ← mul_sub, abs_mul,
    abs_of_pos (div_pos hT hV)]
  calc (T / V) * |Real.log (partOp (A + B)) - Real.log (partOp A)|
      ≤ (T / V) * ((|t'₁ - t'₂| / T) * ‖D‖) :=
        mul_le_mul_of_nonneg_left hlog (div_pos hT hV).le
    _ = (‖D‖ / V) * |t'₁ - t'₂| := by field_simp

/-- Evenness in `μ` at `t' = 0` from a unitary particle-hole involution. -/
theorem gcPressure_even_of_unitary {V : ℝ} {H₀ D N : Op ι}
    (U : unitary (Op ι)) (hH₀ : adjointBy U H₀ = H₀) (hN : adjointBy U N = -N)
    (T μ : ℝ) :
    gcPressure V H₀ D N T (-μ) 0 = gcPressure V H₀ D N T μ 0 := by
  simp only [gcPressure, pressure, zero_smul, add_zero]
  have heq : adjointBy U ((-(1 / T)) • (H₀ - μ • N)) = (-(1 / T)) • (H₀ - (-μ) • N) := by
    rw [adjointBy_rsmul, map_sub, adjointBy_rsmul, hH₀, hN, smul_neg, ← neg_smul]
  rw [← heq, partOp_adjointBy]

end PressureDefinitions

section TemperatureLipschitz

omit [DecidableEq ι] in
/-- Shannon/Gibbs entropy `S(p) = ∑ i, p i * (-log (p i))` of a positive
probability vector on a finite set `ι` lies in `[0, log |ι|]`. -/
lemma gibbs_entropy_bounds [Nonempty ι] {p : ι → ℝ} (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1) :
    0 ≤ ∑ i, p i * (-Real.log (p i)) ∧
      ∑ i, p i * (-Real.log (p i)) ≤ Real.log (Fintype.card ι : ℝ) := by
  have hle1 : ∀ i, p i ≤ 1 := fun i => by
    rw [← hsum]
    exact single_le_sum (f := p) (fun j _ => (hp j).le) (mem_univ i)
  constructor
  · refine sum_nonneg fun i _ => mul_nonneg (hp i).le ?_
    linarith [Real.log_nonpos (hp i).le (hle1 i)]
  · have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
    have hterm : ∀ i, p i * (-Real.log (p i)) - p i * Real.log (Fintype.card ι : ℝ) ≤
        1 / (Fintype.card ι : ℝ) - p i := by
      intro i
      have hpos : 0 < 1 / ((Fintype.card ι : ℝ) * p i) :=
        div_pos one_pos (mul_pos hd (hp i))
      have hlog := Real.log_le_sub_one_of_pos hpos
      rw [one_div, Real.log_inv, Real.log_mul hd.ne' (hp i).ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (hp i).le
      have hsimp : p i * (((Fintype.card ι : ℝ) * p i)⁻¹ - 1) =
          1 / (Fintype.card ι : ℝ) - p i := by
        field_simp [(hp i).ne', hd.ne']
      linarith
    have hsum_le := sum_le_sum (s := univ) (fun i _ => hterm i)
    rw [sum_sub_distrib, ← sum_mul, hsum, one_mul, sum_sub_distrib, sum_const,
      card_univ, nsmul_eq_mul, hsum, mul_one_div_cancel hd.ne', sub_self] at hsum_le
    linarith

/-- Exact temperature derivative of finite-volume pressure equals Gibbs entropy
per unit volume `S(ρ_T) / V ∈ [0, log(|ι|) / V]`. -/
theorem pressure_hasDerivAt_temp [Nonempty ι] {V T : ℝ} (hV : 0 < V) (hT : 0 < T)
    {H : Op ι} (hH : H.IsHermitian) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ Real.log (Fintype.card ι : ℝ) / V ∧
      HasDerivAt (pressure V H) s T := by
  let U := hH.eigenvectorUnitary
  let e := hH.eigenvalues
  have hH' : H = adjointBy U (diagR e) := spectral_eq hH
  have hpeq : ∀ t : ℝ, pressure V H t = (t / V) * Real.log (∑ i, Real.exp (-e i / t)) := by
    intro t
    have hAt : (-(1 / t)) • H = adjointBy U (diagR (fun i => -e i / t)) := by
      rw [hH', ← adjointBy_rsmul, rsmul_diagR]
      congr 1; ext i; ring
    rw [pressure, hAt, partOp_adjointBy, partOp_diagR, Z]
  let zfun : ℝ → ℝ := fun t => ∑ i, Real.exp (-e i / t)
  have hz_pos : 0 < zfun T := sum_pos (fun i _ => Real.exp_pos _) univ_nonempty
  have hz_deriv : HasDerivAt zfun (∑ i, Real.exp (-e i / T) * (e i / T ^ 2)) T := by
    have hterm (i : ι) :
        HasDerivAt (fun t : ℝ => Real.exp (-e i / t)) (Real.exp (-e i / T) * (e i / T ^ 2)) T := by
      have hdiv : HasDerivAt (fun t : ℝ => -e i / t) (e i / T ^ 2) T := by
        have h := (hasDerivAt_const T (-e i)).div (hasDerivAt_id' T) hT.ne'
        have heq : ((fun _ : ℝ => -e i) / fun x => x) = fun t => -e i / t := rfl
        rw [heq] at h
        simpa [zero_mul, sub_neg_eq_add] using h
      simpa using hdiv.exp
    simpa [zfun] using HasDerivAt.fun_sum (u := univ) (fun i _ => hterm i)
  have hlog_deriv : HasDerivAt (fun t => Real.log (zfun t))
      ((∑ i, Real.exp (-e i / T) * (e i / T ^ 2)) / zfun T) T :=
    hz_deriv.log hz_pos.ne'
  have hprod : HasDerivAt (fun t => t * Real.log (zfun t))
      (1 * Real.log (zfun T) + T * ((∑ i, Real.exp (-e i / T) * (e i / T ^ 2)) / zfun T)) T :=
    (hasDerivAt_id' T).mul hlog_deriv
  have hdivV : HasDerivAt (fun t => (t / V) * Real.log (zfun t))
      ((1 * Real.log (zfun T) + T * ((∑ i, Real.exp (-e i / T) * (e i / T ^ 2)) / zfun T)) / V) T := by
    simpa only [div_mul_eq_mul_div] using hprod.div_const V
  let p : ι → ℝ := fun i => Real.exp (-e i / T) / zfun T
  have hp_pos : ∀ i, 0 < p i := fun i => div_pos (Real.exp_pos _) hz_pos
  have hp_sum : ∑ i, p i = 1 := by
    simp only [p, ← sum_div, zfun]
    exact div_self hz_pos.ne'
  have hent_eq :
      1 * Real.log (zfun T) + T * ((∑ i, Real.exp (-e i / T) * (e i / T ^ 2)) / zfun T) =
      ∑ i, p i * (-Real.log (p i)) := by
    have hlogp (i : ι) : -Real.log (p i) = e i / T + Real.log (zfun T) := by
      simp only [p, Real.log_div (Real.exp_pos _).ne' hz_pos.ne', Real.log_exp]
      ring
    simp_rw [hlogp, mul_add, sum_add_distrib, ← sum_mul, hp_sum, one_mul]
    rw [add_comm]
    congr 1
    rw [mul_div_assoc', mul_sum, sum_div]
    refine sum_congr rfl fun i _ => ?_
    dsimp [p]
    field_simp [hT.ne', hz_pos.ne']
  obtain ⟨hS0, hSmax⟩ := gibbs_entropy_bounds hp_pos hp_sum
  refine ⟨(∑ i, p i * (-Real.log (p i))) / V, div_nonneg hS0 hV.le,
    div_le_div_of_nonneg_right hSmax hV.le, ?_⟩
  rw [show pressure V H = fun t => (t / V) * Real.log (zfun t) from funext hpeq]
  rwa [hent_eq] at hdivV

/-- Uniform temperature Lipschitz bound on `(0, ∞)` with constant `log(|ι|) / V`,
independent of the Hamiltonian `H`, chemical potential `μ`, and `t'`. -/
theorem pressure_lip_temp [Nonempty ι] {V : ℝ} (hV : 0 < V) (H : Op ι) (hH : H.IsHermitian)
    {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    |pressure V H T₁ - pressure V H T₂| ≤
      (Real.log (Fintype.card ι : ℝ) / V) * |T₁ - T₂| := by
  let f' : ℝ → ℝ := fun T =>
    if h : 0 < T then (pressure_hasDerivAt_temp hV h hH).choose else 0
  have hderiv : ∀ T ∈ Ioi (0 : ℝ), HasDerivWithinAt (pressure V H) (f' T) (Ioi 0) T := by
    intro T hT
    have hT' : 0 < T := hT
    have hfT : f' T = (pressure_hasDerivAt_temp hV hT' hH).choose := by
      simp [f', hT']
    rw [hfT]
    exact (pressure_hasDerivAt_temp hV hT' hH).choose_spec.2.2.hasDerivWithinAt
  have hnorm : ∀ T ∈ Ioi (0 : ℝ), ‖f' T‖ ≤ Real.log (Fintype.card ι : ℝ) / V := by
    intro T hT
    have hT' : 0 < T := hT
    have hfT : f' T = (pressure_hasDerivAt_temp hV hT' hH).choose := by
      simp [f', hT']
    rw [hfT, Real.norm_eq_abs]
    have hsp := (pressure_hasDerivAt_temp hV hT' hH).choose_spec
    rw [abs_of_nonneg hsp.1]
    exact hsp.2.1
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hnorm
    (convex_Ioi 0) hT₂ hT₁
  simpa only [Real.norm_eq_abs] using h

/-- For a full spinful Fock space of dimension `4^V`, the temperature Lipschitz
constant is identically `log 4`, independent of volume and Hamiltonian. -/
theorem pressure_lip_temp_log4 [Nonempty ι] {n : ℕ} (hn : 0 < n)
    (hcard : Fintype.card ι = 4 ^ n) (H : Op ι) (hH : H.IsHermitian)
    {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    |pressure (n : ℝ) H T₁ - pressure (n : ℝ) H T₂| ≤ Real.log 4 * |T₁ - T₂| := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h := pressure_lip_temp hnR H hH hT₁ hT₂
  have hlog : Real.log (Fintype.card ι : ℝ) / (n : ℝ) = Real.log 4 := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_div_cancel_left₀ _ hnR.ne']
  rwa [hlog] at h

end TemperatureLipschitz

section ChemicalPotential

/-- First derivative of finite-volume pressure in `μ` equals mean centered
charge `⟨N⟩ / V`. -/
theorem pressure_hasDerivAt_mu [Nonempty ι] {V T : ℝ} (hV : 0 < V) (hT : 0 < T)
    {H N : Op ι} (hH : H.IsHermitian) (hN : N.IsHermitian) (μ : ℝ) :
    HasDerivAt (fun x : ℝ => pressure V (H - x • N) T) (meanCharge V H N T μ) μ := by
  let β : ℝ := 1 / T
  let A : ℝ → Op ι := fun x => (-(1 / T)) • (H - x • N)
  have hA_deriv (x : ℝ) : HasDerivAt A (β • N) x := by
    have heq : A = fun x => (-β) • H + x • (β • N) := by
      funext x
      simp only [A, β, smul_sub, smul_smul, neg_mul, neg_smul, sub_neg_eq_add, mul_comm x]
    rw [heq]
    simpa using ((hasDerivAt_id' x).smul_const (β • N)).const_add ((-β) • H)
  have hA_herm (x : ℝ) : (A x).IsHermitian :=
    isHermitian_rsmul (hH.sub (isHermitian_rsmul hN x)) _
  have hpart_deriv : HasDerivAt (fun x => partOp (A x))
      ((trace ((β • N) * exp (A μ))).re) μ :=
    real_deriv (trace_exp_hasDeriv (hA_deriv μ) (hA_herm μ))
  have hlog_deriv := hpart_deriv.log (partOp_pos (hA_herm μ)).ne'
  have hmul := hlog_deriv.const_mul (T / V)
  have hval : (T / V) * ((trace ((β • N) * exp (A μ))).re / partOp (A μ)) =
      meanCharge V H N T μ := by
    rw [smul_mul_assoc, rsmul_eq_csmul, trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, meanCharge, gibbsExp]
    dsimp [β, A]
    field_simp [hT.ne', hV.ne']
  simpa only [pressure, hval] using hmul

omit [DecidableEq ι] in
/-- The Duhamel variance `duhamel k X - (state k X).re ^ 2` is always nonnegative
for Hermitian `X`. -/
lemma duhamel_sub_sq_nonneg [Nonempty ι] (k : ι → ℝ) {X : Op ι} (hX : X.IsHermitian) :
    0 ≤ duhamel k X - (state k X).re ^ 2 := by
  let m : ℝ := (state k X).re
  have hprob_sum : ∑ i, prob k i = 1 := by
    simp only [prob, ← sum_div]
    exact div_self (Z_pos k).ne'
  have hdiag_re (i : ι) : ‖X i i‖ ^ 2 = (X i i).re ^ 2 := by
    have him : (X i i).im = 0 := by
      have h := congrFun (congrFun hX.eq i) i
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
      exact Complex.conj_eq_iff_im.mp h
    rw [Complex.sq_norm, Complex.normSq_apply, him, mul_zero, add_zero, sq]
  have hdiag_le : ∑ i, prob k i * (X i i).re ^ 2 ≤ duhamel k X := by
    rw [duhamel]
    refine sum_le_sum fun i _ => ?_
    have hsingle : prob k i * (X i i).re ^ 2 =
        quotientExp (k i) (k i) / Z k * ‖X i i‖ ^ 2 := by
      rw [hdiag_re, prob, quotientExp, ite_eq_left rfl]
    rw [hsingle]
    exact single_le_sum (f := fun j => quotientExp (k i) (k j) / Z k * ‖X i j‖ ^ 2)
      (fun j _ => mul_nonneg (div_nonneg (quotient_pos _ _).le (Z_nonneg k)) (sq_nonneg _))
      (mem_univ i)
  have hm_eq : m = ∑ i, prob k i * (X i i).re := by
    simp only [m, state_apply, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hvar : ∑ i, prob k i * ((X i i).re - m) ^ 2 =
      ∑ i, prob k i * (X i i).re ^ 2 - m ^ 2 := by
    have hexp : ∀ i, prob k i * ((X i i).re - m) ^ 2 =
        prob k i * (X i i).re ^ 2 - 2 * m * (prob k i * (X i i).re) + m ^ 2 * prob k i := by
      intro i; ring
    simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← hm_eq, hprob_sum, mul_one]
    ring
  have hvar_nn : 0 ≤ ∑ i, prob k i * ((X i i).re - m) ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (prob_nonneg k i) (sq_nonneg _)
  linarith

/-- Strict positivity of the Duhamel variance whenever `X` is not a real scalar
multiple of the identity. -/
lemma duhamel_sub_sq_pos_of_not_scalar [Nonempty ι] (k : ι → ℝ) {X : Op ι}
    (hX : X.IsHermitian) (hns : ∀ c : ℝ, X ≠ (c : ℂ) • (1 : Op ι)) :
    0 < duhamel k X - (state k X).re ^ 2 := by
  refine lt_of_le_of_ne (duhamel_sub_sq_nonneg k hX) (Ne.symm fun heq => ?_)
  let m : ℝ := (state k X).re
  have hprob_pos (i : ι) : 0 < prob k i := div_pos (Real.exp_pos _) (Z_pos k)
  have hprob_sum : ∑ i, prob k i = 1 := by
    simp only [prob, ← sum_div]
    exact div_self (Z_pos k).ne'
  have hdiag_im (i : ι) : (X i i).im = 0 := by
    have h := congrFun (congrFun hX.eq i) i
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
    exact Complex.conj_eq_iff_im.mp h
  have hdiag_re (i : ι) : ‖X i i‖ ^ 2 = (X i i).re ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hdiag_im i, mul_zero, add_zero, sq]
  have hm_eq : m = ∑ i, prob k i * (X i i).re := by
    simp only [m, state_apply, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hsplit : duhamel k X - m ^ 2 =
      (∑ i, prob k i * ((X i i).re - m) ^ 2) +
      ∑ i, ∑ j ∈ univ.erase i, quotientExp (k i) (k j) / Z k * ‖X i j‖ ^ 2 := by
    have hvar : ∑ i, prob k i * ((X i i).re - m) ^ 2 =
        ∑ i, prob k i * (X i i).re ^ 2 - m ^ 2 := by
      have hexp : ∀ i, prob k i * ((X i i).re - m) ^ 2 =
          prob k i * (X i i).re ^ 2 - 2 * m * (prob k i * (X i i).re) + m ^ 2 * prob k i := by
        intro i; ring
      simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← hm_eq, hprob_sum, mul_one]
      ring
    have hrow (i : ι) :
        ∑ j, quotientExp (k i) (k j) / Z k * ‖X i j‖ ^ 2 =
        prob k i * (X i i).re ^ 2 +
          ∑ j ∈ univ.erase i, quotientExp (k i) (k j) / Z k * ‖X i j‖ ^ 2 := by
      rw [← add_sum_erase _ _ (mem_univ i), hdiag_re, prob, quotientExp, ite_eq_left rfl]
    rw [duhamel, sum_congr rfl fun i _ => hrow i, sum_add_distrib, hvar]
    ring
  rw [hsplit] at heq
  have h1_nn : 0 ≤ ∑ i, prob k i * ((X i i).re - m) ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (hprob_pos i).le (sq_nonneg _)
  have h2_nn : 0 ≤ ∑ i, ∑ j ∈ univ.erase i, quotientExp (k i) (k j) / Z k * ‖X i j‖ ^ 2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (div_nonneg (quotient_pos _ _).le (Z_nonneg k)) (sq_nonneg _)
  have h1_zero : ∑ i, prob k i * ((X i i).re - m) ^ 2 = 0 := by linarith
  have h2_zero : ∑ i, ∑ j ∈ univ.erase i, quotientExp (k i) (k j) / Z k * ‖X i j‖ ^ 2 = 0 := by
    linarith
  have hdiag_const : ∀ i, (X i i).re = m := by
    intro i
    have hi := (sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (hprob_pos j).le (sq_nonneg _)).mp h1_zero i (mem_univ i)
    have hsq := (mul_eq_zero.mp hi).resolve_left (hprob_pos i).ne'
    linarith [sq_eq_zero_iff.mp hsq]
  have hoff_zero : ∀ i j, i ≠ j → X i j = 0 := by
    intro i j hij
    have hi := (sum_eq_zero_iff_of_nonneg fun a _ =>
      sum_nonneg fun b _ => mul_nonneg (div_nonneg (quotient_pos _ _).le (Z_nonneg k))
        (sq_nonneg _)).mp h2_zero i (mem_univ i)
    have hj := (sum_eq_zero_iff_of_nonneg fun b _ =>
      mul_nonneg (div_nonneg (quotient_pos _ _).le (Z_nonneg k))
        (sq_nonneg _)).mp hi j (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)
    have hqpos : 0 < quotientExp (k i) (k j) / Z k := div_pos (quotient_pos _ _) (Z_pos k)
    have hsq := (mul_eq_zero.mp hj).resolve_left hqpos.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  apply hns m
  ext i j
  by_cases h : i = j
  · subst h
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact Complex.ext (hdiag_const i) (hdiag_im i)
  · simp only [Matrix.smul_apply, Matrix.one_apply_ne h, smul_eq_mul, mul_zero]
    exact hoff_zero i j h

/-- Exact second `μ`-derivative of finite-volume pressure:
`∂_μ meanCharge = (1 / (T V)) * (duhamel - ⟨N⟩^2)`. -/
theorem meanCharge_hasDerivAt_mu [Nonempty ι] {V T : ℝ} (hV : 0 < V) (hT : 0 < T)
    {H N : Op ι} (hH : H.IsHermitian) (hN : N.IsHermitian) (μ : ℝ) :
    let A : Op ι := (-(1 / T)) • (H - μ • N)
    let hA : A.IsHermitian := isHermitian_rsmul (hH.sub (isHermitian_rsmul hN μ)) _
    let X : Op ι := (adjointBy hA.eigenvectorUnitary).symm N
    HasDerivAt (meanCharge V H N T)
      ((duhamel hA.eigenvalues X - (state hA.eigenvalues X).re ^ 2) / (T * V)) μ := by
  intro A hA X
  let β : ℝ := 1 / T
  let Af : ℝ → Op ι := fun x => (-(1 / T)) • (H - x • N)
  have hAf_deriv (x : ℝ) : HasDerivAt Af (β • N) x := by
    have heq : Af = fun x => (-β) • H + x • (β • N) := by
      funext x
      simp only [Af, β, smul_sub, smul_smul, neg_mul, neg_smul, sub_neg_eq_add, mul_comm x]
    rw [heq]
    simpa using ((hasDerivAt_id' x).smul_const (β • N)).const_add ((-β) • H)
  have hAf_herm (x : ℝ) : (Af x).IsHermitian :=
    isHermitian_rsmul (hH.sub (isHermitian_rsmul hN x)) _
  have hnum : HasDerivAt (fun x => (trace (N * exp (Af x))).re)
      ((trace (N * fderiv ℝ exp A (β • N))).re) μ := by
    have hm := real_deriv (trace_exp_mixed (hAf_deriv μ) (hasDerivAt_const μ N))
    simpa [Af, A] using hm
  have hden : HasDerivAt (fun x => partOp (Af x))
      ((trace ((β • N) * exp A)).re) μ :=
    real_deriv (trace_exp_hasDeriv (hAf_deriv μ) (hAf_herm μ))
  have hquot := (hnum.div hden (partOp_pos hA).ne').div_const V
  let U := hA.eigenvectorUnitary
  let k := hA.eigenvalues
  have hA_spec : A = adjointBy U (diagR k) := spectral_eq hA
  have hN_spec : N = adjointBy U X := (StarAlgEquiv.apply_symm_apply _ _).symm
  have hX_herm : X.IsHermitian := isHermitian_adjointBy_symm U hN
  have hZ : partOp A = Z k := by rw [hA_spec, partOp_adjointBy, partOp_diagR]
  have hterm1 : (trace (N * fderiv ℝ exp A (β • N))).re / partOp A = β * duhamel k X := by
    have hlin : fderiv ℝ exp A (β • N) = β • fderiv ℝ exp A N := map_smul _ β N
    have hconj : trace (N * fderiv ℝ exp A N) = trace (Xᴴ * fderiv ℝ exp (diagR k) X) := by
      rw [hX_herm.eq, hA_spec, hN_spec, dexp_adjointBy, ← map_mul, tr_adjointBy]
    rw [hlin, mul_smul_comm, rsmul_eq_csmul, trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hconj, hZ, mul_div_assoc]
    congr 1
    have hd := trace_dressed k X
    have hre := congrArg Complex.re hd
    rw [Complex.div_ofReal_re, Complex.ofReal_re] at hre
    exact hre
  have hterm2 : (trace (N * exp A)).re / partOp A = (state k X).re := by
    have hconj : trace (N * exp A) = trace (X * exp (diagR k)) := by
      rw [hA_spec, hN_spec, exp_adjointBy, ← map_mul, tr_adjointBy]
    rw [hconj, hZ]
    have hm := trace_mean k X
    have hre := congrArg Complex.re hm
    rw [Complex.div_ofReal_re] at hre
    exact hre
  have hterm3 : (trace ((β • N) * exp A)).re / partOp A = β * (state k X).re := by
    rw [smul_mul_assoc, rsmul_eq_csmul, trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_div_assoc, hterm2]
  have hval :
      ((trace (N * fderiv ℝ exp A (β • N))).re * partOp A -
          (trace (N * exp A)).re * (trace ((β • N) * exp A)).re) / partOp A ^ 2 / V =
      (duhamel k X - (state k X).re ^ 2) / (T * V) := by
    have hpne : partOp A ≠ 0 := (partOp_pos hA).ne'
    have hsplit :
        ((trace (N * fderiv ℝ exp A (β • N))).re * partOp A -
          (trace (N * exp A)).re * (trace ((β • N) * exp A)).re) / partOp A ^ 2 =
        (trace (N * fderiv ℝ exp A (β • N))).re / partOp A -
          ((trace (N * exp A)).re / partOp A) * ((trace ((β • N) * exp A)).re / partOp A) := by
      field_simp [hpne]
    rw [hsplit, hterm1, hterm2, hterm3]
    dsimp [β]
    field_simp [hT.ne', hV.ne']
  have hfun : (fun x => (trace (N * exp (Af x))).re / partOp (Af x) / V) =
      meanCharge V H N T := rfl
  have hquot' : HasDerivAt (meanCharge V H N T)
      (((trace (N * fderiv ℝ exp A (β • N))).re * partOp A -
          (trace (N * exp A)).re * (trace ((β • N) * exp A)).re) / partOp A ^ 2 / V) μ := by
    rw [← hfun]
    exact hquot
  rwa [hval] at hquot'

/-- When `[H, N] = 0` (number conservation), the second `μ`-derivative of
finite-volume pressure reduces directly to the classical Gibbs variance
`∂_μ^2 p = (⟨N^2⟩ - ⟨N⟩^2) / (T V)`. -/
theorem meanCharge_hasDerivAt_mu_comm [Nonempty ι] {V T : ℝ} (hV : 0 < V) (hT : 0 < T)
    {H N : Op ι} (hH : H.IsHermitian) (hN : N.IsHermitian) (hcomm : Commute H N) (μ : ℝ) :
    let A : Op ι := (-(1 / T)) • (H - μ • N)
    HasDerivAt (meanCharge V H N T)
      ((gibbsExp A (N * N) - (gibbsExp A N) ^ 2) / (T * V)) μ := by
  intro A
  let hA : A.IsHermitian := isHermitian_rsmul (hH.sub (isHermitian_rsmul hN μ)) _
  let U := hA.eigenvectorUnitary
  let k := hA.eigenvalues
  let X : Op ι := (adjointBy U).symm N
  have hcommA : Commute A N :=
    (hcomm.sub_left ((Commute.refl N).smul_left μ)).smul_left (-(1 / T))
  have hd_eq : duhamel k X = gibbsExp A (N * N) := by
    have hA_spec : A = adjointBy U (diagR k) := spectral_eq hA
    have hN_spec : N = adjointBy U X := (StarAlgEquiv.apply_symm_apply _ _).symm
    have hX_herm : X.IsHermitian := isHermitian_adjointBy_symm U hN
    have hZ : partOp A = Z k := by rw [hA_spec, partOp_adjointBy, partOp_diagR]
    have hconj : trace (N * fderiv ℝ exp A N) = trace (Xᴴ * fderiv ℝ exp (diagR k) X) := by
      rw [hX_herm.eq, hA_spec, hN_spec, dexp_adjointBy, ← map_mul, tr_adjointBy]
    have hfrechet : fderiv ℝ exp A N = exp A * N := along_commute A N hcommA
    have htr_sq : trace (N * fderiv ℝ exp A N) = trace ((N * N) * exp A) := by
      rw [hfrechet, ← Matrix.mul_assoc, Matrix.trace_mul_comm (N * exp A) N, ← Matrix.mul_assoc]
    have hd := congrArg Complex.re (trace_dressed k X)
    rw [Complex.div_ofReal_re, Complex.ofReal_re, ← hconj, htr_sq, ← hZ] at hd
    exact hd.symm
  have hs_eq : (state k X).re = gibbsExp A N := by
    have hA_spec : A = adjointBy U (diagR k) := spectral_eq hA
    have hN_spec : N = adjointBy U X := (StarAlgEquiv.apply_symm_apply _ _).symm
    have hZ : partOp A = Z k := by rw [hA_spec, partOp_adjointBy, partOp_diagR]
    have hconj : trace (N * exp A) = trace (X * exp (diagR k)) := by
      rw [hA_spec, hN_spec, exp_adjointBy, ← map_mul, tr_adjointBy]
    have hm := congrArg Complex.re (trace_mean k X)
    rw [Complex.div_ofReal_re, ← hconj, ← hZ] at hm
    exact hm.symm
  have hbase := meanCharge_hasDerivAt_mu hV hT hH hN μ
  dsimp only [U, k, X] at hd_eq hs_eq
  rw [← hd_eq, ← hs_eq]
  exact hbase

/-- Finite-volume pressure is always convex in `μ` for any Hermitian `H, N`. -/
theorem pressure_convexOn_mu [Nonempty ι] {V T : ℝ} (hV : 0 < V) (hT : 0 < T)
    {H N : Op ι} (hH : H.IsHermitian) (hN : N.IsHermitian) :
    ConvexOn ℝ Set.univ (fun μ : ℝ => pressure V (H - μ • N) T) := by
  have hmono : Monotone (meanCharge V H N T) := by
    refine monotone_of_deriv_nonneg
      (fun μ => (meanCharge_hasDerivAt_mu hV hT hH hN μ).differentiableAt) fun μ => ?_
    rw [(meanCharge_hasDerivAt_mu hV hT hH hN μ).deriv]
    let A : Op ι := (-(1 / T)) • (H - μ • N)
    let hA : A.IsHermitian := isHermitian_rsmul (hH.sub (isHermitian_rsmul hN μ)) _
    exact div_nonneg
      (duhamel_sub_sq_nonneg hA.eigenvalues (isHermitian_adjointBy_symm _ hN))
      (mul_pos hT hV).le
  exact MonotoneOn.convexOn_of_deriv convex_univ
    (continuous_iff_continuousAt.mpr fun μ =>
      (pressure_hasDerivAt_mu hV hT hH hN μ).continuousAt).continuousOn
    (fun μ _ => (pressure_hasDerivAt_mu hV hT hH hN μ).differentiableAt.differentiableWithinAt)
    (by
      intro x _ y _ hxy
      rw [(pressure_hasDerivAt_mu hV hT hH hN x).deriv,
        (pressure_hasDerivAt_mu hV hT hH hN y).deriv]
      exact hmono hxy)

/-- When `N` is not a real scalar multiple of `1`, mean charge is strictly
increasing in `μ`. -/
theorem meanCharge_strictMono [Nonempty ι] {V T : ℝ} (hV : 0 < V) (hT : 0 < T)
    {H N : Op ι} (hH : H.IsHermitian) (hN : N.IsHermitian)
    (hns : ∀ c : ℝ, N ≠ (c : ℂ) • (1 : Op ι)) :
    StrictMono (meanCharge V H N T) := by
  refine strictMono_of_deriv_pos fun μ => ?_
  rw [(meanCharge_hasDerivAt_mu hV hT hH hN μ).deriv]
  let A : Op ι := (-(1 / T)) • (H - μ • N)
  let hA : A.IsHermitian := isHermitian_rsmul (hH.sub (isHermitian_rsmul hN μ)) _
  let U := hA.eigenvectorUnitary
  let X : Op ι := (adjointBy U).symm N
  have hXns : ∀ c : ℝ, X ≠ (c : ℂ) • (1 : Op ι) := by
    intro c hc
    apply hns c
    have h1 := congrArg (adjointBy U) hc
    rw [StarAlgEquiv.apply_symm_apply, map_smul, map_one] at h1
    exact h1
  exact div_pos
    (duhamel_sub_sq_pos_of_not_scalar hA.eigenvalues (isHermitian_adjointBy_symm U hN) hXns)
    (mul_pos hT hV)

/-- When `N` is not a real scalar multiple of `1`, finite-volume pressure is
strictly convex in `μ`. -/
theorem pressure_strictConvexOn_mu [Nonempty ι] {V T : ℝ} (hV : 0 < V) (hT : 0 < T)
    {H N : Op ι} (hH : H.IsHermitian) (hN : N.IsHermitian)
    (hns : ∀ c : ℝ, N ≠ (c : ℂ) • (1 : Op ι)) :
    StrictConvexOn ℝ Set.univ (fun μ : ℝ => pressure V (H - μ • N) T) := by
  refine StrictMono.strictConvexOn_univ_of_deriv
    (continuous_iff_continuousAt.mpr fun μ =>
      (pressure_hasDerivAt_mu hV hT hH hN μ).continuousAt) ?_
  have hsm := meanCharge_strictMono hV hT hH hN hns
  intro x y hxy
  rw [(pressure_hasDerivAt_mu hV hT hH hN x).deriv,
    (pressure_hasDerivAt_mu hV hT hH hN y).deriv]
  exact hsm hxy

/-- Existence and uniqueness of finite-volume chemical potential `μ_L` for every
target mean density `1 - δ ∈ (0, 2)` (i.e. `|δ| < 1`), whenever `N` attains
eigenvalues `+V` and `-V` (full Fock space). -/
theorem existsUnique_mu_of_density [Nonempty ι] {V T : ℝ} (hV : 0 < V) (hT : 0 < T)
    {H N : Op ι} (hH : H.IsHermitian) (hN : N.IsHermitian)
    (hmax : ∃ i, hN.eigenvalues i = V) (hmin : ∃ j, hN.eigenvalues j = -V)
    {δ : ℝ} (hδ : |δ| < 1) :
    ∃! μ : ℝ, HasDerivAt (fun x : ℝ => pressure V (H - x • N) T) (-δ) μ := by
  let UN := hN.eigenvectorUnitary
  let eN := hN.eigenvalues
  have hN_spec : N = adjointBy UN (diagR eN) := spectral_eq hN
  have hns : ∀ c : ℝ, N ≠ (c : ℂ) • (1 : Op ι) := by
    intro c hc
    obtain ⟨i, hi⟩ := hmax
    obtain ⟨j, hj⟩ := hmin
    have heig (k : ι) : eN k = c := by
      have h1 : diagR eN = (c : ℂ) • (1 : Op ι) := by
        have h := congrArg (adjointBy UN).symm (hN_spec.symm.trans hc)
        rwa [StarAlgEquiv.symm_apply_apply, map_smul, map_one] at h
      have h2 := congrFun (congrFun h1 k) k
      simp only [diagR, Hubbard.Ward.Spectral.diag, diagonal_apply_eq, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one] at h2
      exact_mod_cast h2
    linarith [heig i, heig j]
  let f : ℝ → ℝ := fun x => pressure V (H - x • N) T
  let m : ℝ → ℝ := meanCharge V H N T
  have hfc : ConvexOn ℝ Set.univ f := pressure_convexOn_mu hV hT hH hN
  have hsm : StrictMono m := meanCharge_strictMono hV hT hH hN hns
  have hcont : Continuous m := continuous_iff_continuousAt.mpr fun x =>
    (meanCharge_hasDerivAt_mu hV hT hH hN x).continuousAt
  have hlow_bound (μ : ℝ) (hμ : 0 < μ) : μ - ‖H‖ / V ≤ f μ := by
    obtain ⟨i, hi⟩ := hmax
    have hlog := abs_log_partOp_sub_le (A := (μ / T) • N) (B := (-(1 / T)) • H)
      (isHermitian_rsmul hN _) (isHermitian_rsmul hH _)
      (by rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos one_pos hT)])
    have hAB : (μ / T) • N + (-(1 / T)) • H = (-(1 / T)) • (H - μ • N) := by
      ext a b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
      push_cast; ring
    rw [hAB] at hlog
    have hNpart : Real.exp (μ * V / T) ≤ partOp ((μ / T) • N) := by
      have hdiag : (μ / T) • N = adjointBy UN (diagR (fun k => (μ / T) * eN k)) := by
        rw [hN_spec, ← adjointBy_rsmul, rsmul_diagR]
      rw [hdiag, partOp_adjointBy, partOp_diagR, Z]
      calc Real.exp (μ * V / T) = Real.exp ((μ / T) * eN i) := by
            dsimp [eN]; rw [hi]; ring_nf
        _ ≤ ∑ k, Real.exp ((μ / T) * eN k) :=
            single_le_sum (f := fun k => Real.exp ((μ / T) * eN k))
              (fun k _ => (Real.exp_pos _).le) (mem_univ i)
    have hNlog : μ * V / T ≤ Real.log (partOp ((μ / T) • N)) := by
      have h := Real.log_le_log (Real.exp_pos _) hNpart
      rwa [Real.log_exp] at h
    have h1 := (abs_le.mp hlog).1
    have h2 : μ * V / T - (1 / T) * ‖H‖ ≤ Real.log (partOp ((-(1 / T)) • (H - μ • N))) := by
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (div_pos hT hV).le
    have hlhs : (T / V) * (μ * V / T - (1 / T) * ‖H‖) = μ - ‖H‖ / V := by
      field_simp [hT.ne', hV.ne']
    simpa only [f, pressure, hlhs] using h3
  have hlow_neg (μ : ℝ) (hμ : 0 < μ) : μ - ‖H‖ / V ≤ f (-μ) := by
    obtain ⟨j, hj⟩ := hmin
    have hlog := abs_log_partOp_sub_le (A := (-(μ / T)) • N) (B := (-(1 / T)) • H)
      (isHermitian_rsmul hN _) (isHermitian_rsmul hH _)
      (by rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos one_pos hT)])
    have hAB : (-(μ / T)) • N + (-(1 / T)) • H = (-(1 / T)) • (H - (-μ) • N) := by
      ext a b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
      push_cast; ring
    rw [hAB] at hlog
    have hNpart : Real.exp (μ * V / T) ≤ partOp ((-(μ / T)) • N) := by
      have hdiag : (-(μ / T)) • N = adjointBy UN (diagR (fun k => (-(μ / T)) * eN k)) := by
        rw [hN_spec, ← adjointBy_rsmul, rsmul_diagR]
      rw [hdiag, partOp_adjointBy, partOp_diagR, Z]
      calc Real.exp (μ * V / T) = Real.exp ((-(μ / T)) * eN j) := by
            dsimp [eN]; rw [hj]; ring_nf
        _ ≤ ∑ k, Real.exp ((-(μ / T)) * eN k) :=
            single_le_sum (f := fun k => Real.exp ((-(μ / T)) * eN k))
              (fun k _ => (Real.exp_pos _).le) (mem_univ j)
    have hNlog : μ * V / T ≤ Real.log (partOp ((-(μ / T)) • N)) := by
      have h := Real.log_le_log (Real.exp_pos _) hNpart
      rwa [Real.log_exp] at h
    have h1 := (abs_le.mp hlog).1
    have h2 : μ * V / T - (1 / T) * ‖H‖ ≤ Real.log (partOp ((-(1 / T)) • (H - (-μ) • N))) := by
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (div_pos hT hV).le
    have hlhs : (T / V) * (μ * V / T - (1 / T) * ‖H‖) = μ - ‖H‖ / V := by
      field_simp [hT.ne', hV.ne']
    simpa only [f, pressure, hlhs] using h3
  have hδ' := abs_lt.mp hδ
  let C : ℝ := ‖H‖ / V + |f 0| + 1
  have hC : 0 < C := by positivity
  let R : ℝ := C / (1 - |δ|)
  have hR : 0 < R := div_pos hC (by linarith [hδ'.1, hδ'.2, le_abs_self δ, neg_le_abs δ])
  have hmR : -δ ≤ m R := by
    have hsec := convex_right_deriv_ge_secant hfc hR le_rfl (pressure_hasDerivAt_mu hV hT hH hN R)
    have hfR := hlow_bound R hR
    have h1 : (R - C) / R ≤ (f R - f 0) / R := by
      apply div_le_div_of_nonneg_right _ hR.le
      have hf0 : f 0 ≤ |f 0| := le_abs_self _
      dsimp [C]; linarith
    have h2 : (R - C) / R = |δ| := by
      have h1d : 1 - |δ| ≠ 0 := by linarith [hδ]
      dsimp [R]; field_simp [h1d, hC.ne']; ring
    linarith [neg_le_abs δ]
  have hmnegR : m (-R) ≤ -δ := by
    have hsec := convex_left_deriv_le_secant hfc hR le_rfl (pressure_hasDerivAt_mu hV hT hH hN (-R))
    have hfR := hlow_neg R hR
    have h1 : (R - C) / R ≤ (f (-R) - f 0) / R := by
      apply div_le_div_of_nonneg_right _ hR.le
      have hf0 : f 0 ≤ |f 0| := le_abs_self _
      dsimp [C]; linarith
    have h2 : (R - C) / R = |δ| := by
      have h1d : 1 - |δ| ≠ 0 := by linarith [hδ]
      dsimp [R]; field_simp [h1d, hC.ne']; ring
    linarith [le_abs_self δ]
  have hivt := intermediate_value_Icc (by linarith : -R ≤ R) hcont.continuousOn
  obtain ⟨μ, _, hμ⟩ := hivt ⟨hmnegR, hmR⟩
  refine ⟨μ, hμ ▸ pressure_hasDerivAt_mu hV hT hH hN μ, fun μ' hμ' => ?_⟩
  have heq : m μ' = -δ := (hμ'.unique (pressure_hasDerivAt_mu hV hT hH hN μ')).symm
  exact hsm.injective (heq.trans hμ.symm)

end ChemicalPotential

section FiniteVolumeKMS

/-- Finite-dimensional Gibbs state as a normalized `ℂ`-linear functional. -/
def gibbsFunctional (β : ℝ) (H : Op ι) : Op ι →ₗ[ℂ] ℂ where
  toFun X := trace (X * exp ((-β) • H)) / trace (exp ((-β) • H))
  map_add' X Y := by simp [add_mul, trace_add, add_div]
  map_smul' c X := by simp [trace_smul, mul_div_assoc]

lemma gibbsFunctional_one [Nonempty ι] (β : ℝ) {H : Op ι} (hH : H.IsHermitian) :
    gibbsFunctional β H 1 = 1 := by
  have hA : ((-β) • H).IsHermitian := isHermitian_rsmul hH (-β)
  have htr : trace (exp ((-β) • H)) = (partOp ((-β) • H) : ℂ) := by
    rw [spectral_eq hA, exp_adjointBy, tr_adjointBy, diagR, trace_diag,
      partOp_adjointBy, partOp_diagR]
  have hne : trace (exp ((-β) • H)) ≠ 0 := by
    rw [htr]
    exact_mod_cast (partOp_pos hA).ne'
  change trace (1 * exp ((-β) • H)) / trace (exp ((-β) • H)) = 1
  rw [Matrix.one_mul, div_self hne]

/-- Finite-dimensional Heisenberg time evolution `τ_t(X) = exp(i t H) X exp(-i t H)`. -/
def heisenberg (H : Op ι) (t : ℝ) (X : Op ι) : Op ι :=
  exp ((Complex.I * (t : ℂ)) • H) * X * exp ((-(Complex.I * (t : ℂ))) • H)

/-- Every finite-volume Gibbs state satisfies the exact `IsKMS` strip condition
used in `DensityStrip`. -/
theorem finite_gibbs_isKMS [Nonempty ι] {β : ℝ} (_hβ : 0 < β)
    {H : Op ι} (hH : H.IsHermitian) (c cstar : Op ι) :
    IsKMS β (gibbsFunctional β H) (heisenberg H) c cstar := by
  let +nondep : NormedAlgebra ℚ (Op ι) := NormedAlgebra.restrictScalars ℚ ℝ (Op ι)
  let U := hH.eigenvectorUnitary
  let e := hH.eigenvalues
  let X : Op ι := (adjointBy U).symm c
  let Xs : Op ι := (adjointBy U).symm cstar
  let Zβ : ℝ := Z (fun i => -β * e i)
  have hZβ : 0 < Zβ := Z_pos _
  let F : ℂ → ℂ := fun z =>
    (∑ i, ∑ j, (Xs i j * X j i) *
      Complex.exp (Complex.I * z * ((e j - e i : ℝ) : ℂ) - ((β * e i : ℝ) : ℂ))) / (Zβ : ℂ)
  have hdiag_exp (w : ℂ) :
      exp (w • diagR e) = diagonal (fun i => Complex.exp (w * (e i : ℂ))) := by
    have h : w • diagR e = diagonal (fun i => w * (e i : ℂ)) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [diagR, Hubbard.Ward.Spectral.diag]
      · simp [diagR, Hubbard.Ward.Spectral.diag, hij]
    rw [h, Matrix.exp_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Pi.exp_def, Complex.exp_eq_exp_ℂ]
    · simp [hij]
  have htr_eq (w : ℂ) :
      trace (cstar * (exp (w • H) * c * exp ((-w) • H)) * exp ((-β) • H)) /
        trace (exp ((-β) • H)) =
      (∑ i, ∑ j, (Xs i j * X j i) *
        Complex.exp (w * ((e j - e i : ℝ) : ℂ) - ((β * e i : ℝ) : ℂ))) / (Zβ : ℂ) := by
    have hH' : H = adjointBy U (diagR e) := spectral_eq hH
    have hc' : c = adjointBy U X := (StarAlgEquiv.apply_symm_apply _ _).symm
    have hcs' : cstar = adjointBy U Xs := (StarAlgEquiv.apply_symm_apply _ _).symm
    have hβ' : (-β) • H = adjointBy U (((-β : ℝ) : ℂ) • diagR e) := by
      rw [hH', ← adjointBy_rsmul, rsmul_eq_csmul]
    have hw' : w • H = adjointBy U (w • diagR e) := by rw [hH', ← map_smul]
    have hmw' : (-w) • H = adjointBy U ((-w) • diagR e) := by rw [hH', ← map_smul]
    have hden : trace (exp ((-β) • H)) = (Zβ : ℂ) := by
      rw [hβ', exp_adjointBy, tr_adjointBy, hdiag_exp]
      simp only [trace, Matrix.diag_apply, diagonal_apply_eq, Zβ, Z, Complex.ofReal_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← Complex.ofReal_mul, Complex.ofReal_exp]
    have hnum : trace (cstar * (exp (w • H) * c * exp ((-w) • H)) * exp ((-β) • H)) =
        trace (Xs * (exp (w • diagR e) * X * exp ((-w) • diagR e)) *
          exp (((-β : ℝ) : ℂ) • diagR e)) := by
      rw [hc', hcs', hw', hmw', hβ', exp_adjointBy, exp_adjointBy, exp_adjointBy,
        ← map_mul, ← map_mul, ← map_mul, ← map_mul, tr_adjointBy]
    rw [hden, hnum, hdiag_exp, hdiag_exp, hdiag_exp]
    congr 1
    rw [trace]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.mul_apply, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hexp_comb :
        Complex.exp (w * (e j : ℂ)) * Complex.exp (-w * (e i : ℂ)) *
          Complex.exp (((-β : ℝ) : ℂ) * (e i : ℂ)) =
        Complex.exp (w * ((e j - e i : ℝ) : ℂ) - ((β * e i : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [← hexp_comb]
    ring
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · have hdiff : Differentiable ℂ F := by
      refine Differentiable.div_const ?_ _
      refine Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ => ?_
      refine Differentiable.const_mul ?_ _
      exact Complex.differentiable_exp.comp
        ((((differentiable_const _).mul differentiable_id).mul_const _).sub_const _)
    exact hdiff.diffContOnCl
  · refine ⟨(∑ i, ∑ j, ‖Xs i j * X j i‖ *
        Real.exp (β * |e j - e i| - β * e i)) / Zβ, fun z hz => ?_⟩
    simp only [F, norm_div, Complex.norm_real, Real.norm_of_nonneg hZβ.le]
    refine div_le_div_of_nonneg_right ?_ hZβ.le
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have hre : (Complex.I * z * ((e j - e i : ℝ) : ℂ) - ((β * e i : ℝ) : ℂ)).re =
        -z.im * (e j - e i) - β * e i := by
      simp [mul_assoc]
    rw [hre]
    have h1 : -z.im * (e j - e i) ≤ |z.im| * |e j - e i| := by
      calc -z.im * (e j - e i) ≤ |-z.im * (e j - e i)| := le_abs_self _
        _ = |z.im| * |e j - e i| := by rw [abs_mul, abs_neg]
    have h2 : |z.im| = z.im := abs_of_nonneg hz.1
    nlinarith [hz.2, abs_nonneg (e j - e i)]
  · intro t
    simpa [F, gibbsFunctional, heisenberg] using (htr_eq (Complex.I * (t : ℂ))).symm
  · intro t
    have h1 := htr_eq (Complex.I * ((t : ℂ) + (β : ℂ) * Complex.I))
    have hF : F ((t : ℂ) + (β : ℂ) * Complex.I) =
        trace (cstar * (exp ((Complex.I * ((t : ℂ) + (β : ℂ) * Complex.I)) • H) * c *
          exp ((-(Complex.I * ((t : ℂ) + (β : ℂ) * Complex.I))) • H)) * exp ((-β) • H)) /
        trace (exp ((-β) • H)) := h1.symm
    rw [hF, gibbsFunctional, heisenberg]
    congr 1
    have hsplit1 : Complex.I * ((t : ℂ) + (β : ℂ) * Complex.I) =
        ((-β : ℝ) : ℂ) + Complex.I * (t : ℂ) := by
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      push_cast; linear_combination (β : ℂ) * hI2
    have hsplit2 : -(Complex.I * ((t : ℂ) + (β : ℂ) * Complex.I)) =
        -(Complex.I * (t : ℂ)) + (β : ℂ) := by
      rw [hsplit1]; push_cast; ring
    have hcomm (a b : ℂ) : Commute (a • H) (b • H) :=
      ((Commute.refl H).smul_left a).smul_right b
    have hexp1 : exp ((Complex.I * ((t : ℂ) + (β : ℂ) * Complex.I)) • H) =
        exp ((-β) • H) * exp ((Complex.I * (t : ℂ)) • H) := by
      rw [hsplit1, add_smul, NormedSpace.exp_add_of_commute (hcomm _ _), ← rsmul_eq_csmul]
    have hexp2 : exp ((-(Complex.I * ((t : ℂ) + (β : ℂ) * Complex.I))) • H) * exp ((-β) • H) =
        exp ((-(Complex.I * (t : ℂ))) • H) := by
      rw [hsplit2, add_smul, NormedSpace.exp_add_of_commute (hcomm _ _), Matrix.mul_assoc,
        rsmul_eq_csmul, ← NormedSpace.exp_add_of_commute (hcomm _ _), ← add_smul]
      simp
    rw [Matrix.mul_assoc _ _ (exp ((-β) • H)), Matrix.mul_assoc (exp _ * c), hexp2, hexp1]
    have hassoc1 :
        cstar * (exp ((-β) • H) * exp ((Complex.I * (t : ℂ)) • H) * c *
          exp ((-(Complex.I * (t : ℂ))) • H)) =
        (cstar * exp ((-β) • H)) *
          (exp ((Complex.I * (t : ℂ)) • H) * c * exp ((-(Complex.I * (t : ℂ))) • H)) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc1, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]

end FiniteVolumeKMS

#print axioms partOp_mono_posSemidef
#print axioms gcPressure_lip_pert
#print axioms pressure_hasDerivAt_temp
#print axioms pressure_lip_temp_log4
#print axioms pressure_hasDerivAt_mu
#print axioms meanCharge_hasDerivAt_mu
#print axioms pressure_strictConvexOn_mu
#print axioms existsUnique_mu_of_density
#print axioms gcPressure_even_of_unitary
#print axioms finite_gibbs_isKMS

end Hubbard.Density
