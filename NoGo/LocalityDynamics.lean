module

public import NoGo.WardDExp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Real-time Heisenberg dynamics, Duhamel comparison, Grönwall, and complex perturbation bounds

This module sets up unitary real-time evolution on finite-dimensional matrix
algebras `Op ι = Matrix ι ι ℂ` with the operator norm `Matrix.Norms.L2Operator`.
It supplies the three differential engines needed for uniform Lieb–Robinson
and QBP locality:
1. Duhamel comparison between two Hermitian Hamiltonians;
2. The Nachtergaele–Sims commutator integral inequality;
3. The complex interaction-picture bound for non-Hermitian local perturbations.
-/

noncomputable section
namespace Hubbard.Ward.Locality

open NormedSpace Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Op (ι : Type) := Hubbard.Ward.Spectral.Op ι

/-- Real-time Heisenberg evolution `τ_t^H(B) = exp(i t H) B exp(-i t H)`. -/
def heis (H : Op ι) (t : ℝ) (B : Op ι) : Op ι :=
  exp (t • (Complex.I • H)) * B * exp (-(t • (Complex.I • H)))

section Basic

theorem norm_one_op_le : ‖(1 : Op ι)‖ ≤ 1 := by
  by_cases h : Nontrivial (Op ι)
  · rw [norm_one]
  · rw [not_nontrivial_iff_subsingleton] at h
    rw [Subsingleton.elim (1 : Op ι) 0, norm_zero]
    norm_num

theorem exp_neg_mul_exp (X : Op ι) : exp (-X) * exp X = 1 := by
  let +nondep : NormedAlgebra ℚ (Op ι) := NormedAlgebra.restrictScalars ℚ ℝ (Op ι)
  rw [← exp_add_of_commute (Commute.refl X).neg_left, neg_add_cancel, NormedSpace.exp_zero]

theorem exp_mul_exp_neg (X : Op ι) : exp X * exp (-X) = 1 := by
  let +nondep : NormedAlgebra ℚ (Op ι) := NormedAlgebra.restrictScalars ℚ ℝ (Op ι)
  rw [← exp_add_of_commute (Commute.refl X).neg_right, add_neg_cancel, NormedSpace.exp_zero]

theorem exp_smul_add (X : Op ι) (s t : ℝ) :
    exp (s • X) * exp (t • X) = exp ((s + t) • X) := by
  let +nondep : NormedAlgebra ℚ (Op ι) := NormedAlgebra.restrictScalars ℚ ℝ (Op ι)
  rw [← exp_add_of_commute ((Commute.refl X).smul_left s |>.smul_right t), add_smul]

theorem star_exp (X : Op ι) : star (exp X) = exp (star X) := by
  let +nondep : NormedAlgebra ℚ (Op ι) := NormedAlgebra.restrictScalars ℚ ℝ (Op ι)
  simpa only [Matrix.star_eq_conjTranspose] using (Matrix.exp_conjTranspose X).symm

theorem star_exp_itH {H : Op ι} (hH : H.IsHermitian) (t : ℝ) :
    star (exp (t • (Complex.I • H))) = exp (-(t • (Complex.I • H))) := by
  rw [star_exp, star_smul, star_smul, star_trivial, Complex.star_def, Complex.conj_I,
    Matrix.star_eq_conjTranspose, hH.eq, neg_smul, smul_neg]

theorem unitary_mul_norm {U : Op ι} (hU : star U * U = 1) (X : Op ι) :
    ‖U * X‖ = ‖X‖ := by
  have hsq : ‖U * X‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [sq, ← CStarRing.norm_star_mul_self (x := U * X), star_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (star U) U X, hU, Matrix.one_mul,
      CStarRing.norm_star_mul_self, ← sq]
  nlinarith [norm_nonneg (U * X), norm_nonneg X]

theorem mul_unitary_norm {U : Op ι} (hU : U * star U = 1) (X : Op ι) :
    ‖X * U‖ = ‖X‖ := by
  rw [← norm_star (X * U), star_mul]
  have h' : star (star U) * star U = 1 := by simpa using hU
  rw [unitary_mul_norm h', norm_star]

theorem heis_norm {H : Op ι} (hH : H.IsHermitian) (t : ℝ) (B : Op ι) :
    ‖heis H t B‖ = ‖B‖ := by
  unfold heis
  set U := exp (t • (Complex.I • H))
  have hstar : star U = exp (-(t • (Complex.I • H))) := star_exp_itH hH t
  have h1 : star U * U = 1 := by rw [hstar]; exact exp_neg_mul_exp _
  have h2 : star U * star (star U) = 1 := by rw [star_star]; exact h1
  rw [← hstar, mul_unitary_norm h2, unitary_mul_norm h1]

theorem heis_zero (H B : Op ι) : heis H 0 B = B := by
  simp [heis, NormedSpace.exp_zero]

theorem heis_add (H : Op ι) (s t : ℝ) (B : Op ι) :
    heis H s (heis H t B) = heis H (s + t) B := by
  unfold heis
  set X := Complex.I • H
  have h1 : exp (s • X) * exp (t • X) = exp ((s + t) • X) := exp_smul_add X s t
  have h2 : exp (-(t • X)) * exp (-(s • X)) = exp (-((s + t) • X)) := by
    have := exp_smul_add X (-t) (-s)
    simp only [neg_smul] at this
    rw [this, show -t + -s = -(s + t) by ring, neg_smul]
  calc exp (s • X) * (exp (t • X) * B * exp (-(t • X))) * exp (-(s • X))
      = (exp (s • X) * exp (t • X)) * B * (exp (-(t • X)) * exp (-(s • X))) := by
        simp only [Matrix.mul_assoc]
    _ = exp ((s + t) • X) * B * exp (-((s + t) • X)) := by rw [h1, h2]

theorem heis_neg_ham (H : Op ι) (t : ℝ) (B : Op ι) :
    heis (-H) t B = heis H (-t) B := by
  simp [heis, smul_neg, neg_smul]

theorem heis_add_op (H : Op ι) (t : ℝ) (A B : Op ι) :
    heis H t (A + B) = heis H t A + heis H t B := by
  simp [heis, Matrix.mul_add, Matrix.add_mul]

theorem heis_sub_op (H : Op ι) (t : ℝ) (A B : Op ι) :
    heis H t (A - B) = heis H t A - heis H t B := by
  simp [heis, Matrix.mul_sub, Matrix.sub_mul]

theorem heis_smul (H : Op ι) (t : ℝ) (c : ℂ) (B : Op ι) :
    heis H t (c • B) = c • heis H t B := by
  simp [heis]

theorem heis_mul (H : Op ι) (t : ℝ) (A B : Op ι) :
    heis H t (A * B) = heis H t A * heis H t B := by
  unfold heis
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (exp (-(t • (Complex.I • H)))) (exp (t • (Complex.I • H))),
    exp_neg_mul_exp, Matrix.one_mul]

theorem heis_cmt (H : Op ι) (t : ℝ) (A B : Op ι) :
    heis H t (Cmt A B) = Cmt (heis H t A) (heis H t B) := by
  rw [Cmt, heis_sub_op, heis_mul, heis_mul, Cmt]

theorem heis_star {H : Op ι} (hH : H.IsHermitian) (t : ℝ) (B : Op ι) :
    star (heis H t B) = heis H t (star B) := by
  unfold heis
  rw [star_mul, star_mul, ← star_exp_itH hH t, star_star, Matrix.mul_assoc]

theorem heis_of_commute {H B : Op ι} (h : Commute H B) (t : ℝ) :
    heis H t B = B := by
  let +nondep : NormedAlgebra ℚ (Op ι) := NormedAlgebra.restrictScalars ℚ ℝ (Op ι)
  unfold heis
  have hc : Commute (t • (Complex.I • H)) B := (h.smul_left Complex.I).smul_left t
  rw [hc.exp_left.eq, Matrix.mul_assoc, exp_mul_exp_neg, Matrix.mul_one]

theorem cmt_commute {A B : Op ι} (h : Commute A B) : Cmt A B = 0 :=
  sub_eq_zero.mpr h.eq

theorem norm_cmt_le (A B : Op ι) : ‖Cmt A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  have h1 := norm_mul_le A B
  have h2 := norm_mul_le B A
  calc ‖Cmt A B‖ = ‖A * B - B * A‖ := rfl
    _ ≤ ‖A * B‖ + ‖B * A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ := add_le_add h1 h2
    _ = 2 * ‖A‖ * ‖B‖ := by ring

theorem exp_mem_subalgebra (S : Subalgebra ℂ (Op ι)) {X : Op ι} (hX : X ∈ S) :
    exp X ∈ S := by
  have hclosed : IsClosed (S : Set (Op ι)) :=
    Submodule.isClosed_of_finiteDimensional S.toSubmodule
  have hsum : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • X ^ n) (exp X) :=
    expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℂ) X (by simp [expSeries_radius_eq_top])
  have hmem : ∀ n : ℕ, (∑ k ∈ Finset.range n, ((k.factorial : ℂ)⁻¹) • X ^ k) ∈ (S : Set (Op ι)) := by
    intro n
    exact S.sum_mem fun k _ => S.smul_mem (S.pow_mem hX k) _
  exact hclosed.mem_of_tendsto hsum.tendsto_sum_nat (Filter.Eventually.of_forall hmem)

theorem heis_mem_subalgebra (S : Subalgebra ℂ (Op ι)) {H B : Op ι}
    (hH : H ∈ S) (hB : B ∈ S) (t : ℝ) : heis H t B ∈ S := by
  unfold heis
  have h1 : t • (Complex.I • H) ∈ S := by
    rw [show t • (Complex.I • H) = ((t : ℂ) * Complex.I) • H by
      rw [mul_smul, Complex.coe_smul]]
    exact S.smul_mem hH _
  exact S.mul_mem (S.mul_mem (exp_mem_subalgebra S h1) hB)
    (exp_mem_subalgebra S (S.neg_mem h1))

end Basic

section Calculus

theorem hasDerivAt_exp_smul_left (X : Op ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • X)) (X * exp (t • X)) t := by
  simpa using hasDerivAt_exp_smul_const' X t

theorem hasDerivAt_exp_smul_right (X : Op ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • X)) (exp (t • X) * X) t := by
  simpa using hasDerivAt_exp_smul_const X t

theorem hasDerivAt_exp_neg_smul_left (X : Op ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (-(s • X))) (-(X * exp (-(t • X)))) t := by
  have h := hasDerivAt_exp_smul_left (-X) t
  simpa [smul_neg, neg_mul] using h

theorem hasDerivAt_exp_neg_smul_right (X : Op ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (-(s • X))) (-(exp (-(t • X)) * X)) t := by
  have h := hasDerivAt_exp_smul_right (-X) t
  simpa [smul_neg, mul_neg] using h

theorem continuous_exp_smul (X : Op ι) : Continuous (fun s : ℝ => exp (s • X)) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_left X t).continuousAt

theorem continuous_exp_neg_smul (X : Op ι) : Continuous (fun s : ℝ => exp (-(s • X))) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_neg_smul_left X t).continuousAt

theorem hasDerivAt_heis (H B : Op ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ => heis H s B) (Complex.I • Cmt H (heis H t B)) t := by
  let X := Complex.I • H
  have h1 := (hasDerivAt_exp_smul_left X t).mul_const B
  have h2 := hasDerivAt_exp_neg_smul_right X t
  have h3 : HasDerivAt (fun s : ℝ => (exp (s • X) * B) * exp (-(s • X)))
      ((X * exp (t • X) * B) * exp (-(t • X)) +
        (exp (t • X) * B) * (-(exp (-(t • X)) * X))) t := h1.mul h2
  have heq : (X * exp (t • X) * B) * exp (-(t • X)) +
      (exp (t • X) * B) * (-(exp (-(t • X)) * X)) = Complex.I • Cmt H (heis H t B) := by
    simp only [heis, X, Cmt, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc, Matrix.mul_neg, sub_eq_add_neg, smul_add, smul_neg]
  rw [heq] at h3
  exact h3

theorem hasDerivAt_heis_inner (H B : Op ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ => heis H s B) (heis H t (Complex.I • Cmt H B)) t := by
  have h := hasDerivAt_heis H B t
  have heq : heis H t (Complex.I • Cmt H B) = Complex.I • Cmt H (heis H t B) := by
    rw [heis_smul, heis_cmt, heis_of_commute (Commute.refl H) t]
  rw [heq]
  exact h

theorem heis_continuous (H B : Op ι) : Continuous (fun t : ℝ => heis H t B) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_heis H B t).continuousAt

theorem norm_sub_le_integral_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F F' : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hd : ∀ s ∈ Set.uIcc 0 t, HasDerivAt F (F' s) s)
    (hc : ContinuousOn F' (Set.uIcc 0 t)) :
    ‖F t - F 0‖ ≤ ∫ s in (0 : ℝ)..t, ‖F' s‖ := by
  have hi : IntervalIntegrable F' volume 0 t := hc.intervalIntegrable
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  exact intervalIntegral.norm_integral_le_integral_norm ht

theorem norm_le_norm_zero_add_integral_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F F' : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hd : ∀ s ∈ Set.uIcc 0 t, HasDerivAt F (F' s) s)
    (hc : ContinuousOn F' (Set.uIcc 0 t)) :
    ‖F t‖ ≤ ‖F 0‖ + ∫ s in (0 : ℝ)..t, ‖F' s‖ := by
  have htri : ‖F t‖ ≤ ‖F 0‖ + ‖F t - F 0‖ := by
    simpa [add_sub_cancel] using norm_add_le (F 0) (F t - F 0)
  exact htri.trans (add_le_add le_rfl (norm_sub_le_integral_deriv ht hd hc))

/-- 1D scalar Grönwall inequality via a direct exponential integrating factor. -/
theorem gronwall {W : ℝ → ℝ} {a v : ℝ} (hW : Continuous W) (hv : 0 ≤ v)
    (h : ∀ t : ℝ, 0 ≤ t → W t ≤ a + v * ∫ s in (0 : ℝ)..t, W s) :
    ∀ t : ℝ, 0 ≤ t → W t ≤ a * Real.exp (v * t) := by
  intro t ht
  let I : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, W s
  have hI : ∀ u : ℝ, HasDerivAt I (W u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hW.intervalIntegrable 0 u)
      (hW.stronglyMeasurableAtFilter _ _) hW.continuousAt
  let Φ : ℝ → ℝ := fun u => -(Real.exp (-(v * u)) * (a + v * I u))
  have hΦ : ∀ u : ℝ, HasDerivAt Φ
      (-((-v) * Real.exp (-(v * u)) * (a + v * I u) +
        Real.exp (-(v * u)) * (v * W u))) u := by
    intro u
    have hlin : HasDerivAt (fun x : ℝ => -(v * x)) (-v) u := by
      have h0 : HasDerivAt (fun x : ℝ => v * x) v u := by
        simpa using (hasDerivAt_id u).const_mul v
      exact h0.neg
    have he : HasDerivAt (fun x : ℝ => Real.exp (-(v * x))) ((-v) * Real.exp (-(v * u))) u := by
      simpa [mul_comm, Function.comp_def] using (Real.hasDerivAt_exp (-(v * u))).comp u hlin
    have h2 : HasDerivAt (fun x : ℝ => a + v * I x) (v * W u) u := by
      simpa using ((hI u).const_mul v).const_add a
    exact (he.mul h2).neg
  have hmono : MonotoneOn Φ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hΦ u).continuousAt.continuousWithinAt)
      (fun u _ => (hΦ u).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    rw [interior_Ici] at hu
    rw [(hΦ u).deriv]
    have hWu := h u hu.le
    have hexp : 0 < Real.exp (-(v * u)) := Real.exp_pos _
    have hdiff : 0 ≤ v * (a + v * I u - W u) := mul_nonneg hv (sub_nonneg.mpr hWu)
    have hmul : 0 ≤ Real.exp (-(v * u)) * (v * (a + v * I u - W u)) :=
      mul_nonneg hexp.le hdiff
    linarith
  have hle := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
  simp only [Φ, I, intervalIntegral.integral_same, mul_zero, neg_zero, Real.exp_zero,
    add_zero, one_mul] at hle
  have h1 : Real.exp (-(v * t)) * (a + v * I t) ≤ a := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (v * t)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2
  exact (h t ht).trans (by linarith)

theorem hasDerivAt_heis_neg_comp (K : Op ι) {G : ℝ → Op ι} {G' : Op ι} {s : ℝ}
    (hG : HasDerivAt G G' s) :
    HasDerivAt (fun u : ℝ => heis K (-u) (G u))
      (heis K (-s) (G' - Complex.I • Cmt K (G s))) s := by
  let X := Complex.I • K
  have h1 : HasDerivAt (fun u : ℝ => exp ((-u) • X)) (-(X * exp (-(s • X)))) s := by
    simpa [neg_smul] using hasDerivAt_exp_neg_smul_left X s
  have h2 : HasDerivAt (fun u : ℝ => exp (-((-u) • X))) (exp (s • X) * X) s := by
    simpa [neg_smul, neg_neg] using hasDerivAt_exp_smul_right X s
  have hprod := (h1.mul hG).mul h2
  have hcomm_E1 : exp (-(s • X)) * X = X * exp (-(s • X)) := by
    let +nondep : NormedAlgebra ℚ (Op ι) := NormedAlgebra.restrictScalars ℚ ℝ (Op ι)
    have hc : Commute (-(s • X)) X := by
      simpa [neg_smul] using (Commute.refl X).smul_left (-s)
    exact hc.exp_left.eq
  have hcomm_E2 : X * exp (s • X) = exp (s • X) * X := by
    let +nondep : NormedAlgebra ℚ (Op ι) := NormedAlgebra.restrictScalars ℚ ℝ (Op ι)
    exact ((Commute.refl X).smul_right s).exp_right.eq
  refine hprod.congr_deriv ?_
  set E₁ := exp (-(s • X))
  set E₂ := exp (s • X)
  have he1 : exp ((-s) • X) = E₁ := by rw [neg_smul]
  have he2 : exp (-((-s) • X)) = E₂ := by rw [neg_smul, neg_neg]
  change (-(X * E₁) * G s + exp ((-s) • X) * G') * exp (-((-s) • X)) +
      exp ((-s) • X) * G s * (E₂ * X) = heis K (-s) (G' - Complex.I • Cmt K (G s))
  rw [he1, he2, ← hcomm_E1, ← hcomm_E2]
  simp only [heis, he1, he2, X, Cmt, smul_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.add_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc]
  abel

/-- Duhamel comparison between real-time evolutions generated by two Hermitian Hamiltonians. -/
theorem heis_diff_norm_le {H H' : Op ι} (hH : H.IsHermitian) (A : Op ι) {t : ℝ} (ht : 0 ≤ t) :
    ‖heis H t A - heis H' t A‖ ≤ ∫ s in (0 : ℝ)..t, ‖Cmt (H - H') (heis H' s A)‖ := by
  let F : ℝ → Op ι := fun s => heis H (-s) (heis H' s A)
  have hF : ∀ s : ℝ, HasDerivAt F
      (heis H (-s) (Complex.I • Cmt (H' - H) (heis H' s A))) s := by
    intro s
    refine (hasDerivAt_heis_neg_comp H (hasDerivAt_heis H' A s)).congr_deriv ?_
    congr 1
    simp only [Cmt, Matrix.sub_mul, Matrix.mul_sub, smul_sub]
    abel
  have hcont : Continuous (fun s => heis H (-s) (Complex.I • Cmt (H' - H) (heis H' s A))) := by
    let X := Complex.I • H
    have hE1 : Continuous (fun s : ℝ => exp ((-s) • X)) := by
      simpa [neg_smul] using continuous_exp_neg_smul X
    have hE2 : Continuous (fun s : ℝ => exp (-((-s) • X))) := by
      simpa [neg_smul, neg_neg] using continuous_exp_smul X
    have hY : Continuous (fun s : ℝ => heis H' s A) := heis_continuous H' A
    have hC : Continuous (fun s : ℝ => Complex.I • Cmt (H' - H) (heis H' s A)) :=
      ((continuous_const.mul hY).sub (hY.mul continuous_const)).const_smul Complex.I
    exact (hE1.mul hC).mul hE2
  have hbound := norm_sub_le_integral_deriv ht (fun s _ => hF s) hcont.continuousOn
  have h0 : F 0 = A := by simp [F, heis_zero]
  have hnorm_lhs : ‖heis H t A - heis H' t A‖ = ‖F t - F 0‖ := by
    have hstep : heis H (-t) (heis H t A - heis H' t A) = A - F t := by
      rw [heis_sub_op, heis_add, neg_add_cancel, heis_zero]
    rw [← heis_norm hH (-t), hstep, h0, norm_sub_rev]
  rw [hnorm_lhs]
  refine hbound.trans (le_of_eq (intervalIntegral.integral_congr fun s _ => ?_))
  rw [heis_norm hH (-s), norm_smul, Complex.norm_I, one_mul]
  have hrev : Cmt (H' - H) (heis H' s A) = -Cmt (H - H') (heis H' s A) := by
    simp only [Cmt, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [hrev, norm_neg]

private theorem cmt_smul_left (c : ℂ) (X B : Op ι) : Cmt (c • X) B = c • Cmt X B := by
  rw [Cmt, Cmt, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

private theorem cmt_jacobi_of_commute (H₁ H₂ Y B : Op ι) (hcomm : Commute H₂ B) :
    Cmt (Complex.I • Cmt (H₁ + H₂) Y) B - Complex.I • Cmt H₂ (Cmt Y B) =
      Complex.I • Cmt (Cmt H₁ Y) B := by
  have hcomm_eq : H₂ * B = B * H₂ := hcomm.eq
  have hB1 : H₂ * (B * Y) = B * (H₂ * Y) := by
    rw [← Matrix.mul_assoc, hcomm_eq, Matrix.mul_assoc]
  have hB2 : Y * (H₂ * B) = Y * (B * H₂) := by rw [hcomm_eq]
  have hbase : Cmt (Cmt (H₁ + H₂) Y) B - Cmt H₂ (Cmt Y B) = Cmt (Cmt H₁ Y) B := by
    simp only [Cmt, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc] at hB1 hB2 ⊢
    rw [hB1, hB2]
    abel
  rw [cmt_smul_left, ← smul_sub, hbase]

private theorem continuous_cmt_left (X : Op ι) {f : ℝ → Op ι} (hf : Continuous f) :
    Continuous (fun s => Cmt X (f s)) := by
  change Continuous (fun s => X * f s - f s * X)
  exact (continuous_const.mul hf).sub (hf.mul continuous_const)

private theorem continuous_cmt_right {f : ℝ → Op ι} (hf : Continuous f) (Y : Op ι) :
    Continuous (fun s => Cmt (f s) Y) := by
  change Continuous (fun s => f s * Y - Y * f s)
  exact (hf.mul continuous_const).sub (continuous_const.mul hf)

private theorem continuous_heis_neg_comp (K : Op ι) {f : ℝ → Op ι} (hf : Continuous f) :
    Continuous (fun s => heis K (-s) (f s)) := by
  let X := Complex.I • K
  have hE1 : Continuous (fun s : ℝ => exp ((-s) • X)) := by
    simpa [neg_smul] using continuous_exp_neg_smul X
  have hE2 : Continuous (fun s : ℝ => exp (-((-s) • X))) := by
    simpa [neg_smul, neg_neg] using continuous_exp_smul X
  exact (hE1.mul hf).mul hE2

private theorem cmt_heis_hasDerivAt (H₁ H₂ A B : Op ι) (hcomm : Commute H₂ B) (s : ℝ) :
    HasDerivAt (fun u : ℝ => heis H₂ (-u) (Cmt (heis (H₁ + H₂) u A) B))
      (heis H₂ (-s) (Complex.I • Cmt (Cmt H₁ (heis (H₁ + H₂) s A)) B)) s := by
  have ha := hasDerivAt_heis (H₁ + H₂) A s
  have h3 : HasDerivAt (fun u : ℝ => Cmt (heis (H₁ + H₂) u A) B)
      (Cmt (Complex.I • Cmt (H₁ + H₂) (heis (H₁ + H₂) s A)) B) s :=
    (ha.mul_const B).sub (ha.const_mul B)
  refine (hasDerivAt_heis_neg_comp H₂ h3).congr_deriv ?_
  congr 1
  exact cmt_jacobi_of_commute H₁ H₂ (heis (H₁ + H₂) s A) B hcomm

/-- Nachtergaele–Sims commutator integral bound: splitting `H = H₁ + H₂` where
`H₂` commutes with `B` removes `H₂` completely from the differential inequality. -/
theorem cmt_heis_norm_le {H₁ H₂ : Op ι} (hH₂ : H₂.IsHermitian) {A B : Op ι}
    (hcomm : Commute H₂ B) {t : ℝ} (ht : 0 ≤ t) :
    ‖Cmt (heis (H₁ + H₂) t A) B‖ ≤
      ‖Cmt A B‖ + ∫ s in (0 : ℝ)..t, ‖Cmt (Cmt H₁ (heis (H₁ + H₂) s A)) B‖ := by
  let F : ℝ → Op ι := fun s => heis H₂ (-s) (Cmt (heis (H₁ + H₂) s A) B)
  have hcont : Continuous (fun s => heis H₂ (-s) (Complex.I • Cmt (Cmt H₁ (heis (H₁ + H₂) s A)) B)) :=
    continuous_heis_neg_comp H₂
      ((continuous_cmt_right (continuous_cmt_left H₁ (heis_continuous (H₁ + H₂) A)) B).const_smul Complex.I)
  have hbound := norm_le_norm_zero_add_integral_deriv ht
    (fun s _ => cmt_heis_hasDerivAt H₁ H₂ A B hcomm s) hcont.continuousOn
  have hFt : ‖F t‖ = ‖Cmt (heis (H₁ + H₂) t A) B‖ := heis_norm hH₂ (-t) _
  have hF0 : F 0 = Cmt A B := by simp [F, heis_zero]
  change ‖F t‖ ≤ ‖F 0‖ + _ at hbound
  rw [hFt, hF0] at hbound
  refine hbound.trans (add_le_add le_rfl (le_of_eq ?_))
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [heis_norm hH₂ (-s), norm_smul, Complex.norm_I, one_mul]

/-- Complex interaction-picture bound: if `K₀` is Hermitian, then for ANY (possibly
non-Hermitian) perturbation `V`, the evolved operator `heis (K₀ + V) t B` grows at
most as `‖B‖ * exp (2 * ‖V‖ * |t|)`, completely independent of `‖K₀‖`. -/
theorem heis_perturb_norm_le_nonneg {K₀ : Op ι} (hK : K₀.IsHermitian) (V B : Op ι)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖heis (K₀ + V) t B‖ ≤ ‖B‖ * Real.exp (2 * ‖V‖ * t) := by
  let A := Complex.I • (K₀ + V)
  let C := Complex.I • K₀
  let U : ℝ → Op ι := fun s => exp (s • A) * exp (-(s • C))
  let W : ℝ → Op ι := fun s => exp (s • C) * exp (-(s • A))
  have hU_deriv : ∀ s : ℝ, HasDerivAt U (U s * heis K₀ s (Complex.I • V)) s := by
    intro s
    have h1 := hasDerivAt_exp_smul_right A s
    have h2 := hasDerivAt_exp_neg_smul_left C s
    have hprod : HasDerivAt U
        ((exp (s • A) * A) * exp (-(s • C)) + exp (s • A) * (-(C * exp (-(s • C))))) s :=
      h1.mul h2
    have heq : (exp (s • A) * A) * exp (-(s • C)) + exp (s • A) * (-(C * exp (-(s • C)))) =
        U s * heis K₀ s (Complex.I • V) := by
      have hAC : A - C = Complex.I • V := by simp [A, C, smul_add]
      calc (exp (s • A) * A) * exp (-(s • C)) + exp (s • A) * (-(C * exp (-(s • C))))
          = exp (s • A) * (A - C) * exp (-(s • C)) := by
            simp only [sub_eq_add_neg, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul,
              Matrix.mul_neg, Matrix.mul_assoc]
        _ = exp (s • A) * (Complex.I • V) * exp (-(s • C)) := by rw [hAC]
        _ = (exp (s • A) * (exp (-(s • C)) * exp (s • C))) * (Complex.I • V) * exp (-(s • C)) := by
            rw [exp_neg_mul_exp, Matrix.mul_one]
        _ = U s * heis K₀ s (Complex.I • V) := by
            simp only [U, heis, C, Matrix.mul_assoc]
    rw [heq] at hprod
    exact hprod
  have hW_deriv : ∀ s : ℝ, HasDerivAt W (-(heis K₀ s (Complex.I • V) * W s)) s := by
    intro s
    have h1 := hasDerivAt_exp_smul_right C s
    have h2 := hasDerivAt_exp_neg_smul_left A s
    have hprod : HasDerivAt W
        ((exp (s • C) * C) * exp (-(s • A)) + exp (s • C) * (-(A * exp (-(s • A))))) s :=
      h1.mul h2
    have heq : (exp (s • C) * C) * exp (-(s • A)) + exp (s • C) * (-(A * exp (-(s • A)))) =
        -(heis K₀ s (Complex.I • V) * W s) := by
      have hCA : C - A = -(Complex.I • V) := by simp [A, C, smul_add]
      calc (exp (s • C) * C) * exp (-(s • A)) + exp (s • C) * (-(A * exp (-(s • A))))
          = exp (s • C) * (C - A) * exp (-(s • A)) := by
            simp only [sub_eq_add_neg, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul,
              Matrix.mul_neg, Matrix.mul_assoc]
        _ = exp (s • C) * (-(Complex.I • V)) * exp (-(s • A)) := by rw [hCA]
        _ = -(exp (s • C) * (Complex.I • V) * (exp (-(s • C)) * exp (s • C)) * exp (-(s • A))) := by
            rw [exp_neg_mul_exp, Matrix.mul_one]
            simp only [Matrix.mul_neg, Matrix.neg_mul]
        _ = -(heis K₀ s (Complex.I • V) * W s) := by
            simp only [W, heis, C, Matrix.mul_assoc]
    rw [heq] at hprod
    exact hprod
  have hU_cont : Continuous (fun s => ‖U s‖) :=
    (continuous_iff_continuousAt.mpr fun s => (hU_deriv s).continuousAt).norm
  have hW_cont : Continuous (fun s => ‖W s‖) :=
    (continuous_iff_continuousAt.mpr fun s => (hW_deriv s).continuousAt).norm
  have hU_bound : ∀ s : ℝ, 0 ≤ s → ‖U s‖ ≤ 1 * Real.exp (‖V‖ * s) := by
    refine gronwall hU_cont (norm_nonneg V) fun s hs => ?_
    have h0 : ‖U 0‖ ≤ 1 := by
      simp only [U, zero_smul, neg_zero, NormedSpace.exp_zero, Matrix.mul_one]
      exact norm_one_op_le
    have hcont' : Continuous (fun r => U r * heis K₀ r (Complex.I • V)) :=
      (continuous_iff_continuousAt.mpr fun r => (hU_deriv r).continuousAt).mul
        (heis_continuous K₀ (Complex.I • V))
    have hdiff := norm_sub_le_integral_deriv hs (fun r _ => hU_deriv r) hcont'.continuousOn
    have htri : ‖U s‖ ≤ ‖U 0‖ + ‖U s - U 0‖ := by
      simpa [add_sub_cancel] using norm_add_le (U 0) (U s - U 0)
    have hint : (∫ r in (0 : ℝ)..s, ‖U r * heis K₀ r (Complex.I • V)‖) ≤
        ‖V‖ * ∫ r in (0 : ℝ)..s, ‖U r‖ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hs
        (hcont'.norm.intervalIntegrable 0 s)
        ((hU_cont.const_mul ‖V‖).intervalIntegrable 0 s) fun r _ => ?_
      calc ‖U r * heis K₀ r (Complex.I • V)‖
          ≤ ‖U r‖ * ‖heis K₀ r (Complex.I • V)‖ := norm_mul_le _ _
        _ = ‖U r‖ * ‖V‖ := by rw [heis_norm hK, norm_smul, Complex.norm_I, one_mul]
        _ = ‖V‖ * ‖U r‖ := mul_comm _ _
    linarith
  have hW_bound : ∀ s : ℝ, 0 ≤ s → ‖W s‖ ≤ 1 * Real.exp (‖V‖ * s) := by
    refine gronwall hW_cont (norm_nonneg V) fun s hs => ?_
    have h0 : ‖W 0‖ ≤ 1 := by
      simp only [W, zero_smul, neg_zero, NormedSpace.exp_zero, Matrix.mul_one]
      exact norm_one_op_le
    have hcont' : Continuous (fun r => -(heis K₀ r (Complex.I • V) * W r)) :=
      ((heis_continuous K₀ (Complex.I • V)).mul
        (continuous_iff_continuousAt.mpr fun r => (hW_deriv r).continuousAt)).neg
    have hdiff := norm_sub_le_integral_deriv hs (fun r _ => hW_deriv r) hcont'.continuousOn
    have htri : ‖W s‖ ≤ ‖W 0‖ + ‖W s - W 0‖ := by
      simpa [add_sub_cancel] using norm_add_le (W 0) (W s - W 0)
    have hint : (∫ r in (0 : ℝ)..s, ‖-(heis K₀ r (Complex.I • V) * W r)‖) ≤
        ‖V‖ * ∫ r in (0 : ℝ)..s, ‖W r‖ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hs
        (hcont'.norm.intervalIntegrable 0 s)
        ((hW_cont.const_mul ‖V‖).intervalIntegrable 0 s) fun r _ => ?_
      rw [norm_neg]
      calc ‖heis K₀ r (Complex.I • V) * W r‖
          ≤ ‖heis K₀ r (Complex.I • V)‖ * ‖W r‖ := norm_mul_le _ _
        _ = ‖V‖ * ‖W r‖ := by rw [heis_norm hK, norm_smul, Complex.norm_I, one_mul]
    linarith
  have hfactor : heis (K₀ + V) t B = U t * heis K₀ t B * W t := by
    simp only [heis, U, W, A, C, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (exp (-(t • (Complex.I • K₀)))) (exp (t • (Complex.I • K₀))),
      exp_neg_mul_exp, Matrix.one_mul,
      ← Matrix.mul_assoc (exp (-(t • (Complex.I • K₀)))) (exp (t • (Complex.I • K₀))),
      exp_neg_mul_exp, Matrix.one_mul]
  rw [hfactor]
  have hU1 : ‖U t‖ ≤ Real.exp (‖V‖ * t) := by simpa using hU_bound t ht
  have hW1 : ‖W t‖ ≤ Real.exp (‖V‖ * t) := by simpa using hW_bound t ht
  calc ‖U t * heis K₀ t B * W t‖
      ≤ ‖U t * heis K₀ t B‖ * ‖W t‖ := norm_mul_le _ _
    _ ≤ (‖U t‖ * ‖heis K₀ t B‖) * ‖W t‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = ‖U t‖ * ‖B‖ * ‖W t‖ := by rw [heis_norm hK]
    _ ≤ Real.exp (‖V‖ * t) * ‖B‖ * Real.exp (‖V‖ * t) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hU1 (norm_nonneg B)) hW1
          (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    _ = ‖B‖ * (Real.exp (‖V‖ * t) * Real.exp (‖V‖ * t)) := by ring
    _ = ‖B‖ * Real.exp (2 * ‖V‖ * t) := by
        rw [← Real.exp_add]
        congr 2
        ring

theorem heis_perturb_norm_le {K₀ : Op ι} (hK : K₀.IsHermitian) (V B : Op ι) (t : ℝ) :
    ‖heis (K₀ + V) t B‖ ≤ ‖B‖ * Real.exp (2 * ‖V‖ * |t|) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact heis_perturb_norm_le_nonneg hK V B ht
  · rw [abs_of_nonpos ht]
    have h1 : heis (K₀ + V) t B = heis (-K₀ + (-V)) (-t) B := by
      rw [← neg_add, heis_neg_ham, neg_neg]
    rw [h1]
    have hK' : (-K₀).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hK.eq]
    simpa [norm_neg] using heis_perturb_norm_le_nonneg hK' (-V) B (neg_nonneg.mpr ht)

end Calculus

#print axioms heis_diff_norm_le
#print axioms cmt_heis_norm_le
#print axioms heis_perturb_norm_le

end Hubbard.Ward.Locality
