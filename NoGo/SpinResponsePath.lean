module

public import NoGo.ThermoForm
public import NoGo.WardBound

@[expose] public section

/-!
# Spectral path-to-response, evenness cancellation, gauge forms, and Gibbs current

This module connects real-parameterized Hermitian operator families in a finite
matrix sector `Op ι = Matrix ι ι ℂ` directly to:
1. Exact free-energy `Curvature` via `ThermoHessian.part_curvature`, using a single
   unitary transport to the eigenbasis of `A 0` (never differentiating eigenvectors).
2. Automatic cancellation of the first-derivative squared term for even partition
   functions (such as spin-axis twists under a global π spin rotation).
3. Exact contact identity `(state k (∑ e, h_e² • T_e)).re = contact k T h` on real fields.
4. Polarization of real diagonal gauge invariance via `ThermoForm.gauge_forms` to
   obtain `Links.Response` and the Gibbs gradient-current bound `Current` via
   `WardGibbs.current_of_second`.
-/

noncomputable section

namespace Hubbard.Ward.SpinResponse

open Hubbard.Ward Hubbard.Ward.Spectral NormedSpace Matrix Finset Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology

section RealFields

variable {V E : Type}

/-- Lift a real edge/site field to a complex field. -/
def ofReal (h : E → ℝ) : E → ℂ := fun e => (h e : ℂ)

/-- Real discrete link gradient matching `Links.d`. -/
def dR (G : Links V E) (f : V → ℝ) : E → ℝ := fun e => f (G.head e) - f (G.tail e)

lemma realField_ofReal (h : E → ℝ) : RealField (ofReal h) := by
  unfold RealField
  funext e
  simp [ofReal]

lemma ofReal_re (h : E → ℝ) (e : E) : (ofReal h e).re = h e := rfl

lemma ofReal_eq_self {a : E → ℂ} (ha : RealField a) :
    ofReal (fun e => (a e).re) = a := by
  funext e
  have he : star (a e) = a e := congrFun ha e
  have him : (a e).im = 0 := by
    have hi := congrArg Complex.im he
    rw [Complex.star_def, Complex.conj_im] at hi
    linarith
  exact Complex.ext rfl him.symm

lemma ofReal_add (a b : E → ℝ) : ofReal (a + b) = ofReal a + ofReal b := by
  funext e
  simp [ofReal]

lemma ofReal_dR (G : Links V E) (f : V → ℝ) : ofReal (dR G f) = G.d (ofReal f) := by
  funext e
  simp [ofReal, dR, Links.d]

lemma dR_smul (G : Links V E) (s : ℝ) (f : V → ℝ) : dR G (s • f) = s • dR G f := by
  funext e
  simp [dR, mul_sub]

end RealFields

section UnitaryTransport

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma adjointBy_apply (U : unitary (Op ι)) (A : Op ι) :
    adjointBy U A = (U : Op ι) * A * star (U : Op ι) := rfl

lemma adjointBy_star (U : unitary (Op ι)) (A : Op ι) :
    adjointBy U (star A) = star (adjointBy U A) :=
  map_star (adjointBy U) A

lemma adjointBy_isHermitian (U : unitary (Op ι)) {A : Op ι} (h : A.IsHermitian) :
    (adjointBy U A).IsHermitian := by
  change star (adjointBy U A) = adjointBy U A
  rw [← adjointBy_star]
  exact congrArg (adjointBy U) h.eq

lemma adjointBy_star_self (U : unitary (Op ι)) (A : Op ι) :
    adjointBy (star U) (adjointBy U A) = A := by
  simp only [adjointBy_apply, Unitary.coe_star, star_star, mul_assoc]
  rw [← mul_assoc (star (U : Op ι)), U.property.1, one_mul, mul_one]

lemma adjointBy_self_star (U : unitary (Op ι)) (A : Op ι) :
    adjointBy U (adjointBy (star U) A) = A := by
  simpa only [star_star] using adjointBy_star_self (star U) A

lemma adjointBy_symm_eq (U : unitary (Op ι)) (A : Op ι) :
    (adjointBy U).symm A = adjointBy (star U) A := by
  apply (adjointBy U).injective
  change adjointBy U ((adjointBy U).symm A) = adjointBy U (adjointBy (star U) A)
  rw [StarAlgEquiv.apply_symm_apply, adjointBy_self_star]

lemma norm_unitary_le_one [Nonempty ι] (U : unitary (Op ι)) : ‖(U : Op ι)‖ ≤ 1 := by
  have hsq : ‖(U : Op ι)‖ * ‖(U : Op ι)‖ = 1 := by
    rw [← CStarRing.norm_star_mul_self, U.property.1, norm_one]
  nlinarith [norm_nonneg (U : Op ι)]

lemma norm_adjointBy_le [Nonempty ι] (U : unitary (Op ι)) (A : Op ι) :
    ‖adjointBy U A‖ ≤ ‖A‖ := by
  rw [adjointBy_apply]
  have h1 := norm_mul_le ((U : Op ι) * A) (star (U : Op ι))
  have h2 := norm_mul_le (U : Op ι) A
  have hu : ‖(U : Op ι)‖ ≤ 1 := norm_unitary_le_one U
  have hus : ‖star (U : Op ι)‖ ≤ 1 := by rw [norm_star]; exact hu
  calc
    ‖(U : Op ι) * A * star (U : Op ι)‖
        ≤ ‖(U : Op ι) * A‖ * ‖star (U : Op ι)‖ := h1
    _ ≤ (‖(U : Op ι)‖ * ‖A‖) * 1 :=
        mul_le_mul h2 hus (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ (1 * ‖A‖) * 1 := by
        nlinarith [norm_nonneg A]
    _ = ‖A‖ := by ring

lemma norm_adjointBy [Nonempty ι] (U : unitary (Op ι)) (A : Op ι) :
    ‖adjointBy U A‖ = ‖A‖ :=
  le_antisymm (norm_adjointBy_le U A)
    (by simpa only [adjointBy_star_self] using norm_adjointBy_le (star U) (adjointBy U A))

lemma part_adjointBy (U : unitary (Op ι)) (A : ℝ → Op ι) :
    part (fun s => adjointBy U (A s)) = part A := by
  funext s
  simp only [part, exp_adjointBy, tr_adjointBy]

lemma part_even_of_unitary {A : ℝ → Op ι} (W : unitary (Op ι))
    (hW : ∀ s, A (-s) = adjointBy W (A s)) (s : ℝ) :
    part A (-s) = part A s := by
  rw [part, hW s, exp_adjointBy, tr_adjointBy, part]

end UnitaryTransport

section PathCurvature

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def starCLM (ι : Type) [Fintype ι] [DecidableEq ι] : Op ι →L[ℝ] Op ι :=
  LinearMap.toContinuousLinearMap
    { toFun := star
      map_add' := star_add
      map_smul' := fun r A => by simp [star_smul] }

/-- The derivative of a Hermitian matrix path is automatically Hermitian. -/
theorem hasDerivAt_isHermitian {A : ℝ → Op ι} {B : Op ι} {t : ℝ}
    (ha : ∀ s, (A s).IsHermitian) (h : HasDerivAt A B t) : B.IsHermitian := by
  have hs : HasDerivAt (fun s => star (A s)) (star B) t := by
    simpa [Function.comp_def, starCLM] using
      (starCLM ι).hasFDerivAt.comp_hasDerivAt t h
  have heq : (fun s => star (A s)) = A := funext fun s => (ha s).eq
  rw [heq] at hs
  exact hs.unique h

/-- Evenness of the partition function eliminates the equilibrium current term at `t = 0`. -/
theorem first_deriv_zero_of_even {A B : ℝ → Op ι}
    (ha : ∀ s, (A s).IsHermitian) (h : ∀ s, HasDerivAt A (B s) s)
    (heven : ∀ s, part A (-s) = part A s) :
    (trace (B 0 * exp (A 0))).re = 0 := by
  have hd : HasDerivAt (part A) (trace (B 0 * exp (A 0))).re 0 :=
    real_deriv (trace_exp_hasDeriv (h 0) (ha 0))
  have hneg : HasDerivAt (fun s => part A (-s)) (-(trace (B 0 * exp (A 0))).re) 0 := by
    have hd0 : HasDerivAt (part A) (trace (B 0 * exp (A 0))).re (-(0 : ℝ)) := by
      simpa using hd
    simpa only [Function.comp_def, mul_neg, mul_one] using
      hd0.comp (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).neg
  have heq : (fun s => part A (-s)) = part A := funext heven
  rw [heq] at hneg
  have hsame := hd.unique hneg
  linarith

/-- General curvature formula in the fixed eigenbasis of `A 0` (no evenness needed,
so applicable to charge paths with arbitrary background orbital flux). -/
theorem part_curvature_eigen [Nonempty ι] (β : ℝ) {A B : ℝ → Op ι} {T : Op ι}
    (ha : ∀ s, (A s).IsHermitian) (h : ∀ s, HasDerivAt A (B s) s)
    (hB : HasDerivAt B T 0) :
    let h0 := ha 0
    let V := star h0.eigenvectorUnitary
    let k := h0.eigenvalues
    let B₀ := adjointBy V (B 0)
    let T₀ := adjointBy V T
    Curvature (free β (part A))
      (-((state k T₀).re + duhamel k B₀ - (state k B₀).re ^ 2) / β) := by
  intro h0 V k B₀ T₀
  let A' (s : ℝ) := adjointBy V (A s)
  let B' (s : ℝ) := adjointBy V (B s)
  have hpart : part A' = part A := part_adjointBy V A
  have ha' : ∀ s, (A' s).IsHermitian := fun s => adjointBy_isHermitian V (ha s)
  have hdA' : ∀ s, HasDerivAt A' (B' s) s := fun s => d_adjointBy V (h s)
  have hdB' : HasDerivAt B' T₀ 0 := d_adjointBy V hB
  have hA0 : A' 0 = diag k :=
    (congrArg (adjointBy V) h0.spectral_theorem).trans
      (adjointBy_star_self h0.eigenvectorUnitary (diag k))
  have hB0_herm : B₀.IsHermitian :=
    adjointBy_isHermitian V (hasDerivAt_isHermitian ha (h 0))
  have hcurv := part_curvature β ha' hdA' hdB'
  have hZ : part A' 0 = Z k := by
    rw [part, hA0, trace_diag, Complex.ofReal_re]
  have hZpos : Z k ≠ 0 := (Z_pos k).ne'
  have hmean : (trace (B₀ * exp (diag k))).re / Z k = (state k B₀).re := by
    rw [← Complex.div_ofReal_re, trace_mean]
  have hsec := normalized_second k hB0_herm T₀
  have hval :
      -(((trace (T₀ * exp (A' 0) + B' 0 * fderiv ℝ exp (A' 0) (B' 0))).re * part A' 0 -
          (trace (B' 0 * exp (A' 0))).re * (trace (B' 0 * exp (A' 0))).re) /
          (part A' 0) ^ 2) / β =
      -((state k T₀).re + duhamel k B₀ - (state k B₀).re ^ 2) / β := by
    change -(((trace (T₀ * exp (A' 0) + B₀ * fderiv ℝ exp (A' 0) B₀)).re * part A' 0 -
        (trace (B₀ * exp (A' 0))).re * (trace (B₀ * exp (A' 0))).re) /
        (part A' 0) ^ 2) / β = _
    rw [hA0, hZ]
    have h1 :
        ((trace (T₀ * exp (diag k) + B₀ * fderiv ℝ exp (diag k) B₀)).re * Z k -
          (trace (B₀ * exp (diag k))).re * (trace (B₀ * exp (diag k))).re) / (Z k) ^ 2 =
        (trace (T₀ * exp (diag k) + B₀ * fderiv ℝ exp (diag k) B₀)).re / Z k -
          ((trace (B₀ * exp (diag k))).re / Z k) ^ 2 := by
      field_simp
    rw [h1, hsec, hmean]
  rw [hval, hpart] at hcurv
  exact hcurv

/-- For an even Hermitian path, the equilibrium current vanishes and the curvature
in the fixed eigenbasis of `A 0` reduces to `-((state k T₀).re + duhamel k B₀) / β`. -/
theorem part_curvature_even [Nonempty ι] (β : ℝ) {A B : ℝ → Op ι} {T : Op ι}
    (ha : ∀ s, (A s).IsHermitian) (h : ∀ s, HasDerivAt A (B s) s)
    (hB : HasDerivAt B T 0) (heven : ∀ s, part A (-s) = part A s) :
    let h0 := ha 0
    let V := star h0.eigenvectorUnitary
    let k := h0.eigenvalues
    Curvature (free β (part A))
      (-((state k (adjointBy V T)).re + duhamel k (adjointBy V (B 0))) / β) := by
  intro h0 V k
  have hcurv := part_curvature_eigen β ha h hB
  dsimp only at hcurv
  have hzero : (state k (adjointBy V (B 0))).re = 0 := by
    have htr0 := first_deriv_zero_of_even ha h heven
    have hA0 : adjointBy V (A 0) = diag k :=
      (congrArg (adjointBy V) h0.spectral_theorem).trans
        (adjointBy_star_self h0.eigenvectorUnitary (diag k))
    have htr : trace (adjointBy V (B 0) * exp (diag k)) = trace (B 0 * exp (A 0)) := by
      rw [← hA0, exp_adjointBy, ← map_mul, tr_adjointBy]
    rw [← trace_mean, htr, Complex.div_ofReal_re, htr0, zero_div]
  change Curvature (free β (part A)) (-((state k (adjointBy V T)).re +
    duhamel k (adjointBy V (B 0)) - (state k (adjointBy V (B 0))).re ^ 2) / β) at hcurv
  rw [hzero] at hcurv
  simpa only [zero_pow two_ne_zero, sub_zero] using hcurv

end PathCurvature

section ContactAndResponse

variable {ι E V : Type} [Fintype ι] [DecidableEq ι] [Fintype E]

/-- On real link fields `h : E → ℝ`, the state expectation of the quadratic contact sum
`∑ e, h_e² T_e` matches `ThermoForm.contact`. -/
theorem state_real_sq_sum (k : ι → ℝ) (T : E → Op ι) (h : E → ℝ) :
    (state k (∑ e, ((h e ^ 2 : ℝ) : ℂ) • T e)).re = contact k T (ofReal h) := by
  simp only [map_sum, map_smul, Complex.re_sum, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, contact, ofReal,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma diagR_response (k : ι → ℝ) {X : E → Op ι} (T : E → Op ι)
    (hx : ∀ e, (X e).IsHermitian) (a : E → ℂ) :
    diagR (response k X T) a = -(contact k T a + duhamel k (W a X)) := by
  rw [diagR, response_diag k T hx, Complex.ofReal_re]

lemma response_real_diag (k : ι → ℝ) {X : E → Op ι} (T : E → Op ι)
    (hx : ∀ e, (X e).IsHermitian) {a : E → ℂ} (ha : RealField a) :
    response k X T a a = ((diagR (response k X T) a : ℝ) : ℂ) := by
  have h1 := response_diag k T hx a
  rw [ha] at h1
  rw [diagR, ha, h1, Complex.ofReal_re]

/-- Exact curvature of an even Hermitian path whose first and second derivatives at `0`
have the standard link-summed form `∑ h_e X_e` and `∑ h_e² T_e`. -/
theorem part_curvature_response [Nonempty ι] (β : ℝ) {A B : ℝ → Op ι}
    {X T : E → Op ι} {h : E → ℝ}
    (ha : ∀ s, (A s).IsHermitian) (hx : ∀ e, (X e).IsHermitian)
    (hdA : ∀ s, HasDerivAt A (B s) s)
    (hB0 : B 0 = ∑ e, (h e : ℂ) • X e)
    (hdB : HasDerivAt B (∑ e, ((h e ^ 2 : ℝ) : ℂ) • T e) 0)
    (heven : ∀ s, part A (-s) = part A s) :
    let h0 := ha 0
    let U := star h0.eigenvectorUnitary
    let k := h0.eigenvalues
    let X' := fun e => adjointBy U (X e)
    let T' := fun e => adjointBy U (T e)
    Curvature (free β (part A)) (diagR (response k X' T') (ofReal h) / β) := by
  intro h0 U k X' T'
  have hcurv := part_curvature_even β ha hdA hdB heven
  dsimp only at hcurv
  have hX' : ∀ e, (X' e).IsHermitian := fun e => adjointBy_isHermitian U (hx e)
  have hB' : adjointBy U (B 0) = W (ofReal h) X' := by
    rw [hB0, map_sum]
    simp only [map_smul, W, ofReal, X']
  have hT' : adjointBy U (∑ e, ((h e ^ 2 : ℝ) : ℂ) • T e) =
      ∑ e, ((h e ^ 2 : ℝ) : ℂ) • T' e := by
    rw [map_sum]
    simp only [map_smul, T']
  rw [hB', hT', state_real_sq_sum, ← diagR_response k T' hX' (ofReal h)] at hcurv
  exact hcurv

end ContactAndResponse

section RealFamily

variable {ι V E : Type} [Fintype ι] [DecidableEq ι] [Fintype E]

/-- A real-parameterized Hermitian matrix family `K : (E → ℝ) → Op ι` representing
`-β H(h)` along a single spin axis, equipped with its local edge derivatives,
evenness (`Z(-h) = Z(h)`), real site-gradient gauge invariance (`Z(h + df) = Z(h)`),
and a uniform edge-contact norm bound `C`. -/
structure RealFamily (G : Links V E) (K : (E → ℝ) → Op ι) (C : ℝ) where
  X : E → Op ι
  T : E → Op ι
  herm : ∀ h, (K h).IsHermitian
  pathDeriv : ∀ h : E → ℝ, ∃ B : ℝ → Op ι,
    (∀ s, HasDerivAt (fun t => K (t • h)) (B s) s) ∧
    B 0 = ∑ e, (h e : ℂ) • X e ∧
    HasDerivAt B (∑ e, ((h e ^ 2 : ℝ) : ℂ) • T e) 0
  even : ∀ h : E → ℝ, (trace (exp (K (-h)))).re = (trace (exp (K h))).re
  gauge : ∀ (h : E → ℝ) (f : V → ℝ),
    (trace (exp (K (h + dR G f)))).re = (trace (exp (K h))).re
  posC : 0 ≤ C
  bound : ∀ e, ‖T e‖ ≤ C

namespace RealFamily

variable {G : Links V E} {K : (E → ℝ) → Op ι} {C : ℝ} (F : RealFamily G K C)

/-- Fixed unitary mapping `K 0` into diagonal form. -/
def eigenUnit : unitary (Op ι) := star (F.herm 0).eigenvectorUnitary

/-- Eigenvalues of the ungauged base operator `K 0`. -/
def eigenvals : ι → ℝ := (F.herm 0).eigenvalues

/-- First-variation edge operators transported once to the eigenbasis of `K 0`. -/
def X_diag (e : E) : Op ι := adjointBy F.eigenUnit (F.X e)

/-- Second-variation contact edge operators transported once to the eigenbasis of `K 0`. -/
def T_diag (e : E) : Op ι := adjointBy F.eigenUnit (F.T e)

/-- Complex bilinear response form on `E → ℂ` built via `ThermoForm.response`. -/
def form : Form E := response F.eigenvals F.X_diag F.T_diag

/-- Real trace partition function along the ray `t ↦ K (t • h)`. -/
def rayZ (F : RealFamily G K C) (h : E → ℝ) (t : ℝ) : ℝ :=
  let _ := F
  part (fun s => K (s • h)) t

lemma X_herm (e : E) : (F.X e).IsHermitian := by
  classical
  let h : E → ℝ := Pi.single e 1
  obtain ⟨B, hB, hB0, _⟩ := F.pathDeriv h
  have hBh : (B 0).IsHermitian :=
    hasDerivAt_isHermitian (fun s => F.herm (s • h)) (hB 0)
  have hsum : ∑ e', (h e' : ℂ) • F.X e' = F.X e := by
    rw [Finset.sum_eq_single e]
    · simp [h]
    · intro b _ hbe
      simp [h, Pi.single_eq_of_ne hbe]
    · intro he
      exact absurd (mem_univ e) he
  rwa [hB0, hsum] at hBh

lemma X_diag_herm (e : E) : (F.X_diag e).IsHermitian :=
  adjointBy_isHermitian F.eigenUnit (F.X_herm e)

lemma rayZ_pos [Nonempty ι] (h : E → ℝ) (t : ℝ) : 0 < F.rayZ h t :=
  part_pos (A := fun s => K (s • h)) (F.herm (t • h))

lemma rayZ_even (h : E → ℝ) (t : ℝ) : F.rayZ h (-t) = F.rayZ h t := by
  change (trace (exp (K ((-t) • h)))).re = (trace (exp (K (t • h)))).re
  rw [neg_smul]
  exact F.even (t • h)

lemma rayZ_gauge (h : E → ℝ) (f : V → ℝ) (t : ℝ) :
    F.rayZ (h + dR G f) t = F.rayZ h t := by
  change (trace (exp (K (t • (h + dR G f))))).re = (trace (exp (K (t • h)))).re
  rw [smul_add, ← dR_smul]
  exact F.gauge (t • h) (t • f)

/-- Exact free-energy curvature along any real link profile `h : E → ℝ`. -/
theorem ray_curvature [Nonempty ι] (β : ℝ) (h : E → ℝ) :
    Curvature (free β (F.rayZ h)) (diagR F.form (ofReal h) / β) := by
  obtain ⟨B, hB, hB0, hB'⟩ := F.pathDeriv h
  have hcurv := part_curvature_response β
    (A := fun s => K (s • h)) (B := B) (X := F.X) (T := F.T) (h := h)
    (fun s => F.herm (s • h)) F.X_herm hB hB0 hB' (F.rayZ_even h)
  have hK0 : K ((0 : ℝ) • h) = K 0 := by rw [zero_smul]
  have hdiag :
      ∀ (h₀ : (K ((0 : ℝ) • h)).IsHermitian),
        diagR (response h₀.eigenvalues
          (fun e => adjointBy (star h₀.eigenvectorUnitary) (F.X e))
          (fun e => adjointBy (star h₀.eigenvectorUnitary) (F.T e))) (ofReal h) =
        diagR F.form (ofReal h) := by
    intro h₀
    revert h₀
    rw [hK0]
    intro h₀
    rw [Subsingleton.elim h₀ (F.herm 0)]
    rfl
  dsimp only at hcurv
  rw [hdiag] at hcurv
  exact hcurv

/-- Exact `β * spin = diagR R (ofReal h)` identity for every real profile `h`. -/
theorem spinEq [Nonempty ι] {β : ℝ} (hβ : β ≠ 0) (h : E → ℝ) :
    β * (diagR F.form (ofReal h) / β) = diagR F.form (ofReal h) :=
  mul_div_cancel₀ _ hβ

/-- Real diagonal gauge invariance of `F.form` derived from exact equality of
partition functions `Z(h + df) = Z(h)` via `curvature_unique`. -/
theorem real_diag_gauge [Nonempty ι] (f : V → ℂ) (a : E → ℂ)
    (hf : RealField f) (ha : RealField a) :
    F.form (a + G.d f) (a + G.d f) = F.form a a := by
  let fR : V → ℝ := fun v => (f v).re
  let aR : E → ℝ := fun e => (a e).re
  have hfeq : ofReal fR = f := ofReal_eq_self hf
  have haeq : ofReal aR = a := ofReal_eq_self ha
  have hsum : ofReal (aR + dR G fR) = a + G.d f := by
    rw [ofReal_add, ofReal_dR, haeq, hfeq]
  have hreal_sum : RealField (a + G.d f) := by
    rw [← hsum]
    exact realField_ofReal _
  have hc1 := F.ray_curvature 1 (aR + dR G fR)
  have hc2 := F.ray_curvature 1 aR
  have hray_eq : F.rayZ (aR + dR G fR) = F.rayZ aR := funext (F.rayZ_gauge aR fR)
  rw [hray_eq] at hc1
  have huniq := curvature_unique hc1 hc2
  simp only [div_one, hsum, haeq] at huniq
  rw [form, response_real_diag _ _ F.X_diag_herm hreal_sum,
    response_real_diag _ _ F.X_diag_herm ha, ← form, huniq]

/-- `Links.Response` on the full complex space `E → ℂ`, obtained by polarizing real
diagonal gauge invariance via `ThermoForm.gauge_forms` and bounding the contact term
via `ThermoForm.response_upper`. -/
theorem linksResponse [Nonempty ι] : G.Response F.form C where
  posC := F.posC
  upper := fun a => response_upper F.eigenvals F.X_diag_herm
    (fun e => by rw [T_diag, norm_adjointBy]; exact F.bound e) a
  gaugeL := gauge_forms G F.form (response_symm F.eigenvals F.X_diag F.T_diag) F.real_diag_gauge
  gaugeR := fun f a => by
    rw [form, response_symm, ← form]
    exact gauge_forms G F.form (response_symm F.eigenvals F.X_diag F.T_diag) F.real_diag_gauge f a

/-- Gibbs gradient-current control `Current` in the eigenbasis of `K 0`, derived from
`Links.Response`, `response_diag`, `contact_le`, and `WardGibbs.current_of_second`. -/
theorem gibbsCurrent [Nonempty ι] :
    Current G.fields (state F.eigenvals) (Real.sqrt (2 * C))
      (fun e => dress F.eigenvals (F.X_diag e)) := by
  have hr := F.linksResponse
  refine current_of_second F.eigenvals G.fields F.X_diag
    (fun f => contact F.eigenvals F.T_diag (G.d f)) C ?_ ?_
  · intro f
    have h0 : F.form (G.d f) (star (G.d f)) = 0 := hr.gaugeL f (star (G.d f))
    rw [form, response_diag F.eigenvals F.T_diag F.X_diag_herm] at h0
    have hre := congrArg Complex.re h0
    simp only [Complex.ofReal_re, Complex.zero_re, neg_eq_zero] at hre
    exact hre
  · intro f
    exact contact_le F.eigenvals
      (fun e => by rw [T_diag, norm_adjointBy]; exact F.bound e) (G.d f)

end RealFamily
end RealFamily

#print axioms part_curvature_eigen
#print axioms part_curvature_even
#print axioms part_curvature_response
#print axioms RealFamily.ray_curvature
#print axioms RealFamily.linksResponse
#print axioms RealFamily.gibbsCurrent

end Hubbard.Ward.SpinResponse
