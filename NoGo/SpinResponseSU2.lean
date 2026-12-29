module

public import NoGo.SpinResponseFock
public import NoGo.WeakWard
public import NoGo.WardSylvester

@[expose] public section

/-!
# Full SU(2)-gauged physical CAR Hubbard model, local gauge invariance, and 3-axis currents

This module constructs the full `SU(2)`-gauged physical CAR Hubbard Hamiltonian
`su2K : Config E → Op (SecConfig L P)` on Fock space (`Config E = E → M₂` from
`NoGo/WeakRotation.lean`) and proves unconditionally:
1. Exact one-body CAR commutation relation `[cre a * ann b, cre c * ann d]` and
   the site-local `SU(2)` unitary generator `siteU P hP A t = exp (t • toMat P (siteGen A))`.
2. Exact local `SU(2)` gauge transformation:
   `adjointBy (siteU A t) (su2K u) = su2K (fun e => exp(t A_{tail e}) * u e * exp(-t A_{head e}))`,
   leaving the density interaction `densityInt W` strictly invariant.
3. Exact global `σ_z` and `σ_x` symmetries, real analyticity at `u = 1`, and
   `WeakWard.Symmetries` for the normalized partition ratio `su2W`.
4. Exact match on the `z`-ray `zPath h t` with `fockPeierls.K_spin`, yielding
   `WeakWard.SecondTaylor su2W (fockPeierls.spinForm hβ)`.
5. Global `π/2` spin-rotation unitaries `U_y` (`az ↦ ax`) and `U_x` (`az ↦ ay`)
   commuting with `K(0)`, transferring the `z`-axis Gibbs `Current` bound to both
   the `x`-axis and `y`-axis dressed edge currents with the exact same constant `√(2 β b)`.
-/

noncomputable section

namespace Hubbard.Ward.SpinResponse

open Hubbard.Ward Hubbard.Ward.Spectral Hubbard.Ward.Geometry
open Hubbard.GraphPair Hubbard.GraphPair.Reflect
open NormedSpace Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

section CARCommutator

variable {Δ : ℕ} {L : Graph Δ}

private lemma swap_cre_cre (a b : Mode L) : cre a * cre b = -(cre b * cre a) := by
  by_cases h : a = b
  · subst b; rw [cre_nil, neg_zero]
  · exact cre_cre a b h

private lemma op_neg_mul (A B : GraphPair.Op L) : (-A) * B = -(A * B) := by
  apply LinearMap.ext; intro ψ; simp [mul_apply_eq_comp]

private lemma op_mul_neg (A B : GraphPair.Op L) : A * (-B) = -(A * B) := by
  apply LinearMap.ext; intro ψ; simp [mul_apply_eq_comp]

private lemma cre_bilinear (a b c : Mode L) :
    cre a * ann b * cre c - cre c * (cre a * ann b) =
      if b = c then cre a else 0 := by
  calc
    cre a * ann b * cre c - cre c * (cre a * ann b)
        = cre a * (ann b * cre c) - (cre c * cre a) * ann b := by simp only [mul_assoc]
    _ = cre a * (ann b * cre c) + cre a * (cre c * ann b) := by
          rw [swap_cre_cre c a, op_neg_mul, sub_neg_eq_add, mul_assoc]
    _ = cre a * (ann b * cre c + cre c * ann b) := by rw [← mul_add]
    _ = cre a * (if b = c then 1 else 0) := by rw [swap_ann_cre]
    _ = if b = c then cre a else 0 := by split_ifs <;> simp

/-- Universal one-body CAR Lie-algebra commutator:
`[c†_a c_b, c†_c c_d] = δ_{b,c} c†_a c_d - δ_{a,d} c†_c c_b`. -/
theorem cre_ann_comm (a b c d : Mode L) :
    (cre a * ann b) * (cre c * ann d) - (cre c * ann d) * (cre a * ann b) =
      (if b = c then cre a * ann d else 0) - (if a = d then cre c * ann b else 0) := by
  have h1 : (cre a * ann b) * cre c - cre c * (cre a * ann b) =
      if b = c then cre a else 0 := cre_bilinear a b c
  have h2 : (cre a * ann b) * ann d - ann d * (cre a * ann b) =
      -(if d = a then ann b else 0) := by
    have ha := ann_bilinear d a b
    unfold bracket at ha
    rw [← ha, neg_sub]
  have hderiv :
      (cre a * ann b) * (cre c * ann d) - (cre c * ann d) * (cre a * ann b) =
      ((cre a * ann b) * cre c - cre c * (cre a * ann b)) * ann d +
        cre c * ((cre a * ann b) * ann d - ann d * (cre a * ann b)) := by
    simp only [sub_mul, mul_sub, mul_assoc]
    abel
  rw [hderiv, h1, h2]
  by_cases hbc : b = c <;> by_cases had : a = d
  · subst hbc; subst had
    simp only [↓reduceIte, op_mul_neg, sub_eq_add_neg]
  · have hda : d ≠ a := Ne.symm had
    simp only [hbc, had, hda, ↓reduceIte, neg_zero, mul_zero, add_zero, sub_zero]
  · subst had
    simp only [hbc, ↓reduceIte, zero_mul, zero_add, op_mul_neg, zero_sub]
  · have hda : d ≠ a := Ne.symm had
    simp only [hbc, had, hda, ↓reduceIte, zero_mul, neg_zero, mul_zero, add_zero, sub_zero]

/-- Site-local `2 × 2` spin generator on the full CAR Fock space. -/
def siteGen (A : Site L → M₂) : GraphPair.Op L :=
  ∑ i : Site L, ∑ r₁ : Spin, ∑ r₂ : Spin, (A i r₁ r₂) • (cre (i, r₁) * ann (i, r₂))

lemma preservesSec_siteGen {P : Finset (Mode L) → Prop} (hP : SpinSector L P)
    (A : Site L → M₂) : PreservesSec P (siteGen A) :=
  preservesSec_sum fun _ => preservesSec_sum fun _ => preservesSec_sum fun _ =>
    preservesSec_smul (hP.hop _ _) _

private lemma op_smul_sub (c : ℂ) (X Y : GraphPair.Op L) : c • (X - Y) = c • X - c • Y := by
  apply LinearMap.ext; intro ψ; simp [smul_sub]

lemma siteGen_comm_cre_ann (A : Site L → M₂) (j k : Site L) (s₁ s₂ : Spin) :
    siteGen A * (cre (j, s₁) * ann (k, s₂)) - (cre (j, s₁) * ann (k, s₂)) * siteGen A =
      (∑ r₁ : Spin, A j r₁ s₁ • (cre (j, r₁) * ann (k, s₂))) -
      (∑ r₂ : Spin, A k s₂ r₂ • (cre (j, s₁) * ann (k, r₂))) := by
  have hterm (i : Site L) (r₁ r₂ : Spin) :
      (A i r₁ r₂ • (cre (i, r₁) * ann (i, r₂))) * (cre (j, s₁) * ann (k, s₂)) -
        (cre (j, s₁) * ann (k, s₂)) * (A i r₁ r₂ • (cre (i, r₁) * ann (i, r₂))) =
      A i r₁ r₂ • (if (i, r₂) = (j, s₁) then cre (i, r₁) * ann (k, s₂) else 0) -
      A i r₁ r₂ • (if (i, r₁) = (k, s₂) then cre (j, s₁) * ann (i, r₂) else 0) := by
    rw [smul_mul_assoc, mul_smul_comm, ← op_smul_sub, cre_ann_comm, op_smul_sub]
  simp only [siteGen, Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  have hinner :
      (∑ i : Site L,
        ((∑ r₁ : Spin, ∑ r₂ : Spin, A i r₁ r₂ • (cre (i, r₁) * ann (i, r₂)) *
            (cre (j, s₁) * ann (k, s₂))) -
          ∑ r₁ : Spin, ∑ r₂ : Spin, (cre (j, s₁) * ann (k, s₂)) *
            (A i r₁ r₂ • (cre (i, r₁) * ann (i, r₂))))) =
      (∑ i : Site L, ∑ r₁ : Spin, ∑ r₂ : Spin,
        A i r₁ r₂ • (if (i, r₂) = (j, s₁) then cre (i, r₁) * ann (k, s₂) else 0)) -
      (∑ i : Site L, ∑ r₁ : Spin, ∑ r₂ : Spin,
        A i r₁ r₂ • (if (i, r₁) = (k, s₂) then cre (j, s₁) * ann (i, r₂) else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r₂ _ => hterm i r₁ r₂
  rw [hinner]
  congr 1
  · rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.sum_eq_single s₁]
      · exact congrArg (A j r₁ s₁ • ·) (ite_eq_left rfl)
      · intro r₂ _ hr
        have hne : (j, r₂) ≠ (j, s₁) := fun h => hr (Prod.mk.inj h).2
        rw [ite_eq_right hne, smul_zero]
      · intro hs; exact absurd (mem_univ s₁) hs
    · intro i _ hij
      refine Finset.sum_eq_zero fun r₁ _ => Finset.sum_eq_zero fun r₂ _ => ?_
      have hne : (i, r₂) ≠ (j, s₁) := fun h => hij (Prod.mk.inj h).1
      rw [ite_eq_right hne, smul_zero]
    · intro hj; exact absurd (mem_univ j) hj
  · rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single s₂]
      · refine Finset.sum_congr rfl fun r₂ _ => ?_
        exact congrArg (A k s₂ r₂ • ·) (ite_eq_left rfl)
      · intro r₁ _ hr
        refine Finset.sum_eq_zero fun r₂ _ => ?_
        have hne : (k, r₁) ≠ (k, s₂) := fun h => hr (Prod.mk.inj h).2
        rw [ite_eq_right hne, smul_zero]
      · intro hs; exact absurd (mem_univ s₂) hs
    · intro i _ hik
      refine Finset.sum_eq_zero fun r₁ _ => Finset.sum_eq_zero fun r₂ _ => ?_
      have hne : (i, r₁) ≠ (k, s₂) := fun h => hik (Prod.mk.inj h).1
      rw [ite_eq_right hne, smul_zero]
    · intro hk; exact absurd (mem_univ k) hk

lemma siteGen_comm_hop (A : Site L → M₂) (j k : Site L) (M : M₂) :
    siteGen A * (∑ s₁ : Spin, ∑ s₂ : Spin, M s₁ s₂ • (cre (j, s₁) * ann (k, s₂))) -
      (∑ s₁ : Spin, ∑ s₂ : Spin, M s₁ s₂ • (cre (j, s₁) * ann (k, s₂))) * siteGen A =
    ∑ r₁ : Spin, ∑ r₂ : Spin, (A j * M - M * A k) r₁ r₂ • (cre (j, r₁) * ann (k, r₂)) := by
  have hstep :
      siteGen A * (∑ s₁ : Spin, ∑ s₂ : Spin, M s₁ s₂ • (cre (j, s₁) * ann (k, s₂))) -
        (∑ s₁ : Spin, ∑ s₂ : Spin, M s₁ s₂ • (cre (j, s₁) * ann (k, s₂))) * siteGen A =
      (∑ s₁ : Spin, ∑ s₂ : Spin, M s₁ s₂ • ∑ r₁ : Spin, A j r₁ s₁ • (cre (j, r₁) * ann (k, s₂))) -
      (∑ s₁ : Spin, ∑ s₂ : Spin, M s₁ s₂ • ∑ r₂ : Spin, A k s₂ r₂ • (cre (j, s₁) * ann (k, r₂))) := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    rw [← op_smul_sub, siteGen_comm_cre_ann, op_smul_sub]
  rw [hstep]
  have h1 :
      (∑ s₁ : Spin, ∑ s₂ : Spin, M s₁ s₂ • ∑ r₁ : Spin, A j r₁ s₁ • (cre (j, r₁) * ann (k, s₂))) =
      ∑ r₁ : Spin, ∑ r₂ : Spin, (A j * M) r₁ r₂ • (cre (j, r₁) * ann (k, r₂)) := by
    simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext s₂; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [mul_comm]
  have h2 :
      (∑ s₁ : Spin, ∑ s₂ : Spin, M s₁ s₂ • ∑ r₂ : Spin, A k s₂ r₂ • (cre (j, s₁) * ann (k, r₂))) =
      ∑ r₁ : Spin, ∑ r₂ : Spin, (M * A k) r₁ r₂ • (cre (j, r₁) * ann (k, r₂)) := by
    simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.sum_comm]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r₂ _ => ?_
  rw [Matrix.sub_apply]
  exact (sub_smul _ _ _).symm

lemma siteGen_comm_centeredCharge (A : Site L → M₂) (j : Site L) :
    Commute (siteGen A) (centeredCharge j) := by
  have h1 := siteGen_comm_hop A j j (1 : M₂)
  have hsum : (∑ s₁ : Spin, ∑ s₂ : Spin, (1 : M₂) s₁ s₂ • (cre (j, s₁) * ann (j, s₂))) =
      number (j, 0) + number (j, 1) := by
    simp only [Fin.sum_univ_two, Matrix.one_apply, ↓reduceIte, one_smul, zero_smul,
      add_zero, zero_add, number, Fin.mk_one, show (0 : Spin) ≠ 1 by decide,
      show (1 : Spin) ≠ 0 by decide]
  rw [hsum, Matrix.mul_one, Matrix.one_mul, sub_self] at h1
  simp only [Matrix.zero_apply, zero_smul, Finset.sum_const_zero] at h1
  have hcomm : Commute (siteGen A) (number (j, 0) + number (j, 1)) := sub_eq_zero.mp h1
  exact hcomm.sub_right (Commute.one_right _)

lemma siteGen_comm_densityInt (A : Site L → M₂) (W : Matrix (Site L) (Site L) ℝ) :
    Commute (siteGen A) (densityInt W) := by
  unfold densityInt
  refine Commute.sum_right _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
  exact ((siteGen_comm_centeredCharge A i).mul_right
    (siteGen_comm_centeredCharge A j)).smul_right _

lemma toMat_siteGen_skew {P : Finset (Mode L) → Prop} {A : Site L → M₂}
    (hA : ∀ i, star (A i) = -A i) :
    star (toMat P (siteGen A)) = -toMat P (siteGen A) := by
  rw [Matrix.star_eq_conjTranspose, siteGen, toMat_sum]
  simp only [toMat_sum, toMat_smul, conjTranspose_sum, conjTranspose_smul,
    toMat_conjTranspose_cre_ann, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
  have hent : star (A i r₂ r₁) = -(A i r₁ r₂) := by
    have h := congrArg (fun M : M₂ => M r₁ r₂) (hA i)
    simpa [Matrix.star_eq_conjTranspose, conjTranspose_apply] using h
  rw [hent, neg_smul]

end CARCommutator

section SiteUnitary

variable {Δ : ℕ} {L : Graph Δ}

/-- Sector matrix block for a `2 × 2` spin matrix `M : M₂` hopping from `k` to `j`. -/
def hopMat (P : Finset (Mode L) → Prop) (j k : Site L) (M : M₂) :
    Spectral.Op (SecConfig L P) :=
  ∑ s₁ : Spin, ∑ s₂ : Spin, M s₁ s₂ • toMat P (cre (j, s₁) * ann (k, s₂))

lemma hopMat_add (P : Finset (Mode L) → Prop) (j k : Site L) (M N : M₂) :
    hopMat P j k (M + N) = hopMat P j k M + hopMat P j k N := by
  simp only [hopMat, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

lemma hopMat_sub (P : Finset (Mode L) → Prop) (j k : Site L) (M N : M₂) :
    hopMat P j k (M - N) = hopMat P j k M - hopMat P j k N := by
  simp only [hopMat, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

lemma hopMat_smul (P : Finset (Mode L) → Prop) (j k : Site L) (c : ℂ) (M : M₂) :
    hopMat P j k (c • M) = c • hopMat P j k M := by
  simp only [hopMat, Matrix.smul_apply, smul_eq_mul, ← smul_smul, Finset.smul_sum]

private def hopMatCLM (P : Finset (Mode L) → Prop) [DecidablePred P] (j k : Site L) :
    M₂ →L[ℝ] Spectral.Op (SecConfig L P) :=
  LinearMap.toContinuousLinearMap
    { toFun := hopMat P j k
      map_add' := hopMat_add P j k
      map_smul' := fun r M => by
        change hopMat P j k ((r : ℂ) • M) = (r : ℂ) • hopMat P j k M
        exact hopMat_smul P j k (r : ℂ) M }

/-- Site-local `SU(2)` unitary `exp(t • siteGen A)` on `SecConfig L P`. -/
def siteU (P : Finset (Mode L) → Prop) [DecidablePred P]
    {A : Site L → M₂} (hA : ∀ i, star (A i) = -A i) (t : ℝ) :
    unitary (Spectral.Op (SecConfig L P)) :=
  let +nondep : NormedAlgebra ℚ (Spectral.Op (SecConfig L P)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  ⟨NormedSpace.exp (t • toMat P (siteGen A)), by
    have hsk : star (t • toMat P (siteGen A)) = -(t • toMat P (siteGen A)) := by
      rw [star_smul, star_trivial, toMat_siteGen_skew hA, smul_neg]
    have hst : star (NormedSpace.exp (t • toMat P (siteGen A))) =
        NormedSpace.exp (-(t • toMat P (siteGen A))) := by
      rw [star_exp, hsk]
    constructor
    · rw [hst, ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_left,
        neg_add_cancel, NormedSpace.exp_zero]
    · rw [hst, ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right,
        add_neg_cancel, NormedSpace.exp_zero]⟩

lemma siteU_star_eq (P : Finset (Mode L) → Prop) [DecidablePred P]
    {A : Site L → M₂} (hA : ∀ i, star (A i) = -A i) (t : ℝ) :
    star (siteU P hA t : Spectral.Op (SecConfig L P)) =
      NormedSpace.exp (-(t • toMat P (siteGen A))) := by
  change star (NormedSpace.exp (t • toMat P (siteGen A))) = _
  rw [star_exp, star_smul, star_trivial, toMat_siteGen_skew hA, smul_neg]

/-- `siteU` leaves the centered density interaction `densityInt W` strictly invariant. -/
theorem adjointBy_siteU_densityInt {P : Finset (Mode L) → Prop} [DecidablePred P]
    (hP : SpinSector L P) {A : Site L → M₂} (hA : ∀ i, star (A i) = -A i)
    (W : Matrix (Site L) (Site L) ℝ) (t : ℝ) :
    adjointBy (siteU P hA t) (toMat P (densityInt W)) = toMat P (densityInt W) := by
  let +nondep : NormedAlgebra ℚ (Spectral.Op (SecConfig L P)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  have hcomm : Commute (toMat P (siteGen A)) (toMat P (densityInt W)) := by
    change toMat P (siteGen A) * toMat P (densityInt W) =
      toMat P (densityInt W) * toMat P (siteGen A)
    rw [← toMat_mul (preservesSec_densityInt hP W),
      ← toMat_mul (preservesSec_siteGen hP A),
      (siteGen_comm_densityInt A W).eq]
  have hexp : Commute (NormedSpace.exp (t • toMat P (siteGen A))) (toMat P (densityInt W)) :=
    (hcomm.smul_left t).exp_left
  rw [adjointBy_apply, siteU_star_eq]
  change NormedSpace.exp (t • toMat P (siteGen A)) * toMat P (densityInt W) *
      NormedSpace.exp (-(t • toMat P (siteGen A))) = _
  rw [hexp.eq, mul_assoc, ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right,
    add_neg_cancel, NormedSpace.exp_zero, mul_one]

/-- Exact action of the site-local `SU(2)` unitary `siteU` on any hopping block `hopMat j k M`. -/
theorem adjointBy_siteU_hopMat {P : Finset (Mode L) → Prop} [DecidablePred P]
    (hP : SpinSector L P) {A : Site L → M₂} (hA : ∀ i, star (A i) = -A i)
    (j k : Site L) (M : M₂) (t : ℝ) :
    adjointBy (siteU P hA t) (hopMat P j k M) =
      hopMat P j k (NormedSpace.exp (t • A j) * M * NormedSpace.exp (-(t • A k))) := by
  let +nondep : NormedAlgebra ℚ (Spectral.Op (SecConfig L P)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  let G : Spectral.Op (SecConfig L P) := toMat P (siteGen A)
  let N (s : ℝ) : M₂ := NormedSpace.exp (s • A j) * M * NormedSpace.exp (-(s • A k))
  let Ψ (s : ℝ) : Spectral.Op (SecConfig L P) := hopMat P j k (N s)
  let Φ (s : ℝ) : Spectral.Op (SecConfig L P) :=
    NormedSpace.exp (-(s • G)) * Ψ s * NormedSpace.exp (s • G)
  have hcomm (X : M₂) : G * hopMat P j k X - hopMat P j k X * G =
      hopMat P j k (A j * X - X * A k) := by
    have h := siteGen_comm_hop A j k X
    have hsum_pres : PreservesSec P
        (∑ s₁ : Spin, ∑ s₂ : Spin, X s₁ s₂ • (cre (j, s₁) * ann (k, s₂))) :=
      preservesSec_sum fun _ => preservesSec_sum fun _ => preservesSec_smul (hP.hop _ _) _
    have h1 := congrArg (toMat P) h
    have hhop : toMat P (∑ s₁ : Spin, ∑ s₂ : Spin, X s₁ s₂ • (cre (j, s₁) * ann (k, s₂))) =
        hopMat P j k X := by
      simp only [toMat_sum, toMat_smul, hopMat]
    have hhop2 : toMat P (∑ r₁ : Spin, ∑ r₂ : Spin,
        (A j * X - X * A k) r₁ r₂ • (cre (j, r₁) * ann (k, r₂))) =
        hopMat P j k (A j * X - X * A k) := by
      simp only [toMat_sum, toMat_smul, hopMat]
    have hsub : toMat P (siteGen A * (∑ s₁ : Spin, ∑ s₂ : Spin, X s₁ s₂ • (cre (j, s₁) * ann (k, s₂))) -
        (∑ s₁ : Spin, ∑ s₂ : Spin, X s₁ s₂ • (cre (j, s₁) * ann (k, s₂))) * siteGen A) =
        G * hopMat P j k X - hopMat P j k X * G := by
      rw [sub_eq_add_neg, toMat_add, ← neg_one_smul ℂ, toMat_smul, neg_one_smul, ← sub_eq_add_neg,
        toMat_mul hsum_pres, toMat_mul (preservesSec_siteGen hP A), hhop]
    rw [hsub, hhop2] at h1
    exact h1
  have hN (s : ℝ) : HasDerivAt N (A j * N s - N s * A k) s := by
    have h1 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A j))
        (A j * NormedSpace.exp (s • A j)) s := hasDerivAt_exp_smul_const' (A j) s
    have h2 : HasDerivAt (fun u : ℝ => NormedSpace.exp (-(u • A k)))
        (NormedSpace.exp (-(s • A k)) * (-A k)) s := by
      simpa only [smul_neg] using hasDerivAt_exp_smul_const (-A k) s
    have h3 := (h1.mul_const M).mul h2
    convert h3 using 1
    simp only [N, mul_neg, mul_assoc]
    abel
  have hΨ (s : ℝ) : HasDerivAt Ψ (G * Ψ s - Ψ s * G) s := by
    have h := (hopMatCLM P j k).hasFDerivAt.comp_hasDerivAt s (hN s)
    change HasDerivAt Ψ (hopMat P j k (A j * N s - N s * A k)) s at h
    rwa [← hcomm (N s)] at h
  have hΦ (s : ℝ) : HasDerivAt Φ 0 s := by
    have h1 : HasDerivAt (fun u : ℝ => NormedSpace.exp (-(u • G)))
        (NormedSpace.exp (-(s • G)) * (-G)) s := by
      simpa only [smul_neg] using hasDerivAt_exp_smul_const (-G) s
    have h2 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • G))
        (G * NormedSpace.exp (s • G)) s := hasDerivAt_exp_smul_const' G s
    have h3 : HasDerivAt Φ
        ((NormedSpace.exp (-(s • G)) * (-G) * Ψ s +
          NormedSpace.exp (-(s • G)) * (G * Ψ s - Ψ s * G)) * NormedSpace.exp (s • G) +
          NormedSpace.exp (-(s • G)) * Ψ s * (G * NormedSpace.exp (s • G))) s :=
      (h1.mul (hΨ s)).mul h2
    have hzero :
        (NormedSpace.exp (-(s • G)) * (-G) * Ψ s +
          NormedSpace.exp (-(s • G)) * (G * Ψ s - Ψ s * G)) * NormedSpace.exp (s • G) +
          NormedSpace.exp (-(s • G)) * Ψ s * (G * NormedSpace.exp (s • G)) = 0 := by
      simp only [mul_neg, neg_mul, mul_sub, sub_mul, add_mul, mul_assoc]
      abel
    rwa [hzero] at h3
  have hconst : Φ t = Φ 0 :=
    is_const_of_deriv_eq_zero (fun s => (hΦ s).differentiableAt)
      (fun s => (hΦ s).deriv) t 0
  have hΦ0 : Φ 0 = hopMat P j k M := by
    simp [Φ, Ψ, N]
  rw [hΦ0] at hconst
  rw [adjointBy_apply, siteU_star_eq]
  change NormedSpace.exp (t • G) * hopMat P j k M * NormedSpace.exp (-(t • G)) = Ψ t
  rw [← hconst]
  simp only [Φ, mul_assoc]
  have hL : NormedSpace.exp (t • G) * NormedSpace.exp (-(t • G)) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  rw [← mul_assoc (NormedSpace.exp (t • G)), hL, one_mul, mul_one]

/-- Exact global `π/2` spin rotations in `M₂` taking `az` to `ax` and `ay`. -/
theorem exp_ay_conj_az :
    NormedSpace.exp ((Real.pi / 2) • ay) * az * NormedSpace.exp (-((Real.pi / 2) • ay)) = ax := by
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  let g (θ : ℝ) : M₂ := Real.cos θ • az + Real.sin θ • ax
  let φ (θ : ℝ) : M₂ := NormedSpace.exp (-(θ • ay)) * g θ * NormedSpace.exp (θ • ay)
  have hay_az : ay * az - az * ay = ax := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [ax, ay, az] <;> ring
  have hay_ax : ay * ax - ax * ay = -az := by
    rw [← axes_comm, neg_sub]
  have hg (θ : ℝ) : HasDerivAt g (ay * g θ - g θ * ay) θ := by
    have h1 := (Real.hasDerivAt_cos θ).smul_const az
    have h2 := (Real.hasDerivAt_sin θ).smul_const ax
    have h3 : HasDerivAt g (-(Real.sin θ) • az + Real.cos θ • ax) θ := h1.add h2
    have hval : -(Real.sin θ) • az + Real.cos θ • ax = ay * g θ - g θ * ay := by
      simp only [g, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, neg_smul]
      have hs :
          Real.cos θ • (ay * az) + Real.sin θ • (ay * ax) -
            (Real.cos θ • (az * ay) + Real.sin θ • (ax * ay)) =
          Real.cos θ • (ay * az - az * ay) + Real.sin θ • (ay * ax - ax * ay) := by
        simp only [smul_sub]; abel
      rw [hs, hay_az, hay_ax, smul_neg, add_comm]
    rwa [hval] at h3
  have hφ (θ : ℝ) : HasDerivAt φ 0 θ := by
    have h1 : HasDerivAt (fun u : ℝ => NormedSpace.exp (-(u • ay)))
        (NormedSpace.exp (-(θ • ay)) * (-ay)) θ := by
      simpa only [smul_neg] using hasDerivAt_exp_smul_const (-ay) θ
    have h2 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • ay))
        (ay * NormedSpace.exp (θ • ay)) θ := hasDerivAt_exp_smul_const' ay θ
    have h3 : HasDerivAt φ
        ((NormedSpace.exp (-(θ • ay)) * (-ay) * g θ +
          NormedSpace.exp (-(θ • ay)) * (ay * g θ - g θ * ay)) * NormedSpace.exp (θ • ay) +
          NormedSpace.exp (-(θ • ay)) * g θ * (ay * NormedSpace.exp (θ • ay))) θ :=
      (h1.mul (hg θ)).mul h2
    have hzero :
        (NormedSpace.exp (-(θ • ay)) * (-ay) * g θ +
          NormedSpace.exp (-(θ • ay)) * (ay * g θ - g θ * ay)) * NormedSpace.exp (θ • ay) +
          NormedSpace.exp (-(θ • ay)) * g θ * (ay * NormedSpace.exp (θ • ay)) = 0 := by
      simp only [mul_neg, neg_mul, mul_sub, sub_mul, add_mul, mul_assoc]
      abel
    rwa [hzero] at h3
  have hconst := is_const_of_deriv_eq_zero (fun θ => (hφ θ).differentiableAt)
    (fun θ => (hφ θ).deriv) (Real.pi / 2) 0
  have h0 : φ 0 = az := by simp [φ, g]
  have hpi : g (Real.pi / 2) = ax := by simp [g]
  rw [h0] at hconst
  have hL : NormedSpace.exp ((Real.pi / 2) • ay) * NormedSpace.exp (-((Real.pi / 2) • ay)) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  calc
    NormedSpace.exp ((Real.pi / 2) • ay) * az * NormedSpace.exp (-((Real.pi / 2) • ay))
        = NormedSpace.exp ((Real.pi / 2) • ay) * φ (Real.pi / 2) *
            NormedSpace.exp (-((Real.pi / 2) • ay)) := by rw [hconst]
    _ = g (Real.pi / 2) := by
          simp only [φ, mul_assoc]
          rw [← mul_assoc (NormedSpace.exp ((Real.pi / 2) • ay)), hL, one_mul, mul_one]
    _ = ax := hpi

theorem exp_ax_conj_az :
    NormedSpace.exp (-(Real.pi / 2) • ax) * az * NormedSpace.exp ((Real.pi / 2) • ax) = ay := by
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  let g (θ : ℝ) : M₂ := Real.cos θ • az - Real.sin θ • ay
  let φ (θ : ℝ) : M₂ := NormedSpace.exp (-(θ • ax)) * g θ * NormedSpace.exp (θ • ax)
  have hax_az : ax * az - az * ax = -ay := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [ax, ay, az] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  have hg (θ : ℝ) : HasDerivAt g (ax * g θ - g θ * ax) θ := by
    have h1 := (Real.hasDerivAt_cos θ).smul_const az
    have h2 := (Real.hasDerivAt_sin θ).smul_const ay
    have h3 : HasDerivAt g (-(Real.sin θ) • az - Real.cos θ • ay) θ := h1.sub h2
    have hval : -(Real.sin θ) • az - Real.cos θ • ay = ax * g θ - g θ * ax := by
      simp only [g, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, neg_smul]
      have hs :
          Real.cos θ • (ax * az) - Real.sin θ • (ax * ay) -
            (Real.cos θ • (az * ax) - Real.sin θ • (ay * ax)) =
          Real.cos θ • (ax * az - az * ax) - Real.sin θ • (ax * ay - ay * ax) := by
        simp only [smul_sub]; abel
      rw [hs, hax_az, axes_comm, smul_neg]
      abel
    rwa [hval] at h3
  have hφ (θ : ℝ) : HasDerivAt φ 0 θ := by
    have h1 : HasDerivAt (fun u : ℝ => NormedSpace.exp (-(u • ax)))
        (NormedSpace.exp (-(θ • ax)) * (-ax)) θ := by
      simpa only [smul_neg] using hasDerivAt_exp_smul_const (-ax) θ
    have h2 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • ax))
        (ax * NormedSpace.exp (θ • ax)) θ := hasDerivAt_exp_smul_const' ax θ
    have h3 : HasDerivAt φ
        ((NormedSpace.exp (-(θ • ax)) * (-ax) * g θ +
          NormedSpace.exp (-(θ • ax)) * (ax * g θ - g θ * ax)) * NormedSpace.exp (θ • ax) +
          NormedSpace.exp (-(θ • ax)) * g θ * (ax * NormedSpace.exp (θ • ax))) θ :=
      (h1.mul (hg θ)).mul h2
    have hzero :
        (NormedSpace.exp (-(θ • ax)) * (-ax) * g θ +
          NormedSpace.exp (-(θ • ax)) * (ax * g θ - g θ * ax)) * NormedSpace.exp (θ • ax) +
          NormedSpace.exp (-(θ • ax)) * g θ * (ax * NormedSpace.exp (θ • ax)) = 0 := by
      simp only [mul_neg, neg_mul, mul_sub, sub_mul, add_mul, mul_assoc]
      abel
    rwa [hzero] at h3
  have hconst := is_const_of_deriv_eq_zero (fun θ => (hφ θ).differentiableAt)
    (fun θ => (hφ θ).deriv) (-(Real.pi / 2)) 0
  have h0 : φ 0 = az := by simp [φ, g]
  have hpi : g (-(Real.pi / 2)) = ay := by simp [g]
  rw [h0] at hconst
  have hL : NormedSpace.exp ((-(Real.pi / 2)) • ax) *
      NormedSpace.exp (-((-(Real.pi / 2)) • ax)) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  have hneg : -((-(Real.pi / 2)) • ax) = (Real.pi / 2) • ax := by simp
  calc
    NormedSpace.exp (-(Real.pi / 2) • ax) * az * NormedSpace.exp ((Real.pi / 2) • ax)
        = NormedSpace.exp ((-(Real.pi / 2)) • ax) * φ (-(Real.pi / 2)) *
            NormedSpace.exp (-((-(Real.pi / 2)) • ax)) := by rw [hconst, hneg]
    _ = g (-(Real.pi / 2)) := by
          simp only [φ, mul_assoc]
          rw [← mul_assoc (NormedSpace.exp ((-(Real.pi / 2)) • ax)), hL, one_mul, mul_one]
    _ = ay := hpi

end SiteUnitary

section FullSU2Model

variable {Δ : ℕ} {L : Graph Δ} {V E : Type} [Fintype E]

/-- Directed bond hopping block weighted by `star (κ e)` from `head e` to `tail e`,
matching the `loop x y t = exp(t A_{tail}) * exp(t (A_{head} - A_{tail})) * exp(-t A_{head})`
gauge convention of `NoGo/WeakAxes.lean`. -/
def edgeBlock (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ)
    (P : Finset (Mode L) → Prop) (e : E) (X : M₂) :
    Spectral.Op (SecConfig L P) :=
  star (κ e) • hopMat P (σ (G.tail e)) (σ (G.head e)) X

/-- Full `SU(2)`-gauged hopping operator on `SecConfig L P`, real-linear in `u : Config E`
and Hermitian for every `u : Config E`. -/
def su2Hop (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ)
    (P : Finset (Mode L) → Prop) (u : Config E) :
    Spectral.Op (SecConfig L P) :=
  ∑ e : E, (edgeBlock G σ κ P e (u e) + (edgeBlock G σ κ P e (u e))ᴴ)

/-- Full `SU(2)`-gauged Boltzmann operator `K(u) = -β (H_W + su2Hop u)` on `SecConfig L P`. -/
def su2K (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ)
    (W : Matrix (Site L) (Site L) ℝ) (P : Finset (Mode L) → Prop)
    (β : ℝ) (u : Config E) :
    Spectral.Op (SecConfig L P) :=
  (-β : ℝ) • (toMat P (densityInt W) + su2Hop G σ κ P u)

lemma su2Hop_isHermitian (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ)
    (P : Finset (Mode L) → Prop) (u : Config E) :
    (su2Hop G σ κ P u).IsHermitian := by
  change (su2Hop G σ κ P u)ᴴ = su2Hop G σ κ P u
  unfold su2Hop
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]

lemma su2K_isHermitian (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ)
    (W : Matrix (Site L) (Site L) ℝ) (hW : W.IsHermitian)
    (P : Finset (Mode L) → Prop) (β : ℝ) (u : Config E) :
    (su2K G σ κ W P β u).IsHermitian := by
  have hH0 : (toMat P (densityInt W)).IsHermitian := by
    refine toMat_isHermitian P fun x y => ?_
    have h0 := phys_adjoint (Matrix.isHermitian_zero (n := Site L) (α := ℂ))
      (Matrix.isHermitian_zero (n := Site L) (α := ℂ)) hW x y
    simpa [phys, densityInt] using h0
  change star (su2K G σ κ W P β u) = su2K G σ κ W P β u
  rw [su2K, star_smul, star_trivial, star_add, Matrix.star_eq_conjTranspose,
    Matrix.star_eq_conjTranspose, hH0.eq, (su2Hop_isHermitian G σ κ P u).eq]

/-- `su2Hop` as a continuous `ℝ`-linear map `Config E →L[ℝ] Op (SecConfig L P)`. -/
def su2HopCLM (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ)
    (P : Finset (Mode L) → Prop) [DecidablePred P] :
    Config E →L[ℝ] Spectral.Op (SecConfig L P) :=
  LinearMap.toContinuousLinearMap
    { toFun := su2Hop G σ κ P
      map_add' := fun u v => by
        unfold su2Hop
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [edgeBlock, Pi.add_apply, hopMat_add, smul_add, conjTranspose_add]
        abel
      map_smul' := fun r u => by
        simp only [su2Hop, edgeBlock, Pi.smul_apply, RingHom.id_apply]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        have h1 : hopMat P (σ (G.tail e)) (σ (G.head e)) (r • u e) =
            (r : ℂ) • hopMat P (σ (G.tail e)) (σ (G.head e)) (u e) := by
          rw [← Complex.coe_smul, hopMat_smul]
        rw [h1, smul_comm (star (κ e)) (r : ℂ), conjTranspose_smul, Complex.star_def,
          Complex.conj_ofReal]
        simp only [Complex.coe_smul, ← smul_add] }

lemma su2K_contDiff (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ)
    (W : Matrix (Site L) (Site L) ℝ) (P : Finset (Mode L) → Prop) [DecidablePred P] (β : ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (su2K G σ κ W P β) := by
  have hlin : ContDiff ℝ (⊤ : WithTop ℕ∞) (su2Hop G σ κ P) :=
    (su2HopCLM G σ κ P).contDiff
  exact (contDiff_const.add hlin).const_smul (-β)

lemma su2K_analyticAt (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ)
    (W : Matrix (Site L) (Site L) ℝ) (P : Finset (Mode L) → Prop) [DecidablePred P]
    (β : ℝ) (u : Config E) :
    AnalyticAt ℝ (su2K G σ κ W P β) u := by
  have hlin : AnalyticAt ℝ (su2Hop G σ κ P) u :=
    (su2HopCLM G σ κ P).analyticAt u
  exact (analyticAt_const (v := (-β : ℝ))).smul (analyticAt_const.add hlin)

/-- Exact site-local `SU(2)` gauge covariance of `su2K`. -/
theorem su2K_local_gauge (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ)
    (W : Matrix (Site L) (Site L) ℝ) {P : Finset (Mode L) → Prop} [DecidablePred P]
    (hP : SpinSector L P) (β : ℝ) {A : Site L → M₂} (hA : ∀ i, star (A i) = -A i)
    (t : ℝ) (u : Config E) :
    adjointBy (siteU P hA t) (su2K G σ κ W P β u) =
      su2K G σ κ W P β
        (fun e => NormedSpace.exp (t • A (σ (G.tail e))) * u e *
          NormedSpace.exp (-(t • A (σ (G.head e))))) := by
  rw [su2K, su2K, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_add,
    adjointBy_siteU_densityInt hP hA W t]
  congr 2
  unfold su2Hop
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hblk :
      adjointBy (siteU P hA t) (edgeBlock G σ κ P e (u e)) =
        edgeBlock G σ κ P e
          (NormedSpace.exp (t • A (σ (G.tail e))) * u e *
            NormedSpace.exp (-(t • A (σ (G.head e))))) := by
    simp only [edgeBlock, map_smul, adjointBy_siteU_hopMat hP hA]
  rw [map_add, hblk, ← Matrix.star_eq_conjTranspose, adjointBy_star, hblk,
    Matrix.star_eq_conjTranspose]

/-- Global `σ_z` unitary (`(-1)^{#down}`) implementing `rot σz` on `su2K`. -/
def diagZ (P : Finset (Mode L) → Prop) [DecidablePred P] :
    unitary (Spectral.Op (SecConfig L P)) :=
  gaugeDiag P 0 Real.pi (fun _ => 1)

lemma exp_pi_I : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I

lemma su2K_rot_z (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ)
    (W : Matrix (Site L) (Site L) ℝ) (P : Finset (Mode L) → Prop) [DecidablePred P]
    (β : ℝ) (u : Config E) :
    adjointBy (diagZ P) (su2K G σ κ W P β u) = su2K G σ κ W P β (rot σz u) := by
  have hdens : adjointBy (diagZ P) (toMat P (densityInt W)) = toMat P (densityInt W) :=
    adjointBy_gaugeDiag_densityInt P 0 Real.pi (fun _ => 1) W
  rw [su2K, su2K, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_add, hdens]
  congr 2
  unfold su2Hop
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hblk :
      adjointBy (diagZ P) (edgeBlock G σ κ P e (u e)) =
        edgeBlock G σ κ P e (rot σz u e) := by
    unfold edgeBlock hopMat
    rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    rw [map_smul]
    have hdiag :
        adjointBy (diagZ P) (toMat P (cre (σ (G.tail e), s₁) * ann (σ (G.head e), s₂))) =
          (σz s₁ s₁ * σz s₂ s₂) • toMat P (cre (σ (G.tail e), s₁) * ann (σ (G.head e), s₂)) := by
      ext S T
      rw [diagZ, adjointBy_gaugeDiag_apply, Matrix.smul_apply, smul_eq_mul, toMat_apply]
      by_cases h0 : (cre (σ (G.tail e), s₁) * ann (σ (G.head e), s₂)) (basisKet T.1) S.1 = 0
      · simp [h0]
      · simp only [mul_apply_eq_comp, cre_eval, ann_eval, basisKet] at h0 ⊢
        by_cases hi : (σ (G.tail e), s₁) ∈ S.1
        · simp only [hi, ↓reduceIte] at h0 ⊢
          by_cases hj : (σ (G.head e), s₂) ∈ S.1.erase (σ (G.tail e), s₁)
          · simp [hj] at h0
          · simp only [hj, ↓reduceIte] at h0 ⊢
            by_cases hT : insert (σ (G.head e), s₂) (S.1.erase (σ (G.tail e), s₁)) = T.1
            · have hsumS : ∑ a ∈ S.1, spinWeight 0 Real.pi (fun _ => 1) a =
                  spinWeight 0 Real.pi (fun _ => 1) (σ (G.tail e), s₁) +
                  ∑ a ∈ S.1.erase (σ (G.tail e), s₁), spinWeight 0 Real.pi (fun _ => 1) a :=
                (Finset.add_sum_erase S.1 _ hi).symm
              have hsumT : ∑ a ∈ T.1, spinWeight 0 Real.pi (fun _ => 1) a =
                  spinWeight 0 Real.pi (fun _ => 1) (σ (G.head e), s₂) +
                  ∑ a ∈ S.1.erase (σ (G.tail e), s₁), spinWeight 0 Real.pi (fun _ => 1) a := by
                rw [← hT, Finset.sum_insert hj]
              have hdiff :
                  (∑ a ∈ S.1, spinWeight 0 Real.pi (fun _ => 1) a) -
                  (∑ a ∈ T.1, spinWeight 0 Real.pi (fun _ => 1) a) =
                  (if s₁ = 0 then (0 : ℝ) else Real.pi) - (if s₂ = 0 then 0 else Real.pi) := by
                rw [hsumS, hsumT]
                simp only [spinWeight, mul_one]
                ring
              rw [mul_right_comm, phaseWeight, star_phaseWeight, ← Complex.exp_add]
              congr 1
              have hexp_eq :
                  Complex.exp
                    ((↑(∑ a ∈ S.1, spinWeight 0 Real.pi (fun _ => 1) a) * Complex.I) +
                     -(↑(∑ a ∈ T.1, spinWeight 0 Real.pi (fun _ => 1) a) * Complex.I)) =
                  Complex.exp
                    ((((if s₁ = 0 then (0 : ℝ) else Real.pi) -
                       (if s₂ = 0 then 0 else Real.pi) : ℝ) : ℂ) * Complex.I) := by
                congr 1
                rw [← hdiff]
                push_cast
                ring
              rw [hexp_eq]
              fin_cases s₁ <;> fin_cases s₂ <;>
                simp [σz, Complex.exp_neg, Complex.exp_pi_mul_I, neg_mul]
            · simp [hT] at h0
        · simp [hi] at h0
    rw [hdiag, smul_smul]
    congr 1
    have hrot : rot σz u e s₁ s₂ = σz s₁ s₁ * u e s₁ s₂ * σz s₂ s₂ := by
      fin_cases s₁ <;> fin_cases s₂ <;>
        simp [rot, σz, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    rw [hrot]
    ring
  rw [map_add, hblk, ← Matrix.star_eq_conjTranspose, adjointBy_star, hblk,
    Matrix.star_eq_conjTranspose]

lemma su2K_rot_x (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ)
    (W : Matrix (Site L) (Site L) ℝ) {P : Finset (Mode L) → Prop} [DecidablePred P]
    (hP : SpinSector L P) (β : ℝ) (u : Config E) :
    adjointBy (spinFlipU hP.flip) (su2K G σ κ W P β u) = su2K G σ κ W P β (rot σx u) := by
  rw [su2K, su2K, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_add,
    adjointBy_spinFlipU_eq hP.flip (preservesSec_densityInt hP W), spinFlipOp_densityInt]
  congr 2
  unfold su2Hop
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hblk :
      adjointBy (spinFlipU hP.flip) (edgeBlock G σ κ P e (u e)) =
        edgeBlock G σ κ P e (rot σx u e) := by
    unfold edgeBlock hopMat
    rw [map_smul, map_sum]
    congr 1
    have hswap (s₁ s₂ : Spin) :
        adjointBy (spinFlipU hP.flip)
          (toMat P (cre (σ (G.tail e), s₁) * ann (σ (G.head e), s₂))) =
        toMat P (cre (σ (G.tail e), flipSpin s₁) * ann (σ (G.head e), flipSpin s₂)) := by
      rw [adjointBy_spinFlipU_eq hP.flip (hP.hop _ _)]
      congr 1
      apply LinearMap.ext
      intro ψ
      simp only [mul_apply_eq_comp]
      rw [ann_spinFlipOp, cre_spinFlipOp]
      exact DFunLike.congr_fun spinFlipOp_invol _
    have hrot (r₁ r₂ : Spin) : rot σx u e r₁ r₂ = u e (flipSpin r₁) (flipSpin r₂) := by
      fin_cases r₁ <;> fin_cases r₂ <;>
        simp [rot, σx, flipSpin, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    let eFlip : Spin ≃ Spin := ⟨flipSpin, flipSpin, flipSpin_invol, flipSpin_invol⟩
    rw [← Equiv.sum_comp eFlip]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [map_sum, ← Equiv.sum_comp eFlip]
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    change adjointBy (spinFlipU hP.flip)
        (u e (flipSpin s₁) (flipSpin s₂) •
          toMat P (cre (σ (G.tail e), flipSpin s₁) * ann (σ (G.head e), flipSpin s₂))) =
      rot σx u e s₁ s₂ • toMat P (cre (σ (G.tail e), s₁) * ann (σ (G.head e), s₂))
    rw [map_smul, hswap, hrot, flipSpin_invol s₁, flipSpin_invol s₂]
  rw [map_add, hblk, ← Matrix.star_eq_conjTranspose, adjointBy_star, hblk,
    Matrix.star_eq_conjTranspose]

/-- Exact diagonal matrix exponential `exp (t • az)`. -/
lemma exp_smul_az (θ : ℝ) :
    NormedSpace.exp (θ • az) =
      Matrix.diagonal
        ![Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)),
          Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)] := by
  have hdiag : θ • az = Matrix.diagonal
      ![-(((θ / 2 : ℝ) : ℂ) * Complex.I), ((θ / 2 : ℝ) : ℂ) * Complex.I] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [az, Matrix.diagonal_apply] <;> ring
  rw [hdiag, Matrix.exp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal_apply, Pi.exp_def, Complex.exp_eq_exp_ℂ]

/-- Exact match between `su2K` on `zPath (ofReal h) t` and `fockPeierls.K_spin β ((-t) • h)`. -/
theorem su2K_zPath_eq (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ)
    (W : Matrix (Site L) (Site L) ℝ) (hW : W.IsHermitian)
    (P : Finset (Mode L) → Prop) [DecidablePred P] (hP : SpinSector L P)
    (b : ℝ) (hb : 0 ≤ b) (hκ : ∀ e, ‖κ e‖ ≤ b)
    (β : ℝ) (h : E → ℝ) (t : ℝ) :
    su2K G σ κ W P β (zPath (ofReal h) t) =
      (fockPeierls G σ κ W hW P hP b hb hκ).K_spin β ((-t) • h) := by
  unfold su2K AbstractPeierls.K_spin AbstractPeierls.K_gen AbstractPeierls.ham
  dsimp only [fockPeierls]
  congr 2
  unfold su2Hop
  refine Finset.sum_congr rfl fun e _ => ?_
  have hz : zPath (ofReal h) t e =
      Matrix.diagonal
        ![Complex.exp (-(((t * h e / 2 : ℝ) : ℂ) * Complex.I)),
          Complex.exp (((t * h e / 2 : ℝ) : ℂ) * Complex.I)] := by
    let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
    simp only [zPath, ray, charge, Pi.coe_exp, Pi.smul_apply, ofReal_re, smul_smul, exp_smul_az]
  have hblk :
      edgeBlock G σ κ P e (zPath (ofReal h) t e) =
        Complex.exp (-(((t * h e / 2 : ℝ) : ℂ) * Complex.I)) •
          (toMat P (κ e • (cre (σ (G.head e), 0) * ann (σ (G.tail e), 0))))ᴴ +
        Complex.exp (((t * h e / 2 : ℝ) : ℂ) * Complex.I) •
          (toMat P (κ e • (cre (σ (G.head e), 1) * ann (σ (G.tail e), 1))))ᴴ := by
    rw [edgeBlock, hz, hopMat]
    simp only [Fin.sum_univ_two, Matrix.diagonal_apply, ↓reduceIte, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      show (0 : Spin) ≠ 1 by decide, show (1 : Spin) ≠ 0 by decide,
      zero_smul, add_zero, zero_add, smul_add, toMat_smul, conjTranspose_smul,
      toMat_conjTranspose_cre_ann, smul_smul]
    congr 1 <;> (congr 1; ring)
  have hblk_adj :
      (edgeBlock G σ κ P e (zPath (ofReal h) t e))ᴴ =
        Complex.exp (((t * h e / 2 : ℝ) : ℂ) * Complex.I) •
          toMat P (κ e • (cre (σ (G.head e), 0) * ann (σ (G.tail e), 0))) +
        Complex.exp (-(((t * h e / 2 : ℝ) : ℂ) * Complex.I)) •
          toMat P (κ e • (cre (σ (G.head e), 1) * ann (σ (G.tail e), 1))) := by
    have hneg : star (Complex.exp (-(((t * h e / 2 : ℝ) : ℂ) * Complex.I))) =
        Complex.exp (((t * h e / 2 : ℝ) : ℂ) * Complex.I) := by
      simpa [neg_mul] using star_exp_real_mul_I (-(t * h e / 2))
    rw [hblk, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
      conjTranspose_conjTranspose, conjTranspose_conjTranspose, hneg, star_exp_real_mul_I]
  rw [hblk_adj, hblk]
  simp only [bondTerm, Pi.smul_apply, smul_eq_mul]
  have h1 : (-1 / 2 : ℝ) * (-t * h e) = t * h e / 2 := by ring
  have h2 : (1 / 2 : ℝ) * (-t * h e) = -(t * h e / 2) := by ring
  rw [h1, h2]
  simp only [Complex.ofReal_neg, neg_mul, neg_neg]
  abel

lemma su2K_one_eq (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ)
    (W : Matrix (Site L) (Site L) ℝ) (hW : W.IsHermitian)
    (P : Finset (Mode L) → Prop) [DecidablePred P] (hP : SpinSector L P)
    (b : ℝ) (hb : 0 ≤ b) (hκ : ∀ e, ‖κ e‖ ≤ b) (β : ℝ) :
    su2K G σ κ W P β 1 = (fockPeierls G σ κ W hW P hP b hb hκ).K_spin β 0 := by
  have h := su2K_zPath_eq G σ κ W hW P hP b hb hκ β 0 0
  simpa [zPath, ray] using h

/-- Normalized partition ratio `W(u) = Tr(exp(su2K u)) / Tr(exp(su2K 1))` on `Config E`. -/
def su2W (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ)
    (W : Matrix (Site L) (Site L) ℝ) (P : Finset (Mode L) → Prop) [DecidablePred P]
    (β : ℝ) (u : Config E) : ℂ :=
  trace (NormedSpace.exp (su2K G σ κ W P β u)) /
    trace (NormedSpace.exp (su2K G σ κ W P β 1))

lemma trace_exp_herm_real {ι : Type} [Fintype ι] [DecidableEq ι] {A : Spectral.Op ι}
    (hA : A.IsHermitian) :
    trace (NormedSpace.exp A) = ((trace (NormedSpace.exp A)).re : ℂ) := by
  have hspec : A = adjointBy hA.eigenvectorUnitary (Spectral.diag hA.eigenvalues) :=
    hA.spectral_theorem
  rw [hspec, exp_adjointBy, tr_adjointBy, trace_diag, Complex.ofReal_re]

/-- Unconditional `WeakWard.Symmetries` for the physical `SU(2)`-gauged CAR Hubbard model
(including arbitrary complex orbital phases `κ` and arbitrary Hermitian `W`). -/
theorem su2W_symmetries (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ)
    (W : Matrix (Site L) (Site L) ℝ) (hW : W.IsHermitian)
    (P : Finset (Mode L) → Prop) [DecidablePred P] (hP : SpinSector L P) (β : ℝ) :
    Symmetries (su2W G σ κ W P β) where
  analytic := by
    unfold su2W
    have hexp : AnalyticAt ℝ (fun u => NormedSpace.exp (su2K G σ κ W P β u)) 1 :=
      (exp_analytic (𝕂 := ℝ) _).comp (su2K_analyticAt G σ κ W P β 1)
    have htr : AnalyticAt ℝ (fun u => trace (NormedSpace.exp (su2K G σ κ W P β u))) 1 :=
      (trCLM (SecConfig L P)).analyticAt _ |>.comp hexp
    exact htr.div_const
  z := fun u => by
    unfold su2W
    rw [← su2K_rot_z G σ κ W P β u, exp_adjointBy, tr_adjointBy]
  other := Or.inl fun u => by
    unfold su2W
    rw [← su2K_rot_x G σ κ W hP β u, exp_adjointBy, tr_adjointBy]

/-- Unconditional local `SU(2)` gauge invariance of `su2W` along `WeakWard.planePath`. -/
theorem su2W_planePath (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ)
    (W : Matrix (Site L) (Site L) ℝ) {P : Finset (Mode L) → Prop} [DecidablePred P]
    (hP : SpinSector L P) (β : ℝ) (f g : V → ℂ) (t : ℝ) :
    su2W G σ κ W P β (planePath G f g t) =
      su2W G σ κ W P β
        (fun e => NormedSpace.exp
          (t • (dR G (fun v => (f v).re) e • ax + dR G (fun v => (g v).re) e • ay))) := by
  let A : Site L → M₂ := fun i => sourceAt f g (σ.symm i)
  have hA : ∀ i, star (A i) = -A i := fun i => plane_star _ _
  have hpath :
      planePath G f g t =
        fun e => NormedSpace.exp (t • A (σ (G.tail e))) *
          NormedSpace.exp
            (t • (dR G (fun v => (f v).re) e • ax + dR G (fun v => (g v).re) e • ay)) *
          NormedSpace.exp (-(t • A (σ (G.head e)))) := by
    let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
    funext e
    simp only [planePath, loop, ray, leftAxis, rightAxis, A, Equiv.symm_apply_apply,
      Pi.mul_apply, Pi.coe_exp, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_neg]
    congr 2
    congr 1
    simp only [sourceAt, plane, dR, sub_smul]
    abel
  unfold su2W
  rw [hpath, ← su2K_local_gauge G σ κ W hP β hA t, exp_adjointBy, tr_adjointBy]

private lemma tendsto_div_sq_of_deriv2 {f d : ℝ → ℝ} {d₂ : ℝ}
    (hf : ∀ s, HasDerivAt f (d s) s) (hd0 : d 0 = 0) (hd : HasDerivAt d d₂ 0) :
    Tendsto (fun t : ℝ => (t ^ 2)⁻¹ * (f t - f 0)) (𝓝[≠] (0 : ℝ)) (𝓝 (d₂ / 2)) := by
  have hnum (t : ℝ) : HasDerivAt (fun s => f s - f 0) (d t) t := (hf t).sub_const (f 0)
  have hden (t : ℝ) : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    simpa using! (hasDerivAt_id' t).pow 2
  have h0 : Tendsto (fun s => f s - f 0) (𝓝[≠] 0) (𝓝 0) := by
    have hc := (hnum 0).continuousAt.continuousWithinAt (s := ({0}ᶜ : Set ℝ)) |>.tendsto
    simpa only [sub_self] using hc
  have hden0 : Tendsto (fun s : ℝ => s ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((hden 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
  have hlim : Tendsto (fun t : ℝ => d t / (2 * t)) (𝓝[≠] 0) (𝓝 (d₂ / 2)) := by
    have ha := hd.tendsto_slope.div_const 2
    refine ha.congr' (Eventually.of_forall fun t => ?_)
    rw [slope_def_field, hd0, sub_zero, sub_zero]
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  have hlhop := HasDerivAt.lhopital_zero_nhdsNE
    (f := fun s => f s - f 0) (f' := d) (g := fun s : ℝ => s ^ 2) (g' := fun t => 2 * t)
    (Eventually.of_forall hnum) (Eventually.of_forall hden)
    (by filter_upwards [self_mem_nhdsWithin] with t ht; exact mul_ne_zero two_ne_zero ht)
    h0 hden0 hlim
  refine hlhop.congr' (Eventually.of_forall fun t => ?_)
  ring

/-- Unconditional `WeakWard.SecondTaylor` connecting `su2W` along `zPath` to
`fockPeierls.spinForm`. -/
theorem su2W_secondTaylor (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ)
    (W : Matrix (Site L) (Site L) ℝ) (hW : W.IsHermitian)
    (P : Finset (Mode L) → Prop) [DecidablePred P] [Nonempty (SecConfig L P)]
    (hP : SpinSector L P) (b : ℝ) (hb : 0 ≤ b) (hκ : ∀ e, ‖κ e‖ ≤ b)
    {β : ℝ} (hβ : 0 ≤ β) :
    SecondTaylor (su2W G σ κ W P β)
      ((fockPeierls G σ κ W hW P hP b hb hκ).spinForm hβ) := by
  let Q := fockPeierls G σ κ W hW P hP b hb hκ
  let F := Q.spinFamily hβ
  intro h hh
  let hR : E → ℝ := fun e => (h e).re
  have hReq : ofReal hR = h := ofReal_eq_self hh
  obtain ⟨B, hB, hB0, hB'⟩ := F.pathDeriv hR
  let A (s : ℝ) := Q.K_spin β (s • hR)
  have hpart_eq (t : ℝ) :
      su2W G σ κ W P β (zPath h t) = ((part A t / part A 0 : ℝ) : ℂ) := by
    have hz1 := su2K_zPath_eq G σ κ W hW P hP b hb hκ β hR t
    have hz0 := su2K_one_eq G σ κ W hW P hP b hb hκ β
    rw [hReq] at hz1
    unfold su2W
    rw [hz1, hz0]
    rw [trace_exp_herm_real (F.herm ((-t) • hR)),
      trace_exp_herm_real (F.herm 0),
      ← Complex.ofReal_div]
    congr 1
    have heven := F.rayZ_even hR t
    have h0eq : (trace (NormedSpace.exp (Q.K_spin β 0))).re = part A 0 := by
      simp [part, A]
    rw [h0eq]
    exact congrArg (· / part A 0) heven
  have h1 : su2W G σ κ W P β 1 = 1 := by
    have hpos : 0 < part A 0 := F.rayZ_pos hR 0
    have hne : trace (NormedSpace.exp (su2K G σ κ W P β 1)) ≠ 0 := by
      rw [su2K_one_eq G σ κ W hW P hP b hb hκ β,
        trace_exp_herm_real (F.herm 0)]
      have h0eq : (trace (NormedSpace.exp (Q.K_spin β 0))).re = part A 0 := by
        simp [part, A]
      rw [h0eq]
      exact_mod_cast hpos.ne'
    exact div_self hne
  let d (s : ℝ) : ℝ := (trace (B s * NormedSpace.exp (A s))).re
  have hfd (s : ℝ) : HasDerivAt (part A) (d s) s :=
    real_deriv (trace_exp_hasDeriv (hB s) (F.herm (s • hR)))
  have hd0 : d 0 = 0 :=
    first_deriv_zero_of_even (fun s => F.herm (s • hR)) hB (F.rayZ_even hR)
  have hd2 : HasDerivAt d
      (trace ((∑ e, ((hR e ^ 2 : ℝ) : ℂ) • F.T e) * NormedSpace.exp (A 0) +
        B 0 * fderiv ℝ NormedSpace.exp (A 0) (B 0))).re 0 :=
    real_deriv (trace_exp_mixed (hB 0) hB')
  have hlimR := tendsto_div_sq_of_deriv2 hfd hd0 hd2
  have hlimDiv := hlimR.div_const (part A 0)
  have hsec_eq :
      (trace ((∑ e, ((hR e ^ 2 : ℝ) : ℂ) • F.T e) * NormedSpace.exp (A 0) +
        B 0 * fderiv ℝ NormedSpace.exp (A 0) (B 0))).re / 2 / part A 0 =
      -(diagR F.form h) / 2 := by
    let V := F.eigenUnit
    let k := F.eigenvals
    have hA0_eq : A 0 = Q.K_spin β 0 := by simp [A]
    have hA0_diag : adjointBy V (A 0) = Spectral.diag k := by
      rw [hA0_eq]
      exact (congrArg (adjointBy V) (F.herm 0).spectral_theorem).trans
        (adjointBy_star_self (F.herm 0).eigenvectorUnitary (Spectral.diag k))
    have hpart0 : part A 0 = Z k := by
      rw [part, ← tr_adjointBy V, ← exp_adjointBy, hA0_diag, trace_diag, Complex.ofReal_re]
    have htr :
        trace ((∑ e, ((hR e ^ 2 : ℝ) : ℂ) • F.T e) * NormedSpace.exp (A 0) +
          B 0 * fderiv ℝ NormedSpace.exp (A 0) (B 0)) =
        trace ((∑ e, ((hR e ^ 2 : ℝ) : ℂ) • F.T_diag e) * NormedSpace.exp (Spectral.diag k) +
          Hubbard.Ward.W h F.X_diag *
            fderiv ℝ NormedSpace.exp (Spectral.diag k) (Hubbard.Ward.W h F.X_diag)) := by
      have hB0_tr : adjointBy V (B 0) = Hubbard.Ward.W h F.X_diag := by
        rw [hB0, map_sum, ← hReq]
        simp only [map_smul, Hubbard.Ward.W, ofReal, RealFamily.X_diag, V]
      have hT0_tr : adjointBy V (∑ e, ((hR e ^ 2 : ℝ) : ℂ) • F.T e) =
          ∑ e, ((hR e ^ 2 : ℝ) : ℂ) • F.T_diag e := by
        rw [map_sum]
        simp only [map_smul, RealFamily.T_diag, V]
      rw [← tr_adjointBy V, map_add, map_mul, map_mul, ← exp_adjointBy, ← dexp_adjointBy,
        hA0_diag, hB0_tr, hT0_tr]
    have hWh_herm : (Hubbard.Ward.W h F.X_diag).IsHermitian := by
      change (Hubbard.Ward.W h F.X_diag)ᴴ = Hubbard.Ward.W h F.X_diag
      rw [← star_dir h F.X_diag_herm, hh]
    rw [div_right_comm, htr, hpart0, normalized_second k hWh_herm, state_real_sq_sum, hReq]
    rw [RealFamily.form, diagR_response k F.T_diag F.X_diag_herm h]
    ring
  rw [hsec_eq] at hlimDiv
  have hlimC := (Complex.continuous_ofReal.tendsto _).comp hlimDiv
  have hreal_rhs : ((-(diagR F.form h) / 2 : ℝ) : ℂ) = -(F.form h h) / 2 := by
    rw [RealFamily.form, response_real_diag _ _ F.X_diag_herm hh]
    push_cast
    rfl
  rw [hreal_rhs] at hlimC
  refine hlimC.congr' (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply, diffRay, hpart_eq, h1, Complex.real_smul]
  have hpos : (part A 0 : ℂ) ≠ 0 := by exact_mod_cast (F.rayZ_pos hR 0).ne'
  push_cast
  field_simp

/-! ### Exact `x`-axis and `y`-axis Gibbs `Current` via global `π/2` spin rotations -/

/-- If a unitary `U` commutes with `diag k`, it commutes with `dress k` and preserves
thermal `Current` bounds. -/
theorem current_adjointBy_comm {ι : Type} [Fintype ι] [DecidableEq ι]
    {G : Links V E} {k : ι → ℝ} (U : unitary (Spectral.Op ι))
    (hU : Commute (U : Spectral.Op ι) (Spectral.diag k))
    {K : ℝ} {X : E → Spectral.Op ι}
    (hcur : Current G.fields (state k) K (fun e => dress k (X e))) :
    Current G.fields (state k) K (fun e => dress k (adjointBy U (X e))) := by
  let +nondep : NormedAlgebra ℚ (Spectral.Op ι) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hU_diag : adjointBy U (Spectral.diag k) = Spectral.diag k := by
    rw [adjointBy_apply, hU.eq, mul_assoc, U.property.2, mul_one]
  have hU_exp_adj : adjointBy U (NormedSpace.exp (Spectral.diag k)) =
      NormedSpace.exp (Spectral.diag k) := by
    rw [← exp_adjointBy, hU_diag]
  have hdress (B : Spectral.Op ι) :
      dress k (adjointBy U B) = adjointBy U (dress k B) := by
    have hdiag_h : (Spectral.diag k).IsHermitian := by
      change (Spectral.diag k)ᴴ = Spectral.diag k
      ext i j
      simp only [Spectral.diag, conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    apply (TraceJet.syl_inv hdiag_h).injective
    change TraceJet.syl (NormedSpace.exp (Spectral.diag k)) (dress k (adjointBy U B)) =
      TraceJet.syl (NormedSpace.exp (Spectral.diag k)) (adjointBy U (dress k B))
    rw [TraceJet.syl_apply, TraceJet.syl_apply, ← qbp]
    have hrhs : J (adjointBy U (dress k B)) (NormedSpace.exp (Spectral.diag k)) =
        adjointBy U (J (dress k B) (NormedSpace.exp (Spectral.diag k))) := by
      rw [J, J, map_add, map_mul, map_mul, hU_exp_adj]
    have hd : fderiv ℝ NormedSpace.exp (Spectral.diag k) (adjointBy U B) =
        adjointBy U (fderiv ℝ NormedSpace.exp (Spectral.diag k) B) := by
      conv_lhs => rw [← hU_diag]
      exact dexp_adjointBy U (Spectral.diag k) B
    rw [hrhs, ← qbp, two_smul, two_smul, map_add, hd]
  have hstate (M : Spectral.Op ι) : state k (adjointBy U M) = state k M := by
    rw [TraceJet.normalized, TraceJet.normalized]
    congr 1
    conv_lhs => rw [← hU_exp_adj, ← map_mul, tr_adjointBy]
  intro f
  have hf := hcur f
  have hW : W (G.fields.d f) (fun e => dress k (adjointBy U (X e))) =
      adjointBy U (W (G.fields.d f) (fun e => dress k (X e))) := by
    simp only [W, hdress, map_sum, map_smul]
  rw [hW]
  constructor
  · change Real.sqrt ‖state k (adjointBy U _ * star (adjointBy U _))‖ ≤ _
    rw [← adjointBy_star, ← map_mul, hstate]
    exact hf.left
  · change Real.sqrt ‖state k (star (adjointBy U _) * adjointBy U _)‖ ≤ _
    rw [← adjointBy_star, ← map_mul, hstate]
    exact hf.right

/-- Edge current operator along an arbitrary skew-Hermitian spin axis `a : M₂`
(`star a = -a`, e.g. `ax`, `ay`, `az`). -/
def axisCurrent (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ)
    (P : Finset (Mode L) → Prop) (β : ℝ) (a : M₂) (e : E) :
    Spectral.Op (SecConfig L P) :=
  (-β : ℝ) • (edgeBlock G σ κ P e a + (edgeBlock G σ κ P e a)ᴴ)

lemma axisCurrent_z_eq (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ)
    (W : Matrix (Site L) (Site L) ℝ) (hW : W.IsHermitian)
    (P : Finset (Mode L) → Prop) [DecidablePred P] (hP : SpinSector L P)
    (b : ℝ) (hb : 0 ≤ b) (hκ : ∀ e, ‖κ e‖ ≤ b) (β : ℝ) (e : E) :
    axisCurrent G σ κ P β az e =
      -((fockPeierls G σ κ W hW P hP b hb hκ).X_spin β e) := by
  unfold axisCurrent AbstractPeierls.X_spin AbstractPeierls.X_gen
  dsimp only [fockPeierls]
  have h1 :
      edgeBlock G σ κ P e az =
        (star (κ e) * (-Complex.I / 2)) •
            toMat P (cre (σ (G.tail e), 0) * ann (σ (G.head e), 0)) +
          (star (κ e) * (Complex.I / 2)) •
            toMat P (cre (σ (G.tail e), 1) * ann (σ (G.head e), 1)) := by
    rw [edgeBlock, hopMat]
    simp only [Fin.sum_univ_two, az, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_smul, add_zero, zero_add, smul_add, smul_smul]
  have h2 :
      (edgeBlock G σ κ P e az)ᴴ =
        (κ e * (Complex.I / 2)) •
            toMat P (cre (σ (G.head e), 0) * ann (σ (G.tail e), 0)) +
          (κ e * (-Complex.I / 2)) •
            toMat P (cre (σ (G.head e), 1) * ann (σ (G.tail e), 1)) := by
    rw [h1, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
      toMat_conjTranspose_cre_ann, toMat_conjTranspose_cre_ann]
    congr 1
    · congr 1
      simp [map_div₀, map_neg, Complex.conj_I]
    · congr 1
      simp [map_div₀, Complex.conj_I]
  rw [h2, h1]
  simp only [toMat_smul, conjTranspose_smul, toMat_conjTranspose_cre_ann, ← Complex.coe_smul,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  module

private def conjUnitary {ι : Type} [Fintype ι] [DecidableEq ι]
    (V U : unitary (Spectral.Op ι)) : unitary (Spectral.Op ι) :=
  ⟨adjointBy V (U : Spectral.Op ι), by
    constructor
    · rw [← adjointBy_star, ← map_mul, U.property.1, map_one]
    · rw [← adjointBy_star, ← map_mul, U.property.2, map_one]⟩

private lemma adjointBy_conjUnitary {ι : Type} [Fintype ι] [DecidableEq ι]
    (V U : unitary (Spectral.Op ι)) (A : Spectral.Op ι) :
    adjointBy (conjUnitary V U) (adjointBy V A) = adjointBy V (adjointBy U A) := by
  rw [adjointBy_apply]
  change adjointBy V (U : Spectral.Op ι) * adjointBy V A *
    star (adjointBy V (U : Spectral.Op ι)) = _
  rw [← adjointBy_star, ← map_mul, ← map_mul]
  rfl

private lemma adjointBy_axisCurrent (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ)
    {P : Finset (Mode L) → Prop} [DecidablePred P] (hP : SpinSector L P) (β : ℝ)
    {c : M₂} (hc : star c = -c) (θ : ℝ) (a : M₂)
    (hrot : NormedSpace.exp (θ • c) * az * NormedSpace.exp (-(θ • c)) = a) (e : E) :
    adjointBy (siteU P (A := fun _ => c) (fun _ => hc) θ) (axisCurrent G σ κ P β az e) =
      axisCurrent G σ κ P β a e := by
  unfold axisCurrent
  rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_add]
  congr 1
  have hblk : adjointBy (siteU P (A := fun _ => c) (fun _ => hc) θ) (edgeBlock G σ κ P e az) =
      edgeBlock G σ κ P e a := by
    simp only [edgeBlock, map_smul, adjointBy_siteU_hopMat hP (fun _ => hc), hrot]
  have hblk_star :
      adjointBy (siteU P (A := fun _ => c) (fun _ => hc) θ) (edgeBlock G σ κ P e az)ᴴ =
        (edgeBlock G σ κ P e a)ᴴ := by
    rw [← Matrix.star_eq_conjTranspose, adjointBy_star, hblk, Matrix.star_eq_conjTranspose]
  rw [hblk, hblk_star]

private lemma global_siteU_fixes_su2K_one (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ)
    (W : Matrix (Site L) (Site L) ℝ) {P : Finset (Mode L) → Prop} [DecidablePred P]
    (hP : SpinSector L P) (β : ℝ) {c : M₂} (hc : star c = -c) (θ : ℝ) :
    adjointBy (siteU P (A := fun _ => c) (fun _ => hc) θ) (su2K G σ κ W P β 1) =
      su2K G σ κ W P β 1 := by
  rw [su2K_local_gauge G σ κ W hP β (fun _ => hc) θ 1]
  congr 1
  funext e
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  simp only [Pi.one_apply, mul_one]
  rw [← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
    NormedSpace.exp_zero]

private lemma transfer_axisCurrent (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ)
    (W : Matrix (Site L) (Site L) ℝ) {P : Finset (Mode L) → Prop} [DecidablePred P]
    (hP : SpinSector L P) (β : ℝ)
    (V : unitary (Spectral.Op (SecConfig L P))) (k : SecConfig L P → ℝ)
    (hspec : adjointBy V (su2K G σ κ W P β 1) = Spectral.diag k)
    {K : ℝ}
    (hz_cur : Current G.fields (state k) K
      (fun e => dress k (adjointBy V (axisCurrent G σ κ P β az e))))
    {c : M₂} (hc : star c = -c) (θ : ℝ) (a : M₂)
    (hrot : NormedSpace.exp (θ • c) * az * NormedSpace.exp (-(θ • c)) = a) :
    Current G.fields (state k) K
      (fun e => dress k (adjointBy V (axisCurrent G σ κ P β a e))) := by
  let U_phys := siteU P (A := fun _ => c) (fun _ => hc) θ
  let U_diag := conjUnitary V U_phys
  have hfix : adjointBy U_diag (Spectral.diag k) = Spectral.diag k := by
    rw [← hspec, adjointBy_conjUnitary, global_siteU_fixes_su2K_one G σ κ W hP β hc θ]
  have hcomm : Commute (U_diag : Spectral.Op (SecConfig L P)) (Spectral.diag k) := by
    change (U_diag : Spectral.Op (SecConfig L P)) * Spectral.diag k =
      Spectral.diag k * (U_diag : Spectral.Op (SecConfig L P))
    calc
      (U_diag : Spectral.Op (SecConfig L P)) * Spectral.diag k
          = adjointBy U_diag (Spectral.diag k) * (U_diag : Spectral.Op (SecConfig L P)) := by
            rw [adjointBy_apply, mul_assoc, mul_assoc, U_diag.property.1, mul_one]
      _ = Spectral.diag k * (U_diag : Spectral.Op (SecConfig L P)) := by rw [hfix]
  have hc' := current_adjointBy_comm U_diag hcomm hz_cur
  have hfun :
      (fun e => dress k (adjointBy U_diag (adjointBy V (axisCurrent G σ κ P β az e)))) =
      (fun e => dress k (adjointBy V (axisCurrent G σ κ P β a e))) := by
    funext e
    rw [adjointBy_conjUnitary, adjointBy_axisCurrent G σ κ hP β hc θ a hrot e]
  rwa [hfun] at hc'

/-- Unconditional Gibbs `Current` control along the `x`-axis (`ax`) and `y`-axis (`ay`)
in the fixed eigenbasis of `K(0)`, with the exact constant `√(2 β b)`. -/
theorem axisCurrent_gibbsCurrent_x_y (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ)
    (W : Matrix (Site L) (Site L) ℝ) (hW : W.IsHermitian)
    (P : Finset (Mode L) → Prop) [DecidablePred P] [Nonempty (SecConfig L P)]
    (hP : SpinSector L P) (b : ℝ) (hb : 0 ≤ b) (hκ : ∀ e, ‖κ e‖ ≤ b)
    {β : ℝ} (hβ : 0 ≤ β) :
    let F := (fockPeierls G σ κ W hW P hP b hb hκ).spinFamily hβ
    Current G.fields (state F.eigenvals) (Real.sqrt (2 * (β * b)))
      (fun e => dress F.eigenvals (adjointBy F.eigenUnit (axisCurrent G σ κ P β ax e))) ∧
    Current G.fields (state F.eigenvals) (Real.sqrt (2 * (β * b)))
      (fun e => dress F.eigenvals (adjointBy F.eigenUnit (axisCurrent G σ κ P β ay e))) := by
  intro F
  let V := F.eigenUnit
  let k := F.eigenvals
  have hspec : adjointBy V (su2K G σ κ W P β 1) = Spectral.diag k := by
    rw [su2K_one_eq G σ κ W hW P hP b hb hκ β]
    exact (congrArg (adjointBy V) (F.herm 0).spectral_theorem).trans
      (adjointBy_star_self (F.herm 0).eigenvectorUnitary (Spectral.diag k))
  have hz_cur :
      Current G.fields (state k) (Real.sqrt (2 * (β * b)))
        (fun e => dress k (adjointBy V (axisCurrent G σ κ P β az e))) := by
    have h0 := (fockPeierls G σ κ W hW P hP b hb hκ).spin_gibbsCurrent hβ
    intro f
    have hf := h0 f
    have hneg :
        Hubbard.Ward.W (G.fields.d f)
          (fun e => dress k (adjointBy V (axisCurrent G σ κ P β az e))) =
        -(Hubbard.Ward.W (G.fields.d f) (fun e => dress k (F.X_diag e))) := by
      simp only [Hubbard.Ward.W, axisCurrent_z_eq G σ κ W hW P hP b hb hκ, map_neg,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hd_neg : ∀ M : Spectral.Op (SecConfig L P), dress k (-M) = -dress k M := fun M => by
        ext i j; simp [dress]
      rw [hd_neg, smul_neg]
      rfl
    rw [hneg]
    constructor
    · simpa [Thermal.lnorm, star_neg, neg_mul, mul_neg, neg_neg] using hf.left
    · simpa [Thermal.rnorm, star_neg, neg_mul, mul_neg, neg_neg] using hf.right
  exact ⟨transfer_axisCurrent G σ κ W hP β V k hspec hz_cur axes_star.2.1 (Real.pi / 2) ax
      exp_ay_conj_az,
    transfer_axisCurrent G σ κ W hP β V k hspec hz_cur axes_star.1 (-(Real.pi / 2)) ay
      (by simpa [neg_smul] using exp_ax_conj_az)⟩

end FullSU2Model

#print axioms cre_ann_comm
#print axioms adjointBy_siteU_densityInt
#print axioms adjointBy_siteU_hopMat
#print axioms su2W_symmetries
#print axioms su2W_planePath
#print axioms su2W_secondTaylor
#print axioms axisCurrent_gibbsCurrent_x_y

end Hubbard.Ward.SpinResponse
