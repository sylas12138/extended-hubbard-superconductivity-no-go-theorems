module

public import NoGo.SpinResponsePeierls
public import NoGo.Twist

@[expose] public section

/-!
# Physical CAR Fock-space instantiation of weighted Peierls spin response

This module constructs the exact finite-sector matrix representation of the
physical spinful CAR Hubbard Hamiltonian `Reflect.phys` on any configuration
sector `P : Finset (Mode L) → Prop` invariant under total particle number
and global spin flip (including canonical fixed total particle number `S.card = N`,
canonical half filling `half = true`, and centered grand canonical `half = false`).

Key results (all unconditional on the physical CAR model):
1. Exact matrix exponential and trace equality `part = thermalZ` via
   `Hubbard.Euler.quadratic`.
2. Exact L2-operator norm bound `‖toMat P (cre a * ann b)‖ ≤ 1`.
3. Exact diagonal phase gauge unitary `gaugeDiag` and global π spin-flip unitary
   `spinFlipU` (with exact fermion double-occupancy sign).
4. Bond-summed hopping matrix `bondMat` permitting arbitrary complex orbital
   phases and repeated site pairs (e.g. `L = 2`), yielding `AbstractPeierls`,
   `Curvature` for both spin and charge paths, `Links.Response`, Gibbs `Current`,
   and the half-filled reflection inequality `chargeCurv ≤ 4 * spinCurv` via
   `Reflect.partition_spinful`.
-/

noncomputable section

namespace Hubbard.Ward.SpinResponse

open Hubbard.Ward Hubbard.Ward.Spectral Hubbard.GraphPair Hubbard.GraphPair.Reflect
open NormedSpace Matrix Finset Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology

section SectorMatrix

variable {Δ : ℕ} {L : Graph Δ}

/-- Configuration subtype for a sector predicate `P : Finset (Mode L) → Prop`. -/
abbrev SecConfig (L : Graph Δ) (P : Finset (Mode L) → Prop) : Type :=
  { S : Finset (Mode L) // P S }

/-- States supported inside the sector predicate `P`. -/
def InSec (P : Finset (Mode L) → Prop) (ψ : State L) : Prop :=
  ∀ S, ψ S ≠ 0 → P S

/-- Operator preserving the sector predicate `P`. -/
def PreservesSec (P : Finset (Mode L) → Prop) (A : GraphPair.Op L) : Prop :=
  ∀ ψ, InSec P ψ → InSec P (A ψ)

/-- Predicate matching `Partition.thermalZ`: `false` = grand canonical (all configs),
`true` = canonical half filling (`S.card = L.n`). -/
def halfPred (L : Graph Δ) (half : Bool) (S : Finset (Mode L)) : Prop :=
  half = false ∨ S.card = L.n

instance instDecidablePredHalfPred (L : Graph Δ) (half : Bool) :
    DecidablePred (halfPred L half) := fun S => by
  unfold halfPred
  infer_instance

instance instNonemptySecConfigHalf (L : Graph Δ) (half : Bool) :
    Nonempty (SecConfig L (halfPred L half)) := by
  let S₀ : Finset (Mode L) := Finset.univ.image fun i : Site L => (i, (0 : Spin))
  have hcard : S₀.card = L.n := by
    rw [Finset.card_image_of_injective _ (fun i j h => (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  exact ⟨⟨S₀, Or.inr hcard⟩⟩

lemma ket_expand (ψ : State L) : ψ = ∑ S : Finset (Mode L), ψ S • basisKet S := by
  funext R
  simp [basisKet, Finset.sum_apply, Pi.smul_apply]

lemma sum_sec {α : Type*} [AddCommMonoid α] {P : Finset (Mode L) → Prop} [DecidablePred P]
    (f : Finset (Mode L) → α) :
    (∑ S : SecConfig L P, f S.1) = ∑ S : Finset (Mode L), if P S then f S else 0 := by
  have huniv : (Finset.univ : Finset (SecConfig L P)) = Finset.univ.subtype P := by
    ext S; simp
  rw [huniv, Finset.sum_subtype_eq_sum_filter, Finset.sum_filter]

lemma overlap_basisKet (S : Finset (Mode L)) (ψ : State L) :
    overlap (basisKet S) ψ = ψ S := by
  simp [overlap, basisKet]

lemma inSec_basisKet {P : Finset (Mode L) → Prop} {S : Finset (Mode L)} (hS : P S) :
    InSec P (basisKet S) := by
  intro R hR
  by_cases h : R = S
  · exact h ▸ hS
  · simp [basisKet, h] at hR

lemma ket_expand_inSec {P : Finset (Mode L) → Prop} [DecidablePred P]
    {ψ : State L} (hψ : InSec P ψ) :
    ψ = ∑ S : SecConfig L P, ψ S.1 • basisKet S.1 := by
  funext R
  rw [Finset.sum_apply]
  by_cases hP : P R
  · rw [Finset.sum_eq_single ⟨R, hP⟩]
    · simp [basisKet]
    · intro T _ hT
      have hne : R ≠ T.1 := fun h => hT (Subtype.ext h.symm)
      simp [basisKet, hne]
    · intro h
      exact absurd (mem_univ _) h
  · have h0 : ψ R = 0 := by_contra fun h => hP (hψ R h)
    rw [h0]
    symm
    exact Finset.sum_eq_zero fun T _ => by
      have hne : R ≠ T.1 := fun h => hP (h ▸ T.2)
      simp [basisKet, hne]

lemma preservesSec_one (P : Finset (Mode L) → Prop) : PreservesSec P (1 : GraphPair.Op L) :=
  fun _ hψ => hψ

lemma preservesSec_add {P : Finset (Mode L) → Prop} {A B : GraphPair.Op L}
    (hA : PreservesSec P A) (hB : PreservesSec P B) : PreservesSec P (A + B) := by
  intro ψ hψ S hS
  by_cases h : A ψ S = 0
  · exact hB ψ hψ S fun h' => hS (by simp [h, h'])
  · exact hA ψ hψ S h

lemma preservesSec_smul {P : Finset (Mode L) → Prop} {A : GraphPair.Op L}
    (hA : PreservesSec P A) (c : ℂ) : PreservesSec P (c • A) := by
  intro ψ hψ S hS
  exact hA ψ hψ S fun h => hS (by simp [h])

lemma preservesSec_mul {P : Finset (Mode L) → Prop} {A B : GraphPair.Op L}
    (hA : PreservesSec P A) (hB : PreservesSec P B) : PreservesSec P (A * B) :=
  fun ψ hψ => hA (B ψ) (hB ψ hψ)

lemma preservesSec_pow {P : Finset (Mode L) → Prop} {A : GraphPair.Op L}
    (hA : PreservesSec P A) (n : ℕ) : PreservesSec P (A ^ n) := by
  induction n with
  | zero => exact preservesSec_one P
  | succ n ih => rw [pow_succ']; exact preservesSec_mul hA ih

lemma preservesSec_sum {ι : Type*} [Fintype ι] {P : Finset (Mode L) → Prop}
    {f : ι → GraphPair.Op L} (hf : ∀ i, PreservesSec P (f i)) :
    PreservesSec P (∑ i, f i) := by
  intro ψ hψ S hS
  by_contra hP
  apply hS
  rw [LinearMap.sum_apply, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by_contra fun h => hP (hf i ψ hψ S h)

/-- Matrix compression of a physical Fock operator `A : Op L` onto `SecConfig L P`. -/
def toMat (P : Finset (Mode L) → Prop) (A : GraphPair.Op L) :
    Spectral.Op (SecConfig L P) :=
  Matrix.of fun S T => A (basisKet T.1) S.1

/-- Same matrix compression on continuous linear maps `State L →L[ℂ] State L`. -/
def toMatCLM (P : Finset (Mode L) → Prop) :
    (State L →L[ℂ] State L) →ₗ[ℂ] Spectral.Op (SecConfig L P) where
  toFun A := Matrix.of fun S T => A (basisKet T.1) S.1
  map_add' A B := by ext S T; simp
  map_smul' c A := by ext S T; simp

lemma toMat_apply (P : Finset (Mode L) → Prop) (A : GraphPair.Op L) (S T : SecConfig L P) :
    toMat P A S T = A (basisKet T.1) S.1 := rfl

lemma toMat_zero (P : Finset (Mode L) → Prop) : toMat P (0 : GraphPair.Op L) = 0 := by
  ext S T; simp [toMat_apply]

lemma toMat_one (P : Finset (Mode L) → Prop) : toMat P (1 : GraphPair.Op L) = 1 := by
  ext S T
  simp only [toMat_apply, one_apply_eq_self, basisKet, Matrix.one_apply]
  by_cases h : S = T
  · subst h; simp
  · have hne : S.1 ≠ T.1 := fun he => h (Subtype.ext he)
    simp [h, hne]

lemma toMat_add (P : Finset (Mode L) → Prop) (A B : GraphPair.Op L) :
    toMat P (A + B) = toMat P A + toMat P B := by
  ext S T; simp [toMat_apply]

lemma toMat_smul (P : Finset (Mode L) → Prop) (c : ℂ) (A : GraphPair.Op L) :
    toMat P (c • A) = c • toMat P A := by
  ext S T; simp [toMat_apply]

lemma toMat_sum {ι : Type*} [Fintype ι] (P : Finset (Mode L) → Prop) (f : ι → GraphPair.Op L) :
    toMat P (∑ i, f i) = ∑ i, toMat P (f i) := by
  ext S T
  simp [toMat_apply, LinearMap.sum_apply, Finset.sum_apply, Matrix.sum_apply]

lemma toMat_mul {P : Finset (Mode L) → Prop} [DecidablePred P] {A B : GraphPair.Op L}
    (hB : PreservesSec P B) :
    toMat P (A * B) = toMat P A * toMat P B := by
  ext S T
  rw [toMat_apply, mul_apply_eq_comp, Matrix.mul_apply]
  have hBT : InSec P (B (basisKet T.1)) := hB _ (inSec_basisKet T.2)
  conv_lhs => rw [ket_expand_inSec hBT]
  rw [map_sum, Finset.sum_apply]
  refine Fintype.sum_congr _ _ fun R => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, toMat_apply, toMat_apply, mul_comm]

lemma toMat_pow {P : Finset (Mode L) → Prop} [DecidablePred P] {A : GraphPair.Op L}
    (hA : PreservesSec P A) (n : ℕ) :
    toMat P (A ^ n) = (toMat P A) ^ n := by
  induction n with
  | zero => exact toMat_one P
  | succ n ih => rw [pow_succ', pow_succ', toMat_mul (preservesSec_pow hA n), ih]

lemma toMat_isHermitian (P : Finset (Mode L) → Prop) {A : GraphPair.Op L}
    (hA : ∀ x y, overlap (A x) y = overlap x (A y)) :
    (toMat P A).IsHermitian := by
  change (toMat P A)ᴴ = toMat P A
  ext S T
  rw [conjTranspose_apply, toMat_apply, toMat_apply,
    ← overlap_basisKet T.1 (A (basisKet S.1)),
    ← overlap_basisKet S.1 (A (basisKet T.1)),
    ov_flip, hA]

lemma toMat_conjTranspose_cre_ann (P : Finset (Mode L) → Prop) (a b : Mode L) :
    (toMat P (cre a * ann b))ᴴ = toMat P (cre b * ann a) := by
  ext S T
  rw [conjTranspose_apply, toMat_apply, toMat_apply,
    ← overlap_basisKet T.1 ((cre a * ann b) (basisKet S.1)),
    ← overlap_basisKet S.1 ((cre b * ann a) (basisKet T.1)),
    ov_flip, mul_apply_eq_comp, mul_apply_eq_comp, adj_cre, adj_ann]

/-- Exact equality between the matrix exponential in `SecConfig L P` and the
compressed Fock-space thermal exponential `Reflect.thermal`. -/
theorem toMat_thermal {P : Finset (Mode L) → Prop} [DecidablePred P]
    [Nonempty (SecConfig L P)] (β : ℝ)
    {A : GraphPair.Op L} (hA : PreservesSec P A) :
    NormedSpace.exp ((-β : ℝ) • toMat P A) = toMatCLM P (thermal β A) := by
  let X : State L →L[ℂ] State L := (-β) • LinearMap.toContinuousLinearMap A
  let Y : Spectral.Op (SecConfig L P) := (-β : ℝ) • toMat P A
  let F (n : ℕ) : State L →L[ℂ] State L := 1 + (n : ℝ)⁻¹ • X
  let M (n : ℕ) : Spectral.Op (SecConfig L P) := 1 + (n : ℝ)⁻¹ • Y
  have hF_op (n : ℕ) :
      (F n).toLinearMap =
        (1 : GraphPair.Op L) + (((n : ℝ)⁻¹ * (-β) : ℝ) : ℂ) • A := by
    apply LinearMap.ext
    intro ψ
    change ψ + (n : ℝ)⁻¹ • ((-β) • A ψ) = ψ + (((n : ℝ)⁻¹ * (-β) : ℝ) : ℂ) • A ψ
    rw [smul_smul, Complex.coe_smul]
  have hF_pres (n : ℕ) : PreservesSec P (F n).toLinearMap := by
    rw [hF_op n]
    exact preservesSec_add (preservesSec_one P) (preservesSec_smul hA _)
  have hF_mat (n : ℕ) : toMat P (F n).toLinearMap = M n := by
    rw [hF_op n, toMat_add, toMat_one, toMat_smul]
    simp only [M, Y, Complex.coe_smul, smul_smul]
  have hpow (n : ℕ) : toMatCLM P (F n ^ n) = M n ^ n := by
    have h1 : toMatCLM P (F n ^ n) = toMat P ((F n ^ n).toLinearMap) := rfl
    have h2 (m : ℕ) : (F n ^ m).toLinearMap = (F n).toLinearMap ^ m := by
      induction m with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ']
        apply LinearMap.ext
        intro ψ
        funext S
        change (F n) ((F n ^ k) ψ) S = ((F n).toLinearMap) (((F n).toLinearMap ^ k) ψ) S
        rw [← ih]
        rfl
    rw [h1, h2 n, toMat_pow (hF_pres n), hF_mat]
  have he1 : Tendsto (fun n : ℕ => F n ^ n) atTop (𝓝 (NormedSpace.exp X)) := by
    simpa only [F, smul_zero, add_zero] using Hubbard.Euler.quadratic X 0
  have he2 : Tendsto (fun n : ℕ => M n ^ n) atTop (𝓝 (NormedSpace.exp Y)) := by
    simpa only [M, smul_zero, add_zero] using Hubbard.Euler.quadratic Y 0
  have hc : Continuous (toMatCLM P) :=
    (toMatCLM P).continuous_of_finiteDimensional
  have hlim := (hc.tendsto _).comp he1
  have hlim' : Tendsto (fun n : ℕ => M n ^ n) atTop (𝓝 (toMatCLM P (NormedSpace.exp X))) := by
    refine hlim.congr fun n => ?_
    exact hpow n
  exact tendsto_nhds_unique he2 hlim'

/-- Exact equality between `Spectral.part` on `SecConfig L (halfPred L half)` and
`Partition.thermalZ half β`. -/
theorem part_eq_thermalZ (half : Bool) (β : ℝ) {H : ℝ → GraphPair.Op L}
    (hH : ∀ t, PreservesSec (halfPred L half) (H t)) (t : ℝ) :
    part (fun s => (-β : ℝ) • toMat (halfPred L half) (H s)) t = thermalZ half β (H t) := by
  rw [part, toMat_thermal β (hH t), thermalZ]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, toMatCLM, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply]
  rw [sum_sec (P := halfPred L half) (fun S => thermal β (H t) (basisKet S) S)]
  rfl

end SectorMatrix

section NormBound

variable {Δ : ℕ} {L : Graph Δ}

lemma norm_phase (a : Mode L) (S : Finset (Mode L)) : ‖phase a S‖ = 1 := by
  simp [phase]

lemma dotR_cre_le (a : Mode L) (ψ : State L) :
    dotR (cre a ψ) (cre a ψ) ≤ dotR ψ ψ := by
  rw [dotR_eq_sum, dotR_eq_sum]
  have heq :
      (∑ S : Finset (Mode L), ‖cre a ψ S‖ ^ 2) =
      ∑ T : Finset (Mode L), if a ∉ T then ‖ψ T‖ ^ 2 else 0 := by
    apply Fintype.sum_equiv ⟨flipOcc a, flipOcc a, flipOcc_invol a, flipOcc_invol a⟩
    intro S
    change ‖cre a ψ S‖ ^ 2 = if a ∉ flipOcc a S then ‖ψ (flipOcc a S)‖ ^ 2 else 0
    by_cases ha : a ∈ S
    · have hnot : a ∉ S.erase a := Finset.notMem_erase a S
      simp [cre_eval, flipOcc, ha, hnot, norm_phase]
    · have hmem : a ∈ insert a S := Finset.mem_insert_self a S
      simp [cre_eval, flipOcc, ha, hmem]
  rw [heq]
  refine Finset.sum_le_sum fun T _ => ?_
  by_cases h : a ∉ T <;> simp [h]

lemma dotR_ann_le (b : Mode L) (ψ : State L) :
    dotR (ann b ψ) (ann b ψ) ≤ dotR ψ ψ := by
  rw [dotR_eq_sum, dotR_eq_sum]
  have heq :
      (∑ S : Finset (Mode L), ‖ann b ψ S‖ ^ 2) =
      ∑ T : Finset (Mode L), if b ∈ T then ‖ψ T‖ ^ 2 else 0 := by
    apply Fintype.sum_equiv ⟨flipOcc b, flipOcc b, flipOcc_invol b, flipOcc_invol b⟩
    intro S
    change ‖ann b ψ S‖ ^ 2 = if b ∈ flipOcc b S then ‖ψ (flipOcc b S)‖ ^ 2 else 0
    by_cases hb : b ∈ S
    · have hnot : b ∉ S.erase b := Finset.notMem_erase b S
      simp [ann_eval, flipOcc, hb, hnot]
    · have hmem : b ∈ insert b S := Finset.mem_insert_self b S
      simp [ann_eval, flipOcc, hb, hmem, norm_phase]
  rw [heq]
  refine Finset.sum_le_sum fun T _ => ?_
  by_cases h : b ∈ T <;> simp [h]

/-- Every compressed one-body hopping operator `cre a * ann b` has L2 operator norm `≤ 1`
in every configuration sector `P`. -/
theorem norm_toMat_cre_ann_le_one (P : Finset (Mode L) → Prop) [DecidablePred P]
    (a b : Mode L) :
    ‖toMat P (cre a * ann b)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  let ψ : State L := fun S => if h : P S then x ⟨S, h⟩ else 0
  have hψ_sec : InSec P ψ := by
    intro S hS
    by_contra hP
    exact hS (by simp [ψ, hP])
  have hψ_norm : dotR ψ ψ = ∑ T : SecConfig L P, ‖x T‖ ^ 2 := by
    rw [dotR_eq_sum]
    have hsum := sum_sec (P := P) (fun S => ‖ψ S‖ ^ 2)
    have hsub : (∑ T : SecConfig L P, ‖ψ T.1‖ ^ 2) = ∑ T : SecConfig L P, ‖x T‖ ^ 2 := by
      refine Fintype.sum_congr _ _ fun T => ?_
      simp [ψ, T.2]
    rw [← hsub, hsum]
    refine Fintype.sum_congr _ _ fun S => ?_
    by_cases h : P S <;> simp [ψ, h]
  have hmul (S : SecConfig L P) :
      ((toMat P (cre a * ann b)).toEuclideanLin x) S = (cre a * ann b) ψ S.1 := by
    change ((toMat P (cre a * ann b)) *ᵥ x.ofLp) S = _
    rw [Matrix.mulVec, dotProduct]
    conv_rhs => rw [ket_expand_inSec hψ_sec]
    rw [map_sum, Finset.sum_apply]
    refine Fintype.sum_congr _ _ fun T => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, toMat_apply]
    simp only [ψ, T.2, ↓reduceDIte]
    rw [mul_comm]
  have hsq :
      ‖(toMat P (cre a * ann b)).toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc
      ∑ S : SecConfig L P, ‖((toMat P (cre a * ann b)).toEuclideanLin x) S‖ ^ 2
          = ∑ S : SecConfig L P, ‖(cre a (ann b ψ)) S.1‖ ^ 2 := by
            refine Fintype.sum_congr _ _ fun S => by rw [hmul S]; rfl
      _ = ∑ S : Finset (Mode L), if P S then ‖(cre a (ann b ψ)) S‖ ^ 2 else 0 :=
            sum_sec (P := P) (fun S => ‖(cre a (ann b ψ)) S‖ ^ 2)
      _ ≤ ∑ S : Finset (Mode L), ‖(cre a (ann b ψ)) S‖ ^ 2 :=
            Finset.sum_le_sum fun S _ => by by_cases h : P S <;> simp [h]
      _ = dotR (cre a (ann b ψ)) (cre a (ann b ψ)) := (dotR_eq_sum _).symm
      _ ≤ dotR (ann b ψ) (ann b ψ) := dotR_cre_le a _
      _ ≤ dotR ψ ψ := dotR_ann_le b ψ
      _ = ∑ T : SecConfig L P, ‖x T‖ ^ 2 := hψ_norm
  exact le_of_sq_le_sq hsq (norm_nonneg x)

end NormBound

section GaugeUnitary

variable {Δ : ℕ} {L : Graph Δ}

/-- Spin-dependent weight on a mode `(i, s)`. -/
def spinWeight (α_up α_dn : ℝ) (f : Site L → ℝ) (a : Mode L) : ℝ :=
  (if a.2 = 0 then α_up else α_dn) * f a.1

/-- Diagonal phase on Fock configuration `S`. -/
def phaseWeight (α_up α_dn : ℝ) (f : Site L → ℝ) (S : Finset (Mode L)) : ℂ :=
  Complex.exp (((∑ a ∈ S, spinWeight α_up α_dn f a : ℝ) : ℂ) * Complex.I)

lemma star_phaseWeight (α_up α_dn : ℝ) (f : Site L → ℝ) (S : Finset (Mode L)) :
    star (phaseWeight α_up α_dn f S) =
      Complex.exp (-(((∑ a ∈ S, spinWeight α_up α_dn f a : ℝ) : ℂ) * Complex.I)) :=
  star_exp_real_mul_I _

lemma star_phaseWeight_mul_self (α_up α_dn : ℝ) (f : Site L → ℝ) (S : Finset (Mode L)) :
    star (phaseWeight α_up α_dn f S) * phaseWeight α_up α_dn f S = 1 := by
  rw [star_phaseWeight, phaseWeight, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

lemma phaseWeight_mul_star_self (α_up α_dn : ℝ) (f : Site L → ℝ) (S : Finset (Mode L)) :
    phaseWeight α_up α_dn f S * star (phaseWeight α_up α_dn f S) = 1 := by
  rw [mul_comm, star_phaseWeight_mul_self]

/-- Exact diagonal phase gauge unitary on `SecConfig L P`. -/
def gaugeDiag (P : Finset (Mode L) → Prop) [DecidablePred P] (α_up α_dn : ℝ) (f : Site L → ℝ) :
    unitary (Spectral.Op (SecConfig L P)) :=
  ⟨Matrix.diagonal (fun S => phaseWeight α_up α_dn f S.1), by
    constructor
    · ext S T
      simp only [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, Matrix.one_apply, Pi.star_apply,
        star_phaseWeight_mul_self]
      by_cases h : S = T <;> simp [h]
    · ext S T
      simp only [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, Matrix.one_apply, Pi.star_apply,
        phaseWeight_mul_star_self]
      by_cases h : S = T <;> simp [h]⟩

lemma adjointBy_gaugeDiag_apply (P : Finset (Mode L) → Prop) [DecidablePred P] (α_up α_dn : ℝ)
    (f : Site L → ℝ) (M : Spectral.Op (SecConfig L P)) (S T : SecConfig L P) :
    adjointBy (gaugeDiag P α_up α_dn f) M S T =
      phaseWeight α_up α_dn f S.1 * M S T * star (phaseWeight α_up α_dn f T.1) := by
  simp only [adjointBy_apply, gaugeDiag, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.star_apply]

/-- Any operator diagonal in the occupation basis is strictly invariant under `gaugeDiag`. -/
lemma adjointBy_gaugeDiag_of_diag (P : Finset (Mode L) → Prop) [DecidablePred P] (α_up α_dn : ℝ)
    (f : Site L → ℝ) {A : GraphPair.Op L}
    (hdiag : ∀ S T, S ≠ T → A (basisKet T) S = 0) :
    adjointBy (gaugeDiag P α_up α_dn f) (toMat P A) = toMat P A := by
  ext S T
  rw [adjointBy_gaugeDiag_apply, toMat_apply]
  by_cases h : S = T
  · subst h
    rw [mul_right_comm, phaseWeight_mul_star_self, one_mul]
  · have hne : S.1 ≠ T.1 := fun he => h (Subtype.ext he)
    rw [hdiag S.1 T.1 hne, mul_zero, zero_mul]

/-- The centered density interaction `H_W` is diagonal in the occupation basis and hence
strictly gauge invariant under `gaugeDiag`. -/
def densityInt (W : Matrix (Site L) (Site L) ℝ) : GraphPair.Op L :=
  ∑ i, ∑ j, ((W i j / 2 : ℝ) : ℂ) • (centeredCharge i * centeredCharge j)

lemma centeredCharge_diag (i : Site L) (S T : Finset (Mode L)) (h : S ≠ T) :
    centeredCharge i (basisKet T) S = 0 := by
  simp only [centeredCharge, LinearMap.sub_apply, LinearMap.add_apply,
    Pi.sub_apply, Pi.add_apply, one_apply_eq_self, number, mul_apply_eq_comp,
    number_apply, basisKet, h, ↓reduceIte, ite_self, add_zero, sub_zero]

lemma densityInt_diag (W : Matrix (Site L) (Site L) ℝ) (S T : Finset (Mode L)) (h : S ≠ T) :
    densityInt W (basisKet T) S = 0 := by
  simp only [densityInt, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have h1 : centeredCharge j (basisKet T) = (centeredCharge j (basisKet T) T) • basisKet T := by
    funext R
    by_cases hRT : R = T
    · subst hRT; simp [basisKet]
    · simp [basisKet, hRT, centeredCharge_diag j R T hRT]
  rw [mul_apply_eq_comp, h1, map_smul, Pi.smul_apply, smul_eq_mul,
    centeredCharge_diag i S T h, mul_zero, mul_zero]

lemma adjointBy_gaugeDiag_densityInt (P : Finset (Mode L) → Prop) [DecidablePred P]
    (α_up α_dn : ℝ) (f : Site L → ℝ) (W : Matrix (Site L) (Site L) ℝ) :
    adjointBy (gaugeDiag P α_up α_dn f) (toMat P (densityInt W)) = toMat P (densityInt W) :=
  adjointBy_gaugeDiag_of_diag P α_up α_dn f (densityInt_diag W)

/-- Exact gauge conjugation of a same-spin hopping operator `cre (i, s) * ann (j, s)`. -/
theorem adjointBy_gaugeDiag_cre_ann (P : Finset (Mode L) → Prop) [DecidablePred P]
    (α_up α_dn : ℝ) (f : Site L → ℝ) (i j : Site L) (s : Spin) :
    adjointBy (gaugeDiag P α_up α_dn f) (toMat P (cre (i, s) * ann (j, s))) =
      Complex.exp ((((if s = 0 then α_up else α_dn) * (f i - f j) : ℝ) : ℂ) * Complex.I) •
        toMat P (cre (i, s) * ann (j, s)) := by
  ext S T
  rw [adjointBy_gaugeDiag_apply, Matrix.smul_apply, smul_eq_mul, toMat_apply]
  by_cases h0 : (cre (i, s) * ann (j, s)) (basisKet T.1) S.1 = 0
  · simp [h0]
  · simp only [mul_apply_eq_comp, cre_eval, ann_eval, basisKet] at h0 ⊢
    by_cases hi : (i, s) ∈ S.1
    · simp only [hi, ↓reduceIte] at h0 ⊢
      by_cases hj : (j, s) ∈ S.1.erase (i, s)
      · simp [hj] at h0
      · simp only [hj, ↓reduceIte] at h0 ⊢
        by_cases hT : insert (j, s) (S.1.erase (i, s)) = T.1
        · have hsumS : ∑ a ∈ S.1, spinWeight α_up α_dn f a =
              spinWeight α_up α_dn f (i, s) + ∑ a ∈ S.1.erase (i, s), spinWeight α_up α_dn f a :=
            (Finset.add_sum_erase S.1 (spinWeight α_up α_dn f) hi).symm
          have hsumT : ∑ a ∈ T.1, spinWeight α_up α_dn f a =
              spinWeight α_up α_dn f (j, s) + ∑ a ∈ S.1.erase (i, s), spinWeight α_up α_dn f a := by
            rw [← hT, Finset.sum_insert hj]
          have hdiff :
              (∑ a ∈ S.1, spinWeight α_up α_dn f a) - (∑ a ∈ T.1, spinWeight α_up α_dn f a) =
              (if s = 0 then α_up else α_dn) * (f i - f j) := by
            rw [hsumS, hsumT]
            simp only [spinWeight]
            ring
          rw [mul_right_comm, phaseWeight, star_phaseWeight, ← Complex.exp_add]
          congr 1
          congr 1
          rw [← hdiff]
          push_cast
          ring
        · simp [hT] at h0
    · simp [hi] at h0

end GaugeUnitary

section SpinFlipUnitary

variable {Δ : ℕ} {L : Graph Δ}

def flipSpin (s : Spin) : Spin := if s = 0 then 1 else 0

lemma flipSpin_invol : Function.Involutive flipSpin := by
  intro s
  fin_cases s <;> decide

lemma flipSpin_zero : flipSpin 0 = 1 := rfl
lemma flipSpin_one : flipSpin 1 = 0 := rfl

def flipMode (a : Mode L) : Mode L := (a.1, flipSpin a.2)

lemma flipMode_invol : Function.Involutive (flipMode (L := L)) := by
  intro ⟨i, s⟩
  simp [flipMode, flipSpin_invol s]

lemma flipMode_inj : Function.Injective (flipMode (L := L)) :=
  flipMode_invol.injective

def flipConfig (S : Finset (Mode L)) : Finset (Mode L) := S.image flipMode

lemma mem_flipConfig {a : Mode L} {S : Finset (Mode L)} :
    a ∈ flipConfig S ↔ flipMode a ∈ S := by
  simp only [flipConfig, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rwa [flipMode_invol]
  · intro h
    exact ⟨flipMode a, h, flipMode_invol a⟩

lemma flipConfig_invol : Function.Involutive (flipConfig (L := L)) := by
  intro S
  ext a
  simp only [mem_flipConfig, flipMode_invol a]

lemma flipConfig_card (S : Finset (Mode L)) : (flipConfig S).card = S.card :=
  Finset.card_image_of_injective S flipMode_inj

lemma flipConfig_insert (a : Mode L) (S : Finset (Mode L)) :
    flipConfig (insert a S) = insert (flipMode a) (flipConfig S) :=
  Finset.image_insert flipMode a S

lemma doubles_flipConfig (S : Finset (Mode L)) : doubles (flipConfig S) = doubles S := by
  ext i
  simp only [doubles, Finset.mem_filter, Finset.mem_univ, true_and, mem_flipConfig,
    flipMode, flipSpin_zero, flipSpin_one, and_comm]

def flipSign (S : Finset (Mode L)) : ℂ := (-1 : ℂ) ^ (doubles S).card

lemma flipSign_flipConfig (S : Finset (Mode L)) : flipSign (flipConfig S) = flipSign S := by
  simp [flipSign, doubles_flipConfig]

lemma flipSign_sq (S : Finset (Mode L)) : flipSign S * flipSign S = 1 := by
  simp [flipSign, ← mul_pow]

lemma star_flipSign (S : Finset (Mode L)) : star (flipSign S) = flipSign S := by
  simp [flipSign, star_pow]

lemma doubles_insert_zero {i : Site L} {S : Finset (Mode L)} (h0 : (i, 0) ∉ S) :
    (doubles (insert (i, 0) S)).card =
      (doubles S).card + if (i, 1) ∈ S then 1 else 0 := by
  by_cases h1 : (i, 1) ∈ S
  · have hi_not : i ∉ doubles S := by simp [doubles, h0]
    have heq : doubles (insert (i, 0) S) = insert i (doubles S) := by
      ext j
      simp only [doubles, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Prod.mk.injEq]
      by_cases hj : j = i
      · subst hj; simp [h1]
      · simp [hj]
    rw [heq, Finset.card_insert_of_notMem hi_not]
    simp [h1]
  · have heq : doubles (insert (i, 0) S) = doubles S := by
      ext j
      simp only [doubles, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Prod.mk.injEq]
      by_cases hj : j = i
      · subst hj; simp [h1]
      · simp [hj]
    rw [heq]
    simp [h1]

lemma doubles_insert_one {i : Site L} {S : Finset (Mode L)} (h1 : (i, 1) ∉ S) :
    (doubles (insert (i, 1) S)).card =
      (doubles S).card + if (i, 0) ∈ S then 1 else 0 := by
  by_cases h0 : (i, 0) ∈ S
  · have hi_not : i ∉ doubles S := by simp [doubles, h1]
    have heq : doubles (insert (i, 1) S) = insert i (doubles S) := by
      ext j
      simp only [doubles, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Prod.mk.injEq]
      by_cases hj : j = i
      · subst hj; simp [h0]
      · simp [hj]
    rw [heq, Finset.card_insert_of_notMem hi_not]
    simp [h0]
  · have heq : doubles (insert (i, 1) S) = doubles S := by
      ext j
      simp only [doubles, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Prod.mk.injEq]
      by_cases hj : j = i
      · subst hj; simp [h0]
      · simp [hj]
    rw [heq]
    simp [h0]

private lemma filter_lt_zero (i : Site L) (S : Finset (Mode L)) :
    S.filter (fun b => modeKey b < modeKey (i, 0)) = S.filter (fun b => b.1 < i) := by
  ext ⟨j, s⟩
  simp only [Finset.mem_filter, modeKey, Prod.Lex.lt_iff]
  have hs0 : ¬ (s < (0 : Spin)) := by fin_cases s <;> decide
  simp [hs0]

private lemma card_filter_lt_one (i : Site L) (S : Finset (Mode L)) :
    (S.filter (fun b => modeKey b < modeKey (i, 1))).card =
      (S.filter (fun b => b.1 < i)).card + if (i, 0) ∈ S then 1 else 0 := by
  have hlt (b : Mode L) : modeKey b < modeKey (i, 1) ↔ b.1 < i ∨ b = (i, 0) := by
    rcases b with ⟨j, s⟩
    simp only [modeKey, Prod.Lex.lt_iff, Prod.mk.injEq, ofLex_toLex]
    constructor
    · rintro (h | ⟨rfl, hs⟩)
      · exact Or.inl h
      · exact Or.inr ⟨rfl, by fin_cases s <;> simp_all⟩
    · rintro (h | ⟨rfl, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨rfl, by decide⟩
  by_cases h0 : (i, 0) ∈ S
  · have hnot : (i, 0) ∉ S.filter (fun b => b.1 < i) := by simp
    have heq : S.filter (fun b => modeKey b < modeKey (i, 1)) =
        insert (i, 0) (S.filter (fun b => b.1 < i)) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_insert, hlt]
      constructor
      · rintro ⟨hb, h | rfl⟩
        · exact Or.inr ⟨hb, h⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hb, h⟩)
        · exact ⟨h0, Or.inr rfl⟩
        · exact ⟨hb, Or.inl h⟩
    rw [heq, Finset.card_insert_of_notMem hnot]
    simp [h0]
  · have heq : S.filter (fun b => modeKey b < modeKey (i, 1)) =
        S.filter (fun b => b.1 < i) := by
      ext b
      simp only [Finset.mem_filter, hlt]
      constructor
      · rintro ⟨hb, h | rfl⟩
        · exact ⟨hb, h⟩
        · exact absurd hb h0
      · rintro ⟨hb, h⟩
        exact ⟨hb, Or.inl h⟩
    rw [heq]
    simp [h0]

private lemma card_filter_fst_flipConfig (i : Site L) (S : Finset (Mode L)) :
    ((flipConfig S).filter (fun b => b.1 < i)).card =
      (S.filter (fun b => b.1 < i)).card := by
  have heq : (flipConfig S).filter (fun b => b.1 < i) =
      (S.filter (fun b => b.1 < i)).image flipMode := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_image, mem_flipConfig]
    constructor
    · rintro ⟨hb, hlt⟩
      exact ⟨flipMode b, ⟨hb, hlt⟩, flipMode_invol b⟩
    · rintro ⟨c, ⟨hc, hlt⟩, rfl⟩
      exact ⟨by rwa [flipMode_invol], hlt⟩
  rw [heq, Finset.card_image_of_injective _ flipMode_inj]

/-- Global π spin rotation (`σ_x`) on the full CAR Fock space, including the exact
double-occupancy fermion sign. -/
def spinFlipOp : GraphPair.Op L where
  toFun ψ S := flipSign S * ψ (flipConfig S)
  map_add' ψ φ := by funext S; simp [mul_add]
  map_smul' c ψ := by funext S; simp [mul_left_comm]

lemma spinFlipOp_apply (ψ : State L) (S : Finset (Mode L)) :
    spinFlipOp ψ S = flipSign S * ψ (flipConfig S) := rfl

lemma spinFlipOp_invol : (spinFlipOp (L := L)) * spinFlipOp = 1 := by
  apply LinearMap.ext
  intro ψ
  funext S
  simp only [mul_apply_eq_comp, one_apply_eq_self, spinFlipOp_apply,
    flipSign_flipConfig, flipConfig_invol S, ← mul_assoc, flipSign_sq, one_mul]

lemma spinFlipOp_adjoint (x y : State L) :
    overlap (spinFlipOp x) y = overlap x (spinFlipOp y) := by
  unfold overlap
  apply Fintype.sum_equiv ⟨flipConfig, flipConfig, flipConfig_invol, flipConfig_invol⟩
  intro S
  change star (spinFlipOp x S) * y S = star (x (flipConfig S)) * spinFlipOp y (flipConfig S)
  simp only [spinFlipOp_apply, flipConfig_invol S, flipSign_flipConfig, star_mul,
    star_flipSign]
  ring

lemma ann_spinFlipOp (i : Site L) (s : Spin) (ψ : State L) :
    ann (i, s) (spinFlipOp ψ) = spinFlipOp (ann (i, flipSpin s) ψ) := by
  funext S
  have hs : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  rcases hs with rfl | rfl
  · -- s = 0, flipSpin 0 = 1
    simp only [ann_eval, spinFlipOp_apply, flipSpin_zero, mem_flipConfig, flipMode,
      flipSpin_one]
    by_cases h0 : (i, 0) ∈ S
    · simp [h0]
    · simp only [h0, ↓reduceIte, flipConfig_insert, flipMode, flipSpin_zero]
      rw [← mul_assoc, ← mul_assoc]
      congr 1
      unfold phase flipSign
      rw [← pow_add, ← pow_add, filter_lt_zero, doubles_insert_zero h0,
        card_filter_lt_one, card_filter_fst_flipConfig]
      simp only [mem_flipConfig, flipMode, flipSpin_zero]
      congr 1
      omega
  · -- s = 1, flipSpin 1 = 0
    simp only [ann_eval, spinFlipOp_apply, flipSpin_one, mem_flipConfig, flipMode,
      flipSpin_zero]
    by_cases h1 : (i, 1) ∈ S
    · simp [h1]
    · simp only [h1, ↓reduceIte, flipConfig_insert, flipMode, flipSpin_one]
      rw [← mul_assoc, ← mul_assoc]
      congr 1
      unfold phase flipSign
      rw [← pow_add, ← pow_add, card_filter_lt_one, doubles_insert_one h1,
        filter_lt_zero, card_filter_fst_flipConfig]
      by_cases h0 : (i, 0) ∈ S
      · simp only [h0, ↓reduceIte]
        have hadd :
            (S.filter fun b => b.1 < i).card + 1 + ((doubles S).card + 1) =
            ((doubles S).card + (S.filter fun b => b.1 < i).card) + 2 := by omega
        rw [hadd, pow_add]
        norm_num
      · simp only [h0, ↓reduceIte, add_zero]
        rw [add_comm]

lemma cre_spinFlipOp (i : Site L) (s : Spin) (ψ : State L) :
    cre (i, s) (spinFlipOp ψ) = spinFlipOp (cre (i, flipSpin s) ψ) := by
  funext S
  rw [← overlap_basisKet S (cre (i, s) (spinFlipOp ψ)),
    ← overlap_basisKet S (spinFlipOp (cre (i, flipSpin s) ψ)),
    ← adj_ann, ← spinFlipOp_adjoint]
  have h1 : spinFlipOp (ann (i, s) (basisKet S)) =
      ann (i, flipSpin s) (spinFlipOp (basisKet S)) := by
    simpa only [flipSpin_invol s] using (ann_spinFlipOp i (flipSpin s) (basisKet S)).symm
  rw [h1, adj_ann, spinFlipOp_adjoint]

lemma spinFlipOp_cre_ann (i j : Site L) (s : Spin) :
    spinFlipOp * (cre (i, s) * ann (j, s)) * spinFlipOp =
      cre (i, flipSpin s) * ann (j, flipSpin s) := by
  apply LinearMap.ext
  intro ψ
  simp only [mul_apply_eq_comp]
  rw [ann_spinFlipOp, cre_spinFlipOp]
  have hsq : spinFlipOp (spinFlipOp (cre (i, flipSpin s) (ann (j, flipSpin s) ψ))) =
      cre (i, flipSpin s) (ann (j, flipSpin s) ψ) :=
    DFunLike.congr_fun spinFlipOp_invol _
  exact hsq

lemma spinFlipOp_centeredCharge (i : Site L) :
    spinFlipOp * centeredCharge i * spinFlipOp = centeredCharge i := by
  have h0 := spinFlipOp_cre_ann (L := L) i i 0
  have h1 := spinFlipOp_cre_ann (L := L) i i 1
  simp only [flipSpin_zero, flipSpin_one] at h0 h1
  calc
    spinFlipOp * centeredCharge i * spinFlipOp
        = spinFlipOp * (number (i, 0) + number (i, 1) - 1) * spinFlipOp := rfl
    _ = spinFlipOp * number (i, 0) * spinFlipOp +
          spinFlipOp * number (i, 1) * spinFlipOp -
          spinFlipOp * spinFlipOp := by
          simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one]
    _ = number (i, 1) + number (i, 0) - 1 := by
          rw [number, number, h0, h1, spinFlipOp_invol]
    _ = centeredCharge i := by
          simp only [centeredCharge, add_comm]

lemma spinFlipOp_densityInt (W : Matrix (Site L) (Site L) ℝ) :
    spinFlipOp * densityInt W * spinFlipOp = densityInt W := by
  simp only [densityInt, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  calc
    spinFlipOp * (centeredCharge i * centeredCharge j) * spinFlipOp
        = (spinFlipOp * centeredCharge i * spinFlipOp) *
            (spinFlipOp * centeredCharge j * spinFlipOp) := by
          simp only [mul_assoc]
          have h1 : spinFlipOp * (spinFlipOp * (centeredCharge j * spinFlipOp)) =
              centeredCharge j * spinFlipOp := by
            rw [← mul_assoc spinFlipOp spinFlipOp, spinFlipOp_invol, one_mul]
          rw [h1]
    _ = centeredCharge i * centeredCharge j := by
          rw [spinFlipOp_centeredCharge, spinFlipOp_centeredCharge]

/-- Sector invariance under global spin flip: holds for every fixed total particle
number `S.card = N`, grand canonical `True`, and `halfPred L half`. -/
def FlipInvariant (P : Finset (Mode L) → Prop) : Prop :=
  ∀ S, P S → P (flipConfig S)

lemma flipInvariant_halfPred (L : Graph Δ) (half : Bool) :
    FlipInvariant (halfPred L half) := by
  intro S hS
  rcases hS with h | h
  · exact Or.inl h
  · exact Or.inr (by rw [flipConfig_card]; exact h)

lemma preservesSec_spinFlipOp {P : Finset (Mode L) → Prop} (hP : FlipInvariant P) :
    PreservesSec P (spinFlipOp (L := L)) := by
  intro ψ hψ S hS
  have h1 : ψ (flipConfig S) ≠ 0 := fun h0 => hS (by simp [spinFlipOp_apply, h0])
  simpa only [flipConfig_invol S] using hP (flipConfig S) (hψ _ h1)

/-- Global π spin-flip unitary matrix on `SecConfig L P`. -/
def spinFlipU {P : Finset (Mode L) → Prop} [DecidablePred P] (hP : FlipInvariant P) :
    unitary (Spectral.Op (SecConfig L P)) :=
  ⟨toMat P spinFlipOp, by
    have hh : (toMat P spinFlipOp).IsHermitian :=
      toMat_isHermitian P spinFlipOp_adjoint
    have hsq : toMat P spinFlipOp * toMat P spinFlipOp = 1 := by
      rw [← toMat_mul (preservesSec_spinFlipOp hP), spinFlipOp_invol, toMat_one]
    constructor
    · rw [Matrix.star_eq_conjTranspose, hh.eq, hsq]
    · rw [Matrix.star_eq_conjTranspose, hh.eq, hsq]⟩

lemma adjointBy_spinFlipU_eq {P : Finset (Mode L) → Prop} [DecidablePred P]
    (hP : FlipInvariant P) {A : GraphPair.Op L} (hA : PreservesSec P A) :
    adjointBy (spinFlipU hP) (toMat P A) = toMat P (spinFlipOp * A * spinFlipOp) := by
  have hh : (toMat P spinFlipOp).IsHermitian := toMat_isHermitian P spinFlipOp_adjoint
  rw [adjointBy_apply, spinFlipU, Matrix.star_eq_conjTranspose, hh.eq,
    ← toMat_mul hA, ← toMat_mul (preservesSec_spinFlipOp hP)]

end SpinFlipUnitary

section PhysicalBondModel

variable {Δ : ℕ} {L : Graph Δ} {V E : Type} [Fintype E]

/-- Bond-summed Hermitian hopping matrix permitting arbitrary complex orbital phases `κ`
and repeated site pairs (including the `L = 2` torus). -/
def bondMat (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ) (h : E → ℝ) (t : ℝ) :
    Mat (Site L) :=
  ∑ e : E,
    ((κ e * Complex.exp (((t * h e : ℝ) : ℂ) * Complex.I)) •
        Matrix.single (σ (G.head e)) (σ (G.tail e)) (1 : ℂ) +
     (star (κ e) * Complex.exp (-(((t * h e : ℝ) : ℂ) * Complex.I))) •
        Matrix.single (σ (G.tail e)) (σ (G.head e)) (1 : ℂ))

private lemma single_one_conjTranspose (a b : Site L) :
    (Matrix.single a b (1 : ℂ))ᴴ = Matrix.single b a (1 : ℂ) := by
  ext i j
  simp only [conjTranspose_apply, Matrix.single_apply, and_comm]
  split_ifs <;> simp

lemma bondMat_isHermitian (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ) (h : E → ℝ) (t : ℝ) :
    (bondMat G σ κ h t).IsHermitian := by
  change (bondMat G σ κ h t)ᴴ = bondMat G σ κ h t
  unfold bondMat
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hneg : star (Complex.exp (-(((t * h e : ℝ) : ℂ) * Complex.I))) =
      Complex.exp (((t * h e : ℝ) : ℂ) * Complex.I) := by
    simpa [neg_mul] using star_exp_real_mul_I (-(t * h e))
  simp only [conjTranspose_add, conjTranspose_smul, star_mul, star_exp_real_mul_I, hneg,
    star_star, single_one_conjTranspose]
  rw [add_comm]
  congr 1
  · congr 1; ring
  · congr 1; ring

lemma bondMat_supported (G : Links V E) (σ : V ≃ Site L)
    (hEdge : ∀ e, σ (G.tail e) ∈ L.adj (σ (G.head e)))
    (κ : E → ℂ) (h : E → ℝ) (t : ℝ) :
    Supported (bondMat G σ κ h t) := by
  intro i j hij
  simp only [bondMat, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.single_apply]
  refine Finset.sum_eq_zero fun e _ => ?_
  have h1 : ¬ (σ (G.head e) = i ∧ σ (G.tail e) = j) := by
    rintro ⟨rfl, rfl⟩
    exact hij (hEdge e)
  have h2 : ¬ (σ (G.tail e) = i ∧ σ (G.head e) = j) := by
    rintro ⟨rfl, rfl⟩
    exact hij ((L.symm _ _).mp (hEdge e))
  simp [h1, h2]

lemma sum_single_hop (a b : Site L) (s : Spin) (c : ℂ) :
    (∑ i : Site L, ∑ j : Site L,
      (c • Matrix.single a b (1 : ℂ)) i j • (cre (i, s) * ann (j, s))) =
    c • (cre (a, s) * ann (b, s)) := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb
      simp [Ne.symm hjb]
    · intro hb; exact absurd (mem_univ b) hb
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [Ne.symm hia]
  · intro ha; exact absurd (mem_univ a) ha

/-- Exact expansion of `Reflect.phys` for bond-summed hopping matrices into bond terms. -/
theorem phys_bondMat_eq (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ)
    (W : Matrix (Site L) (Site L) ℝ) (h : E → ℝ) (α_up α_dn t : ℝ) :
    phys (bondMat G σ κ h (α_up * t)) (bondMat G σ κ h (α_dn * t)) W =
      densityInt W +
        ∑ e : E,
          ((Complex.exp (((α_up * (t * h e) : ℝ) : ℂ) * Complex.I) •
              (κ e • (cre (σ (G.head e), 0) * ann (σ (G.tail e), 0))) +
            Complex.exp (-(((α_up * (t * h e) : ℝ) : ℂ) * Complex.I)) •
              (star (κ e) • (cre (σ (G.tail e), 0) * ann (σ (G.head e), 0)))) +
           (Complex.exp (((α_dn * (t * h e) : ℝ) : ℂ) * Complex.I) •
              (κ e • (cre (σ (G.head e), 1) * ann (σ (G.tail e), 1))) +
            Complex.exp (-(((α_dn * (t * h e) : ℝ) : ℂ) * Complex.I)) •
              (star (κ e) • (cre (σ (G.tail e), 1) * ann (σ (G.head e), 1))))) := by
  have hspin (α : ℝ) (s : Spin) :
      (∑ i : Site L, ∑ j : Site L,
        bondMat G σ κ h (α * t) i j • (cre (i, s) * ann (j, s))) =
      ∑ e : E,
        (Complex.exp (((α * (t * h e) : ℝ) : ℂ) * Complex.I) •
            (κ e • (cre (σ (G.head e), s) * ann (σ (G.tail e), s))) +
          Complex.exp (-(((α * (t * h e) : ℝ) : ℂ) * Complex.I)) •
            (star (κ e) • (cre (σ (G.tail e), s) * ann (σ (G.head e), s)))) := by
    simp only [bondMat, Matrix.sum_apply, Finset.sum_smul]
    conv_lhs =>
      arg 2
      ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
    rw [sum_single_hop, sum_single_hop]
    simp only [smul_smul, mul_assoc]
    congr 2 <;> rw [mul_comm (Complex.exp _)]
  rw [phys, densityInt, add_comm]
  congr 1
  simp only [Finset.sum_add_distrib, hspin α_up 0, hspin α_dn 1]

/-- Sector predicate invariant under total particle number conservation (`cre * ann`)
and global spin flip. -/
structure SpinSector (L : Graph Δ) (P : Finset (Mode L) → Prop) : Prop where
  hop : ∀ a b, PreservesSec P (cre a * ann b)
  flip : FlipInvariant P

lemma spinSector_half (L : Graph Δ) (half : Bool) :
    SpinSector L (halfPred L half) where
  hop a b := by
    cases half
    · intro _ _ _ _; exact Or.inl rfl
    · intro ψ hψ S hS
      have hsec : Sector L.n ψ := fun R hR => (hψ R hR).resolve_left (by decide)
      exact Or.inr (sector_hop a b hsec S hS)
  flip := flipInvariant_halfPred L half

lemma spinSector_number (L : Graph Δ) (N : ℕ) :
    SpinSector L (fun S => S.card = N) where
  hop a b := fun _ hψ => sector_hop a b hψ
  flip := fun S hS => by dsimp only; rw [flipConfig_card]; exact hS

lemma preservesSec_centeredCharge {P : Finset (Mode L) → Prop}
    (hP : SpinSector L P) (i : Site L) :
    PreservesSec P (centeredCharge i) := by
  have hsub : centeredCharge i = (number (i, 0) + number (i, 1)) + (-1 : ℂ) • (1 : GraphPair.Op L) := by
    rw [centeredCharge, sub_eq_add_neg]
    congr 1
    exact (neg_one_smul ℂ (1 : GraphPair.Op L)).symm
  rw [hsub]
  exact preservesSec_add (preservesSec_add (hP.hop _ _) (hP.hop _ _))
    (preservesSec_smul (preservesSec_one P) _)

lemma preservesSec_densityInt {P : Finset (Mode L) → Prop}
    (hP : SpinSector L P) (W : Matrix (Site L) (Site L) ℝ) :
    PreservesSec P (densityInt W) :=
  preservesSec_sum fun i => preservesSec_sum fun j =>
    preservesSec_smul (preservesSec_mul (preservesSec_centeredCharge hP i)
      (preservesSec_centeredCharge hP j)) _

lemma preservesSec_phys {P : Finset (Mode L) → Prop}
    (hP : SpinSector L P) (A B : Mat (Site L)) (W : Matrix (Site L) (Site L) ℝ) :
    PreservesSec P (phys A B W) :=
  preservesSec_add
    (preservesSec_sum fun i => preservesSec_sum fun j =>
      preservesSec_add (preservesSec_smul (hP.hop _ _) _) (preservesSec_smul (hP.hop _ _) _))
    (preservesSec_densityInt hP W)

/-- Instantiate `AbstractPeierls` directly on the physical CAR Fock space in any
particle-number/spin-flip-invariant sector `P`. -/
def fockPeierls (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ)
    (W : Matrix (Site L) (Site L) ℝ) (hW : W.IsHermitian)
    (P : Finset (Mode L) → Prop) [DecidablePred P] (hP : SpinSector L P)
    (b : ℝ) (hb : 0 ≤ b) (hκ : ∀ e, ‖κ e‖ ≤ b) :
    AbstractPeierls G (SecConfig L P) b where
  H₀ := toMat P (densityInt W)
  B_up e := toMat P (κ e • (cre (σ (G.head e), 0) * ann (σ (G.tail e), 0)))
  B_dn e := toMat P (κ e • (cre (σ (G.head e), 1) * ann (σ (G.tail e), 1)))
  H₀_herm := by
    refine toMat_isHermitian P fun x y => ?_
    have h0 := phys_adjoint (Matrix.isHermitian_zero (n := Site L) (α := ℂ))
      (Matrix.isHermitian_zero (n := Site L) (α := ℂ)) hW x y
    simpa [phys, densityInt] using h0
  gaugeU α_up α_dn f := gaugeDiag P α_up α_dn (f ∘ σ.symm)
  flipU := spinFlipU hP.flip
  gauge_H₀ α_up α_dn f := adjointBy_gaugeDiag_densityInt P α_up α_dn (f ∘ σ.symm) W
  gauge_up α_up α_dn f e := by
    rw [toMat_smul, map_smul, adjointBy_gaugeDiag_cre_ann, smul_comm]
    simp [dR]
  gauge_dn α_up α_dn f e := by
    rw [toMat_smul, map_smul, adjointBy_gaugeDiag_cre_ann, smul_comm]
    simp [dR]
  flip_H₀ := by
    rw [adjointBy_spinFlipU_eq hP.flip (preservesSec_densityInt hP W), spinFlipOp_densityInt]
  flip_up e := by
    rw [toMat_smul, map_smul, adjointBy_spinFlipU_eq hP.flip (hP.hop _ _),
      spinFlipOp_cre_ann, flipSpin_zero, toMat_smul]
  flip_dn e := by
    rw [toMat_smul, map_smul, adjointBy_spinFlipU_eq hP.flip (hP.hop _ _),
      spinFlipOp_cre_ann, flipSpin_one, toMat_smul]
  pos_b := hb
  bound_up e := by
    rw [toMat_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_left (norm_toMat_cre_ann_le_one P _ _) (norm_nonneg _)).trans
      (by simpa only [mul_one] using hκ e)
  bound_dn e := by
    rw [toMat_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_left (norm_toMat_cre_ann_le_one P _ _) (norm_nonneg _)).trans
      (by simpa only [mul_one] using hκ e)

/-- Exact match between the compressed physical Hamiltonian `phys (bondMat ...) W`
and `fockPeierls.ham`. -/
theorem fockPeierls_ham_eq (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ)
    (W : Matrix (Site L) (Site L) ℝ) (hW : W.IsHermitian)
    (P : Finset (Mode L) → Prop) [DecidablePred P] (hP : SpinSector L P)
    (b : ℝ) (hb : 0 ≤ b) (hκ : ∀ e, ‖κ e‖ ≤ b)
    (h : E → ℝ) (α_up α_dn t : ℝ) :
    (fockPeierls G σ κ W hW P hP b hb hκ).ham α_up α_dn (t • h) =
      toMat P (phys (bondMat G σ κ h (α_up * t)) (bondMat G σ κ h (α_dn * t)) W) := by
  rw [phys_bondMat_eq, toMat_add, toMat_sum]
  unfold AbstractPeierls.ham
  dsimp only [fockPeierls]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  have hup_adj :
      (toMat P (κ e • (cre (σ (G.head e), 0) * ann (σ (G.tail e), 0))))ᴴ =
        toMat P (star (κ e) • (cre (σ (G.tail e), 0) * ann (σ (G.head e), 0))) := by
    rw [toMat_smul, toMat_smul, conjTranspose_smul, toMat_conjTranspose_cre_ann]
  have hdn_adj :
      (toMat P (κ e • (cre (σ (G.head e), 1) * ann (σ (G.tail e), 1))))ᴴ =
        toMat P (star (κ e) • (cre (σ (G.tail e), 1) * ann (σ (G.head e), 1))) := by
    rw [toMat_smul, toMat_smul, conjTranspose_smul, toMat_conjTranspose_cre_ann]
  simp only [bondTerm]
  rw [hup_adj, hdn_adj]
  simp only [toMat_add, toMat_smul, Pi.smul_apply, smul_eq_mul]

/-- Exact equality between `fockPeierls.spinZ` and `Partition.thermalZ` for the
physical CAR spin-twisted Hamiltonian (`-t/2, t/2`). -/
theorem fockPeierls_spinZ_eq (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ)
    (W : Matrix (Site L) (Site L) ℝ) (hW : W.IsHermitian)
    (half : Bool) (b : ℝ) (hb : 0 ≤ b) (hκ : ∀ e, ‖κ e‖ ≤ b)
    (β : ℝ) (h : E → ℝ) (t : ℝ) :
    (fockPeierls G σ κ W hW (halfPred L half) (spinSector_half L half) b hb hκ).spinZ β h t =
      thermalZ half β (phys (bondMat G σ κ h (-t / 2)) (bondMat G σ κ h (t / 2)) W) := by
  have heq :
      (fun s : ℝ => (fockPeierls G σ κ W hW (halfPred L half) (spinSector_half L half)
        b hb hκ).K_spin β (s • h)) =
      (fun s : ℝ => (-β : ℝ) • toMat (halfPred L half)
        (phys (bondMat G σ κ h (-s / 2)) (bondMat G σ κ h (s / 2)) W)) := by
    funext s
    rw [AbstractPeierls.K_spin, AbstractPeierls.K_gen, fockPeierls_ham_eq]
    have h1 : (-1 / 2 : ℝ) * s = -s / 2 := by ring
    have h2 : (1 / 2 : ℝ) * s = s / 2 := by ring
    rw [h1, h2]
  rw [AbstractPeierls.spinZ, heq]
  exact part_eq_thermalZ half β
    (fun s => preservesSec_phys (spinSector_half L half) _ _ W) t

/-- Exact equality between `fockPeierls.chargeZ` and `Partition.thermalZ` for the
physical CAR charge-twisted Hamiltonian (`t, t`). -/
theorem fockPeierls_chargeZ_eq (G : Links V E) (σ : V ≃ Site L) (κ : E → ℂ)
    (W : Matrix (Site L) (Site L) ℝ) (hW : W.IsHermitian)
    (half : Bool) (b : ℝ) (hb : 0 ≤ b) (hκ : ∀ e, ‖κ e‖ ≤ b)
    (β : ℝ) (h : E → ℝ) (t : ℝ) :
    (fockPeierls G σ κ W hW (halfPred L half) (spinSector_half L half) b hb hκ).chargeZ β h t =
      thermalZ half β (phys (bondMat G σ κ h t) (bondMat G σ κ h t) W) := by
  have heq :
      (fun s : ℝ => (fockPeierls G σ κ W hW (halfPred L half) (spinSector_half L half)
        b hb hκ).K_charge β (s • h)) =
      (fun s : ℝ => (-β : ℝ) • toMat (halfPred L half)
        (phys (bondMat G σ κ h s) (bondMat G σ κ h s) W)) := by
    funext s
    rw [AbstractPeierls.K_charge, AbstractPeierls.K_gen, fockPeierls_ham_eq, one_mul]
  rw [AbstractPeierls.chargeZ, heq]
  exact part_eq_thermalZ half β
    (fun s => preservesSec_phys (spinSector_half L half) _ _ W) t

/-- Finite-volume reflection partition comparison for the bond-summed physical CAR
Hamiltonian (`Reflect.partition_spinful`), valid for arbitrary complex orbital phases `κ`,
arbitrary PSD density interaction `W`, repeated bonds (including `L = 2`), and arbitrary
real link profiles `h`. -/
theorem fockPeierls_reflected (G : Links V E) (σ : V ≃ Site L)
    (hEdge : ∀ e, σ (G.tail e) ∈ L.adj (σ (G.head e)))
    (hbip : L.Bipartite) (κ : E → ℂ)
    (W : Matrix (Site L) (Site L) ℝ) (hW : W.PosSemidef)
    (half : Bool) (b : ℝ) (hb : 0 ≤ b) (hκ : ∀ e, ‖κ e‖ ≤ b)
    {β : ℝ} (hβ : 0 ≤ β) (h : E → ℝ) (t : ℝ) :
    let P := fockPeierls G σ κ W hW.isHermitian (halfPred L half) (spinSector_half L half) b hb hκ
    P.spinZ β h (-2 * t) ^ 2 ≤ P.chargeZ β h t * P.chargeZ β h (-t) := by
  intro P
  rw [fockPeierls_spinZ_eq, fockPeierls_chargeZ_eq, fockPeierls_chargeZ_eq,
    show -(-2 * t) / 2 = t by ring, show -2 * t / 2 = -t by ring]
  exact partition_spinful hbip
    (bondMat_isHermitian G σ κ h t) (bondMat_isHermitian G σ κ h (-t))
    (bondMat_supported G σ hEdge κ h t) (bondMat_supported G σ hEdge κ h (-t))
    hW half hβ

/-- Unconditional half-filled charge-vs-spin curvature bound `rc ≤ 4 * rs` on the
physical CAR Hubbard model, for every real link profile `h` and arbitrary complex
orbital phases `κ`. -/
theorem fockPeierls_charge_le_four_spin (G : Links V E) (σ : V ≃ Site L)
    (hEdge : ∀ e, σ (G.tail e) ∈ L.adj (σ (G.head e)))
    (hbip : L.Bipartite) (κ : E → ℂ)
    (W : Matrix (Site L) (Site L) ℝ) (hW : W.PosSemidef)
    (half : Bool) (b : ℝ) (hb : 0 ≤ b) (hκ : ∀ e, ‖κ e‖ ≤ b)
    {β : ℝ} (hβ : 0 < β) (h : E → ℝ) :
    let P := fockPeierls G σ κ W hW.isHermitian (halfPred L half) (spinSector_half L half) b hb hκ
    P.chargeCurvVal β h ≤ 4 * (diagR (P.spinForm hβ.le) (ofReal h) / β) := by
  intro P
  exact charge_spin_of_compare hβ
    (P.chargeZ_pos β h) (P.spinZ_pos β h)
    (P.chargeZ_zero_eq_spinZ_zero β h)
    (fockPeierls_reflected G σ hEdge hbip κ W hW half b hb hκ hβ.le h)
    (P.charge_curvature β h)
    (P.spin_curvature hβ.le h)

end PhysicalBondModel

#print axioms toMat_thermal
#print axioms part_eq_thermalZ
#print axioms norm_toMat_cre_ann_le_one
#print axioms adjointBy_gaugeDiag_cre_ann
#print axioms spinFlipOp_cre_ann
#print axioms fockPeierls_spinZ_eq
#print axioms fockPeierls_chargeZ_eq
#print axioms fockPeierls_reflected
#print axioms fockPeierls_charge_le_four_spin

end Hubbard.Ward.SpinResponse
