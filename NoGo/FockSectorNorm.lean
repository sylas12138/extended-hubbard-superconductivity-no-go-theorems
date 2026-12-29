module

public import NoGo.FockSectorExp
public import NoGo.Original.Cost

@[expose] public section
noncomputable section

/-!
# Operator norm bounds, Hermiticity, and unitary covariance on Fock sectors

Links the L2 operator norm on `Matrix (SubConfig L P) (SubConfig L P) ℂ`
(under `Matrix.Norms.L2Operator`) to the quadratic action of `Op L` on
`InSubspace P`, transfers `overlap`/`dotR` adjoints and Hermiticity to
`Matrix.IsHermitian`, and restricts sector-preserving `IsUnitary` operators to
`unitary (Matrix (SubConfig L P) (SubConfig L P) ℂ)` with full covariance of
operators, norms, Hermiticity, exponentials, and partition functions.
-/

namespace Hubbard.GraphPair.Reflect
open Matrix SpinBasis Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {Δ : ℕ} {L : Graph Δ}

lemma basisKet_eq_basisVector (S : Finset (Mode L)) :
    basisKet S = basisVector S := by
  funext R
  simp [basisKet, basisVector, eq_comm]

section NormBounds

variable {P : Finset (Mode L) → Prop}

lemma euclidean_norm_sq [DecidablePred P] (u : EuclideanSpace ℂ (SubConfig L P)) :
    ‖u‖ ^ 2 = dotR (embed P (WithLp.ofLp u)) (embed P (WithLp.ofLp u)) := by
  rw [EuclideanSpace.norm_sq_eq, dotR_embed]

lemma norm_toEuclideanCLM_restrict_sq_le [DecidablePred P] (A : Op L)
    (u : EuclideanSpace ℂ (SubConfig L P)) :
    ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (restrict P A)) u‖ ^ 2 ≤
      dotR (A (embed P (WithLp.ofLp u))) (A (embed P (WithLp.ofLp u))) := by
  rw [EuclideanSpace.norm_sq_eq]
  simpa only [Matrix.ofLp_toEuclideanCLM, restrict_mulVec] using
    dotR_project_le (P := P) (A (embed P (WithLp.ofLp u)))

lemma norm_toEuclideanCLM_restrict_sq_eq [DecidablePred P] {A : Op L}
    (hA : Preserves P A) (u : EuclideanSpace ℂ (SubConfig L P)) :
    ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (restrict P A)) u‖ ^ 2 =
      dotR (A (embed P (WithLp.ofLp u))) (A (embed P (WithLp.ofLp u))) := by
  rw [EuclideanSpace.norm_sq_eq]
  simpa only [Matrix.ofLp_toEuclideanCLM, restrict_mulVec] using
    dotR_project_eq (P := P) (hA _ (embed_inSubspace _))

/-- L2 operator norm bound on the restricted matrix from the restricted action
quadratic bound on `InSubspace P`. Does not require `Preserves P A`. -/
theorem norm_restrict_le_of_action [DecidablePred P] {A : Op L} {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ ψ : State L, InSubspace P ψ → dotR (A ψ) (A ψ) ≤ C ^ 2 * dotR ψ ψ) :
    ‖restrict P A‖ ≤ C := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp ?_
  rw [mul_pow, euclidean_norm_sq u]
  exact (norm_toEuclideanCLM_restrict_sq_le A u).trans (hA _ (embed_inSubspace _))

/-- L2 operator norm bound on any sector restriction from a full-space action bound. -/
theorem norm_restrict_le_of_full_action [DecidablePred P] {A : Op L} {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ ψ : State L, dotR (A ψ) (A ψ) ≤ C ^ 2 * dotR ψ ψ) :
    ‖restrict P A‖ ≤ C :=
  norm_restrict_le_of_action hC fun ψ _ => hA ψ

/-- Any `Contract` operator restricts to a contraction in L2 operator norm on every sector. -/
theorem norm_restrict_le_one_of_contract [DecidablePred P] {A : Op L} (hA : Contract A) :
    ‖restrict P A‖ ≤ 1 :=
  norm_restrict_le_of_full_action zero_le_one fun ψ => by
    simpa only [one_pow, one_mul] using hA ψ

/-- Action quadratic bound on `InSubspace P` from the L2 operator norm of a
sector-preserving operator. -/
theorem action_le_norm_restrict [DecidablePred P] {A : Op L} (hA : Preserves P A)
    {ψ : State L} (hψ : InSubspace P ψ) :
    dotR (A ψ) (A ψ) ≤ ‖restrict P A‖ ^ 2 * dotR ψ ψ := by
  let u : EuclideanSpace ℂ (SubConfig L P) := WithLp.toLp 2 (project P ψ)
  have hu : embed P (WithLp.ofLp u) = ψ := embed_project_of_inSubspace hψ
  have h1 := norm_toEuclideanCLM_restrict_sq_eq hA u
  rw [hu] at h1
  rw [← h1]
  have h2 := (Matrix.toEuclideanCLM (𝕜 := ℂ) (restrict P A)).le_opNorm u
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [mul_pow, ← Matrix.cstar_norm_def, euclidean_norm_sq u, hu] at h3
  exact h3

/-- Exact characterization of `‖restrict P A‖ ≤ C` via restricted action for
sector-preserving operators. -/
theorem norm_restrict_le_iff [DecidablePred P] {A : Op L} (hA : Preserves P A)
    {C : ℝ} (hC : 0 ≤ C) :
    ‖restrict P A‖ ≤ C ↔
      ∀ ψ : State L, InSubspace P ψ → dotR (A ψ) (A ψ) ≤ C ^ 2 * dotR ψ ψ := by
  constructor
  · intro h ψ hψ
    refine (action_le_norm_restrict hA hψ).trans ?_
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) h 2) (dot_nonneg ψ)
  · exact norm_restrict_le_of_action hC

/-- Restriction to a smaller configuration predicate cannot increase the L2 operator norm.
No sector-preservation hypothesis on `A` is needed. -/
theorem norm_restrict_le_mono {P Q : Finset (Mode L) → Prop}
    [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ S, P S → Q S) (A : Op L) :
    ‖restrict P A‖ ≤ ‖restrict Q A‖ := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  let v : SubConfig L Q → ℂ := fun S =>
    if hP : P S.1 then WithLp.ofLp u ⟨S.1, hP⟩ else 0
  let vE : EuclideanSpace ℂ (SubConfig L Q) := WithLp.toLp 2 v
  have hembed : embed Q v = embed P (WithLp.ofLp u) := by
    funext S
    by_cases hP : P S
    · simp [embed_apply, v, hP, hPQ S hP]
    · by_cases hQ : Q S <;> simp [embed_apply, v, hP, hQ]
  have hnorm_v : ‖vE‖ = ‖u‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [euclidean_norm_sq, euclidean_norm_sq]
    change dotR (embed Q v) (embed Q v) = _
    rw [hembed]
  have hle_sq :
      ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (restrict P A)) u‖ ^ 2 ≤
        ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (restrict Q A)) vE‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Matrix.ofLp_toEuclideanCLM, restrict_mulVec, project_apply]
    change (∑ S : SubConfig L P, ‖A (embed P (WithLp.ofLp u)) S.1‖ ^ 2) ≤
      ∑ S : SubConfig L Q, ‖A (embed Q v) S.1‖ ^ 2
    rw [hembed,
      sum_ite_subconfig (P := P) (fun S => ‖A (embed P (WithLp.ofLp u)) S‖ ^ 2),
      sum_ite_subconfig (P := Q) (fun S => ‖A (embed P (WithLp.ofLp u)) S‖ ^ 2)]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hP : P S
    · simp [hP, hPQ S hP]
    · by_cases hQ : Q S <;> simp [hP, hQ, sq_nonneg]
  have hle : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (restrict P A)) u‖ ≤
      ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (restrict Q A)) vE‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle_sq
  have hQ : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (restrict Q A)) vE‖ ≤ ‖restrict Q A‖ * ‖vE‖ := by
    rw [Matrix.cstar_norm_def]
    exact (Matrix.toEuclideanCLM (𝕜 := ℂ) (restrict Q A)).le_opNorm vE
  rw [hnorm_v] at hQ
  exact hle.trans hQ

/-- Restriction to any sector cannot increase operator norm relative to the full Fock space. -/
theorem norm_restrict_le_full [DecidablePred P] (A : Op L) :
    ‖restrict P A‖ ≤ ‖restrictSector none A‖ :=
  norm_restrict_le_mono (fun _ _ => trivial) A

theorem norm_restrictSector_le_full (sec : Option ℕ) (A : Op L) :
    ‖restrictSector sec A‖ ≤ ‖restrictSector none A‖ :=
  norm_restrict_le_full A

lemma norm_restrict_ann [DecidablePred P] (a : Mode L) :
    ‖restrict P (ann a)‖ ≤ 1 :=
  norm_restrict_le_one_of_contract (ann_contract a)

lemma norm_restrict_cre [DecidablePred P] (a : Mode L) :
    ‖restrict P (cre a)‖ ≤ 1 :=
  norm_restrict_le_one_of_contract (cre_contract a)

lemma norm_restrict_cre_ann [DecidablePred P] (a b : Mode L) :
    ‖restrict P (cre a * ann b)‖ ≤ 1 :=
  norm_restrict_le_one_of_contract ((cre_contract a).mul (ann_contract b))

lemma norm_restrict_number [DecidablePred P] (a : Mode L) :
    ‖restrict P (number a)‖ ≤ 1 :=
  norm_restrict_cre_ann a a

lemma centeredCharge_apply (i : Site L) (ψ : State L) (S : Finset (Mode L)) :
    centeredCharge i ψ S =
      ((if (i, 0) ∈ S then (1 : ℂ) else 0) + (if (i, 1) ∈ S then (1 : ℂ) else 0) - 1) * ψ S := by
  simp only [centeredCharge, LinearMap.sub_apply, LinearMap.add_apply, one_apply_eq_self,
    Pi.sub_apply, Pi.add_apply, number_diag]
  by_cases h0 : (i, 0) ∈ S <;> by_cases h1 : (i, 1) ∈ S <;> simp [h0, h1] <;> ring

lemma centeredCharge_contract (i : Site L) : Contract (centeredCharge i) := by
  intro ψ
  rw [dotR_eq_sum, dotR_eq_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [centeredCharge_apply, norm_mul, mul_pow]
  have h1 : ‖(if (i, 0) ∈ S then (1 : ℂ) else 0) +
      (if (i, 1) ∈ S then (1 : ℂ) else 0) - 1‖ ^ 2 ≤ 1 := by
    by_cases h0 : (i, 0) ∈ S <;> by_cases h1 : (i, 1) ∈ S <;> simp [h0, h1]
  nlinarith [sq_nonneg ‖ψ S‖]

lemma norm_restrict_centeredCharge [DecidablePred P] (i : Site L) :
    ‖restrict P (centeredCharge i)‖ ≤ 1 :=
  norm_restrict_le_one_of_contract (centeredCharge_contract i)

end NormBounds

section Hermiticity

variable {P : Finset (Mode L) → Prop}

/-- Adjoint transfer from `overlap` on `InSubspace P` to matrix conjugate transpose. -/
theorem restrict_conjTranspose_of_adjoint {A B : Op L}
    (h : ∀ x y, InSubspace P x → InSubspace P y → overlap (A x) y = overlap x (B y)) :
    (restrict P A)ᴴ = restrict P B := by
  ext S T
  rw [Matrix.conjTranspose_apply, restrict_eq_overlap, restrict_eq_overlap, ov_flip]
  exact h (basisKet S.1) (basisKet T.1) (inSubspace_basisKet S.2) (inSubspace_basisKet T.2)

theorem restrict_conjTranspose_of_full_adjoint {A B : Op L}
    (h : ∀ x y, overlap (A x) y = overlap x (B y)) :
    (restrict P A)ᴴ = restrict P B :=
  restrict_conjTranspose_of_adjoint fun x y _ _ => h x y

/-- Hermiticity transfer from `overlap`-symmetry on `InSubspace P`. -/
theorem restrict_isHermitian_of_overlap {A : Op L}
    (h : ∀ x y, InSubspace P x → InSubspace P y → overlap (A x) y = overlap x (A y)) :
    (restrict P A).IsHermitian :=
  restrict_conjTranspose_of_adjoint h

theorem restrict_isHermitian_of_full_overlap {A : Op L}
    (h : ∀ x y, overlap (A x) y = overlap x (A y)) :
    (restrict P A).IsHermitian :=
  restrict_isHermitian_of_overlap fun x y _ _ => h x y

/-- Because `A` is `ℂ`-linear and `InSubspace P` is closed under `I • ·`,
real `dotR`-symmetry on `InSubspace P` implies complex `overlap`-self-adjointness. -/
theorem overlap_adjoint_of_dotR_symm {A : Op L}
    (h : ∀ x y, InSubspace P x → InSubspace P y → dotR x (A y) = dotR y (A x))
    {x y : State L} (hx : InSubspace P x) (hy : InSubspace P y) :
    overlap (A x) y = overlap x (A y) := by
  apply Complex.ext
  · change dotR (A x) y = dotR x (A y)
    rw [dotR_comm (A x) y, h x y hx hy]
  · have hi := h x (Complex.I • y) hx (inSubspace_smul hy Complex.I)
    have hl : dotR x (A (Complex.I • y)) = -(overlap x (A y)).im := by
      rw [map_smul, dotR, ov_smul]
      simp [Complex.mul_re]
    have hr : dotR (Complex.I • y) (A x) = -(overlap (A x) y).im := by
      rw [dotR, ov_smul_left, ← ov_flip (A x) y]
      simp [Complex.star_def, Complex.mul_re]
    linarith only [hi, hl, hr]

/-- Hermiticity transfer directly from `dotR`-symmetry (matching `phys_symm` and `thermal_symm`). -/
theorem restrict_isHermitian_of_dotR {A : Op L}
    (h : ∀ x y, InSubspace P x → InSubspace P y → dotR x (A y) = dotR y (A x)) :
    (restrict P A).IsHermitian :=
  restrict_isHermitian_of_overlap fun _ _ hx hy => overlap_adjoint_of_dotR_symm h hx hy

theorem restrict_isHermitian_of_full_dotR {A : Op L}
    (h : ∀ x y, dotR x (A y) = dotR y (A x)) :
    (restrict P A).IsHermitian :=
  restrict_isHermitian_of_dotR fun x y _ _ => h x y

lemma restrict_cre_conjTranspose (a : Mode L) :
    (restrict P (cre a))ᴴ = restrict P (ann a) :=
  restrict_conjTranspose_of_full_adjoint (adj_cre a)

lemma restrict_ann_conjTranspose (a : Mode L) :
    (restrict P (ann a))ᴴ = restrict P (cre a) :=
  restrict_conjTranspose_of_full_adjoint (adj_ann a)

lemma restrict_cre_ann_conjTranspose (a b : Mode L) :
    (restrict P (cre a * ann b))ᴴ = restrict P (cre b * ann a) :=
  restrict_conjTranspose_of_full_adjoint fun x y => by
    simp only [mul_apply_eq_comp, adj_cre, adj_ann]

lemma restrict_number_isHermitian (a : Mode L) :
    (restrict P (number a)).IsHermitian :=
  restrict_isHermitian_of_full_overlap (adj_number a)

lemma restrict_centeredCharge_isHermitian (i : Site L) :
    (restrict P (centeredCharge i)).IsHermitian :=
  restrict_isHermitian_of_full_overlap (charge_adjoint i)

theorem restrict_phys_isHermitian {Ph Mh : Mat (Site L)} {W : Matrix (Site L) (Site L) ℝ}
    (hp : Ph.IsHermitian) (hm : Mh.IsHermitian) (hw : W.IsHermitian) :
    (restrict P (phys Ph Mh W)).IsHermitian :=
  restrict_isHermitian_of_full_overlap (phys_adjoint hp hm hw)

lemma isHermitian_real_smul {ι : Type*}
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (r : ℝ) :
    (r • M).IsHermitian := by
  change (r • M)ᴴ = r • M
  rw [← Complex.coe_smul, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hM.eq]

theorem restrict_phys_boltzmann_isHermitian (β : ℝ)
    {Ph Mh : Mat (Site L)} {W : Matrix (Site L) (Site L) ℝ}
    (hp : Ph.IsHermitian) (hm : Mh.IsHermitian) (hw : W.IsHermitian) :
    ((-β : ℝ) • restrict P (phys Ph Mh W)).IsHermitian :=
  isHermitian_real_smul (restrict_phys_isHermitian hp hm hw) (-β)

end Hermiticity

section UnitaryCovariance

variable {P : Finset (Mode L) → Prop}

lemma restrict_unitary_mul_self [DecidablePred P] {U : Op L}
    (hU : IsUnitary U) (hP : Preserves P U) :
    (restrict P U)ᴴ * restrict P U = 1 := by
  ext S T
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, restrict_apply]
  rw [sum_ite_subconfig (P := P) (fun R => star (U (basisKet S.1) R) * U (basisKet T.1) R)]
  have hdrop :
      (∑ R : Finset (Mode L),
        if P R then star (U (basisKet S.1) R) * U (basisKet T.1) R else 0) =
      overlap (U (basisKet S.1)) (U (basisKet T.1)) := by
    rw [overlap]
    refine Fintype.sum_congr _ _ fun R => ?_
    by_cases hR : P R
    · simp [hR]
    · simp [hR, preserves_offdiag hP S.2 hR]
  rw [hdrop, hU, overlap_basisKet_basisKet]
  by_cases h : S = T
  · subst h; simp
  · have hne : S.1 ≠ T.1 := fun he => h (Subtype.ext he)
    simp [h, hne]

lemma restrict_unitary_self_mul [DecidablePred P] {U : Op L}
    (hU : IsUnitary U) (hP : Preserves P U) :
    restrict P U * (restrict P U)ᴴ = 1 :=
  mul_eq_one_comm.mp (restrict_unitary_mul_self hU hP)

/-- A sector-preserving `IsUnitary` operator restricts to an element of
`Matrix.unitaryGroup (SubConfig L P) ℂ = unitary (Ward.Spectral.Op (SubConfig L P))`. -/
theorem restrict_unitary_mem [DecidablePred P] {U : Op L}
    (hU : IsUnitary U) (hP : Preserves P U) :
    restrict P U ∈ Matrix.unitaryGroup (SubConfig L P) ℂ :=
  ⟨restrict_unitary_mul_self hU hP, restrict_unitary_self_mul hU hP⟩

/-- Bundled unitary matrix of a sector-preserving Fock unitary `U`. -/
def restrictUnitary [DecidablePred P] {U : Op L}
    (hU : IsUnitary U) (hP : Preserves P U) :
    unitary (Matrix (SubConfig L P) (SubConfig L P) ℂ) :=
  ⟨restrict P U, restrict_unitary_mem hU hP⟩

lemma restrictUnitary_coe [DecidablePred P] {U : Op L}
    (hU : IsUnitary U) (hP : Preserves P U) :
    ((restrictUnitary hU hP : unitary (Matrix (SubConfig L P) (SubConfig L P) ℂ)) :
      Matrix (SubConfig L P) (SubConfig L P) ℂ) = restrict P U := rfl

/-- A sector-preserving Fock unitary maps `InSubspace P` surjectively onto itself. -/
theorem isUnitary_preserves_surj [DecidablePred P] {U : Op L}
    (hU : IsUnitary U) (hP : Preserves P U) {ψ : State L} (hψ : InSubspace P ψ) :
    ∃ φ : State L, InSubspace P φ ∧ U φ = ψ := by
  let u := restrict P U
  let v := uᴴ *ᵥ project P ψ
  refine ⟨embed P v, embed_inSubspace v, ?_⟩
  rw [← embed_restrict_mulVec hP v]
  change embed P (u *ᵥ (uᴴ *ᵥ project P ψ)) = ψ
  rw [Matrix.mulVec_mulVec, restrict_unitary_self_mul hU hP, Matrix.one_mulVec,
    embed_project_of_inSubspace hψ]

/-- If `A * U = U * B` with `U` unitary and `U, B` preserving `P`, then `A` also preserves `P`. -/
theorem preserves_of_unitary_covariant [DecidablePred P] {U : Op L}
    (hU : IsUnitary U) (hP : Preserves P U) {A B : Op L}
    (hB : Preserves P B) (hEq : A * U = U * B) : Preserves P A := by
  intro ψ hψ
  obtain ⟨φ, hφ, rfl⟩ := isUnitary_preserves_surj hU hP hψ
  have hact : A (U φ) = U (B φ) := DFunLike.congr_fun hEq φ
  rw [hact]
  exact hP (B φ) (hB φ hφ)

/-- Unitary covariance of sector restriction in `Ward.Spectral.adjointBy` form. -/
theorem restrict_unitary_covariant [DecidablePred P] {U : Op L}
    (hU : IsUnitary U) (hP : Preserves P U) {A B : Op L}
    (hB : Preserves P B) (hEq : A * U = U * B) :
    restrict P A =
      Hubbard.Ward.Spectral.adjointBy (restrictUnitary hU hP) (restrict P B) := by
  have hmul : restrict P A * restrict P U = restrict P U * restrict P B := by
    rw [← restrict_mul hP, hEq, restrict_mul hB]
  rw [Hubbard.Ward.Spectral.adjointBy, Unitary.conjStarAlgAut_apply]
  change restrict P A = restrict P U * restrict P B * (restrict P U)ᴴ
  rw [← hmul, Matrix.mul_assoc, restrict_unitary_self_mul hU hP, Matrix.mul_one]

/-- Pointwise-action form of unitary covariance: `∀ ψ, A (U ψ) = U (B ψ)`. -/
theorem restrict_unitary_covariant_apply [DecidablePred P] {U : Op L}
    (hU : IsUnitary U) (hP : Preserves P U) {A B : Op L}
    (hB : Preserves P B) (hEq : ∀ ψ, A (U ψ) = U (B ψ)) :
    restrict P A =
      Hubbard.Ward.Spectral.adjointBy (restrictUnitary hU hP) (restrict P B) :=
  restrict_unitary_covariant hU hP hB (LinearMap.ext hEq)

lemma norm_unitary_le_one {ι : Type} [Fintype ι] [DecidableEq ι]
    (u : unitary (Matrix ι ι ℂ)) : ‖(u : Matrix ι ι ℂ)‖ ≤ 1 := by
  have h1 : ‖(u : Matrix ι ι ℂ)ᴴ * (u : Matrix ι ι ℂ)‖ ≤ 1 := by
    rw [show (u : Matrix ι ι ℂ)ᴴ * (u : Matrix ι ι ℂ) = 1 from u.property.1]
    by_cases hne : Nonempty ι
    · rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      simp
    · have hz : (1 : Matrix ι ι ℂ) = 0 := by
        ext i j
        exact absurd ⟨i⟩ hne
      rw [hz, norm_zero]
      exact zero_le_one
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at h1
  nlinarith [norm_nonneg (u : Matrix ι ι ℂ)]

lemma norm_adjointBy {ι : Type} [Fintype ι] [DecidableEq ι]
    (u : unitary (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ) :
    ‖Hubbard.Ward.Spectral.adjointBy u X‖ = ‖X‖ := by
  have hub : ∀ (v : unitary (Matrix ι ι ℂ)) (Y : Matrix ι ι ℂ),
      ‖Hubbard.Ward.Spectral.adjointBy v Y‖ ≤ ‖Y‖ := by
    intro v Y
    rw [Hubbard.Ward.Spectral.adjointBy, Unitary.conjStarAlgAut_apply]
    have hv := norm_unitary_le_one v
    have hvs : ‖star (v : Matrix ι ι ℂ)‖ ≤ 1 := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose] using hv
    calc
      ‖(v : Matrix ι ι ℂ) * Y * star (v : Matrix ι ι ℂ)‖
        ≤ ‖(v : Matrix ι ι ℂ) * Y‖ * ‖star (v : Matrix ι ι ℂ)‖ := norm_mul_le _ _
      _ ≤ (‖(v : Matrix ι ι ℂ)‖ * ‖Y‖) * ‖star (v : Matrix ι ι ℂ)‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖Y‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hv (norm_nonneg _)) hvs
            (norm_nonneg _) (by positivity)
      _ = ‖Y‖ := by ring
  refine le_antisymm (hub u X) ?_
  have hinv : Hubbard.Ward.Spectral.adjointBy (star u)
      (Hubbard.Ward.Spectral.adjointBy u X) = X := by
    change star (u : Matrix ι ι ℂ) * ((u : Matrix ι ι ℂ) * X * star (u : Matrix ι ι ℂ)) *
        star (star (u : Matrix ι ι ℂ)) = X
    rw [star_star]
    have h1 : star (u : Matrix ι ι ℂ) * (u : Matrix ι ι ℂ) = 1 := u.property.1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul,
      Matrix.mul_assoc, h1, Matrix.mul_one]
  simpa only [hinv] using hub (star u) (Hubbard.Ward.Spectral.adjointBy u X)

/-- Unitary covariance preserves the restricted L2 operator norm. -/
theorem norm_restrict_unitary_invariant [DecidablePred P] {U : Op L}
    (hU : IsUnitary U) (hP : Preserves P U) {A B : Op L}
    (hB : Preserves P B) (hEq : A * U = U * B) :
    ‖restrict P A‖ = ‖restrict P B‖ := by
  rw [restrict_unitary_covariant hU hP hB hEq, norm_adjointBy]

/-- Unitary covariance preserves Hermiticity of the restricted operator. -/
theorem isHermitian_restrict_unitary_iff [DecidablePred P] {U : Op L}
    (hU : IsUnitary U) (hP : Preserves P U) {A B : Op L}
    (hB : Preserves P B) (hEq : A * U = U * B) :
    (restrict P A).IsHermitian ↔ (restrict P B).IsHermitian := by
  rw [restrict_unitary_covariant hU hP hB hEq]
  let u := restrict P U
  have hu1 : uᴴ * u = 1 := restrict_unitary_mul_self hU hP
  have hu2 : u * uᴴ = 1 := restrict_unitary_self_mul hU hP
  change (u * restrict P B * uᴴ).IsHermitian ↔ (restrict P B).IsHermitian
  have hstar : (u * restrict P B * uᴴ)ᴴ = u * (restrict P B)ᴴ * uᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  constructor
  · intro h
    change (restrict P B)ᴴ = restrict P B
    have h' : u * (restrict P B)ᴴ * uᴴ = u * restrict P B * uᴴ := hstar.symm.trans h.eq
    calc
      (restrict P B)ᴴ = uᴴ * (u * (restrict P B)ᴴ * uᴴ) * u := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu1, Matrix.one_mul,
          Matrix.mul_assoc, hu1, Matrix.mul_one]
      _ = uᴴ * (u * restrict P B * uᴴ) * u := by rw [h']
      _ = restrict P B := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu1, Matrix.one_mul,
          Matrix.mul_assoc, hu1, Matrix.mul_one]
  · intro h
    change (u * restrict P B * uᴴ)ᴴ = u * restrict P B * uᴴ
    rw [hstar, h.eq]

/-- Unitary covariance of the restricted matrix exponential. -/
theorem restrict_exp_unitary_covariant [DecidablePred P] {U : Op L}
    (hU : IsUnitary U) (hP : Preserves P U) {A B : Op L}
    (hB : Preserves P B) (hEq : A * U = U * B) (c : ℝ) :
    NormedSpace.exp (c • restrict P A) =
      Hubbard.Ward.Spectral.adjointBy (restrictUnitary hU hP)
        (NormedSpace.exp (c • restrict P B)) := by
  rw [restrict_unitary_covariant hU hP hB hEq, ← Complex.coe_smul, ← map_smul,
    Complex.coe_smul, Hubbard.Ward.Spectral.exp_adjointBy]

/-- Unitary invariance of the restricted exponential trace. -/
theorem trace_exp_unitary_invariant [DecidablePred P] {U : Op L}
    (hU : IsUnitary U) (hP : Preserves P U) {A B : Op L}
    (hB : Preserves P B) (hEq : A * U = U * B) (c : ℝ) :
    Matrix.trace (NormedSpace.exp (c • restrict P A)) =
      Matrix.trace (NormedSpace.exp (c • restrict P B)) := by
  rw [restrict_exp_unitary_covariant hU hP hB hEq c, Hubbard.Ward.Spectral.tr_adjointBy]

/-- Unitary invariance of `sectorZ` on any fixed-number or full-Fock sector. -/
theorem sectorZ_unitary_invariant (sec : Option ℕ) (β : ℝ) {U A B : Op L}
    (hU : IsUnitary U) (hP : Preserves (sectorPred L sec) U)
    (hB : Preserves (sectorPred L sec) B) (hEq : A * U = U * B) :
    sectorZ sec β A = sectorZ sec β B := by
  have hA := preserves_of_unitary_covariant hU hP hB hEq
  rw [sectorZ_eq_trace_exp sec β hA, sectorZ_eq_trace_exp sec β hB,
    trace_exp_unitary_invariant hU hP hB hEq (-β)]

/-- Unitary invariance of `Partition.thermalZ`. -/
theorem thermalZ_unitary_invariant (half : Bool) (β : ℝ) {U A B : Op L}
    (hU : IsUnitary U) (hP : Preserves (sectorPred L (halfSector L half)) U)
    (hB : Preserves (sectorPred L (halfSector L half)) B) (hEq : A * U = U * B) :
    thermalZ half β A = thermalZ half β B := by
  rw [thermalZ_eq_sectorZ, thermalZ_eq_sectorZ]
  exact sectorZ_unitary_invariant _ β hU hP hB hEq

end UnitaryCovariance

#print axioms norm_restrict_le_of_action
#print axioms norm_restrict_le_mono
#print axioms restrict_phys_isHermitian
#print axioms restrict_unitary_covariant
#print axioms sectorZ_unitary_invariant
#print axioms thermalZ_unitary_invariant

end Hubbard.GraphPair.Reflect
