module

public import NoGo.Thermal

@[expose] public section
noncomputable section

/-!
# Physical Fock-space sector restriction

Restricts operators on the spinful CAR Fock space `State L = Finset (Mode L) → ℂ`
to the subtype of configurations satisfying a predicate `P : Finset (Mode L) → Prop`,
specialized to all configurations (`none`) and fixed total particle number (`some N`),
including the `half : Bool` convention of `NoGo.Partition`.
-/

namespace Hubbard.GraphPair.Reflect
open Matrix SpinBasis Finset
open scoped MatrixOrder ComplexOrder

variable {Δ : ℕ} {L : Graph Δ}

/-- Configuration subtype for an arbitrary sector predicate on `Finset (Mode L)`. -/
abbrev SubConfig (L : Graph Δ) (P : Finset (Mode L) → Prop) : Type :=
  { S : Finset (Mode L) // P S }

/-- States supported strictly inside the sector predicate `P`.
For `P = fun S => S.card = N` this is definitionally `Sector N`. -/
def InSubspace (P : Finset (Mode L) → Prop) (ψ : State L) : Prop :=
  ∀ S, ψ S ≠ 0 → P S

/-- An operator preserves the sector `P` when it maps `InSubspace P` into itself. -/
def Preserves (P : Finset (Mode L) → Prop) (A : Op L) : Prop :=
  ∀ ψ, InSubspace P ψ → InSubspace P (A ψ)

section Basis

lemma basisKet_apply (S R : Finset (Mode L)) :
    basisKet S R = if R = S then 1 else 0 := rfl

lemma basisKet_self (S : Finset (Mode L)) : basisKet S S = 1 := by
  simp [basisKet]

lemma basisKet_ne {S R : Finset (Mode L)} (h : R ≠ S) : basisKet S R = 0 := by
  simp [basisKet, h]

lemma ket_expand (ψ : State L) : ψ = ∑ S : Finset (Mode L), ψ S • basisKet S := by
  funext R
  simp [basisKet, Finset.sum_apply, Pi.smul_apply]

lemma overlap_basisKet (S : Finset (Mode L)) (ψ : State L) :
    overlap (basisKet S) ψ = ψ S := by
  simp [overlap, basisKet]

lemma overlap_basisKet_right (ψ : State L) (S : Finset (Mode L)) :
    overlap ψ (basisKet S) = star (ψ S) := by
  rw [← ov_flip, overlap_basisKet]

lemma overlap_basisKet_basisKet (S T : Finset (Mode L)) :
    overlap (basisKet S) (basisKet T) = if S = T then 1 else 0 := by
  rw [overlap_basisKet, basisKet]

end Basis

section Subspace

variable {P : Finset (Mode L) → Prop}

lemma inSubspace_zero : InSubspace P (0 : State L) := by
  intro S hS
  exact absurd rfl hS

lemma inSubspace_add {ψ φ : State L} (hψ : InSubspace P ψ) (hφ : InSubspace P φ) :
    InSubspace P (ψ + φ) := by
  intro S hS
  by_cases h : ψ S = 0
  · exact hφ S fun h' => hS (by simp [h, h'])
  · exact hψ S h

lemma inSubspace_smul {ψ : State L} (hψ : InSubspace P ψ) (c : ℂ) :
    InSubspace P (c • ψ) := by
  intro S hS
  exact hψ S fun h => hS (by simp [h])

lemma inSubspace_neg {ψ : State L} (hψ : InSubspace P ψ) :
    InSubspace P (-ψ) := by
  simpa using inSubspace_smul hψ (-1)

lemma inSubspace_sub {ψ φ : State L} (hψ : InSubspace P ψ) (hφ : InSubspace P φ) :
    InSubspace P (ψ - φ) := by
  rw [sub_eq_add_neg]
  exact inSubspace_add hψ (inSubspace_neg hφ)

lemma inSubspace_sum {ι : Type*} [Fintype ι] {f : ι → State L}
    (hf : ∀ i, InSubspace P (f i)) : InSubspace P (∑ i, f i) := by
  intro S hS
  by_contra hP
  apply hS
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by_contra fun h => hP (hf i S h)

lemma inSubspace_basisKet {S : Finset (Mode L)} (hS : P S) :
    InSubspace P (basisKet S) := by
  intro R hR
  by_cases h : R = S
  · exact h ▸ hS
  · exact absurd (basisKet_ne h) hR

lemma ket_expand_subspace [DecidablePred P] {ψ : State L} (hψ : InSubspace P ψ) :
    ψ = ∑ S : SubConfig L P, ψ S.1 • basisKet S.1 := by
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

lemma preserves_zero : Preserves P (0 : Op L) :=
  fun _ _ => inSubspace_zero

lemma preserves_one : Preserves P (1 : Op L) :=
  fun _ hψ => hψ

lemma preserves_add {A B : Op L} (hA : Preserves P A) (hB : Preserves P B) :
    Preserves P (A + B) :=
  fun ψ hψ => inSubspace_add (hA ψ hψ) (hB ψ hψ)

lemma preserves_smul {A : Op L} (hA : Preserves P A) (c : ℂ) :
    Preserves P (c • A) :=
  fun ψ hψ => inSubspace_smul (hA ψ hψ) c

lemma preserves_neg {A : Op L} (hA : Preserves P A) : Preserves P (-A) :=
  fun ψ hψ => inSubspace_neg (hA ψ hψ)

lemma preserves_sub {A B : Op L} (hA : Preserves P A) (hB : Preserves P B) :
    Preserves P (A - B) :=
  fun ψ hψ => inSubspace_sub (hA ψ hψ) (hB ψ hψ)

lemma preserves_mul {A B : Op L} (hA : Preserves P A) (hB : Preserves P B) :
    Preserves P (A * B) :=
  fun ψ hψ => hA (B ψ) (hB ψ hψ)

lemma preserves_pow {A : Op L} (hA : Preserves P A) (n : ℕ) :
    Preserves P (A ^ n) := by
  induction n with
  | zero => exact preserves_one
  | succ n ih =>
    rw [pow_succ']
    exact preserves_mul hA ih

lemma preserves_sum {ι : Type*} [Fintype ι] {f : ι → Op L}
    (hf : ∀ i, Preserves P (f i)) : Preserves P (∑ i, f i) := by
  intro ψ hψ
  rw [LinearMap.sum_apply]
  exact inSubspace_sum fun i => hf i ψ hψ

lemma preserves_offdiag {A : Op L} (hA : Preserves P A) {S T : Finset (Mode L)}
    (hT : P T) (hS : ¬ P S) : A (basisKet T) S = 0 := by
  by_contra h
  exact hS (hA (basisKet T) (inSubspace_basisKet hT) S h)

lemma preserves_iff_offdiag (A : Op L) :
    Preserves P A ↔ ∀ S T, P T → ¬ P S → A (basisKet T) S = 0 := by
  constructor
  · intro hA S T hT hS
    exact preserves_offdiag hA hT hS
  · intro h ψ hψ S hS
    by_contra hP
    apply hS
    conv_lhs => rw [ket_expand ψ]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun T _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hT : P T
    · rw [h S T hT hP, mul_zero]
    · have hψT : ψ T = 0 := by_contra fun h0 => hT (hψ T h0)
      rw [hψT, zero_mul]

/-- Zero-extension embedding from the sector coordinate space into full Fock space. -/
def embed (P : Finset (Mode L) → Prop) [DecidablePred P] :
    (SubConfig L P → ℂ) →ₗ[ℂ] State L where
  toFun u S := if h : P S then u ⟨S, h⟩ else 0
  map_add' u v := by
    funext S
    by_cases h : P S <;> simp [h]
  map_smul' c u := by
    funext S
    by_cases h : P S <;> simp [h]

/-- Coordinate projection from full Fock space to the sector coordinate space. -/
def project (P : Finset (Mode L) → Prop) : State L →ₗ[ℂ] (SubConfig L P → ℂ) where
  toFun ψ S := ψ S.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma embed_apply [DecidablePred P] (u : SubConfig L P → ℂ) (S : Finset (Mode L)) :
    embed P u S = if h : P S then u ⟨S, h⟩ else 0 := rfl

lemma embed_apply_mem [DecidablePred P] (u : SubConfig L P → ℂ) (S : SubConfig L P) :
    embed P u S.1 = u S := by
  simp [embed_apply, S.2]

lemma embed_apply_not_mem [DecidablePred P] (u : SubConfig L P → ℂ) {S : Finset (Mode L)}
    (hS : ¬ P S) : embed P u S = 0 := by
  simp [embed_apply, hS]

lemma project_apply (ψ : State L) (S : SubConfig L P) : project P ψ S = ψ S.1 := rfl

lemma embed_inSubspace [DecidablePred P] (u : SubConfig L P → ℂ) :
    InSubspace P (embed P u) := by
  intro S hS
  by_contra hP
  exact hS (embed_apply_not_mem u hP)

lemma project_embed [DecidablePred P] (u : SubConfig L P → ℂ) :
    project P (embed P u) = u := by
  funext S
  exact embed_apply_mem u S

lemma embed_project_of_inSubspace [DecidablePred P] {ψ : State L} (hψ : InSubspace P ψ) :
    embed P (project P ψ) = ψ := by
  funext S
  by_cases hP : P S
  · simp [embed_apply, project_apply, hP]
  · simp only [embed_apply, hP, ↓reduceDIte]
    symm
    by_contra h0
    exact hP (hψ S h0)

lemma embed_eq_sum_ket [DecidablePred P] (u : SubConfig L P → ℂ) :
    embed P u = ∑ T : SubConfig L P, u T • basisKet T.1 := by
  rw [ket_expand_subspace (embed_inSubspace u)]
  exact Fintype.sum_congr _ _ fun T => by rw [embed_apply_mem]

lemma embed_single [DecidablePred P] (S : SubConfig L P) :
    embed P (Pi.single S 1) = basisKet S.1 := by
  funext R
  by_cases hP : P R
  · simp only [embed_apply, hP, ↓reduceDIte, Pi.single_apply, basisKet]
    by_cases h : R = S.1 <;> simp [h, Subtype.ext_iff]
  · simp only [embed_apply, hP, ↓reduceDIte, basisKet]
    have h : R ≠ S.1 := fun he => hP (he ▸ S.2)
    simp [h]

lemma sum_subconfig {α : Type*} [AddCommMonoid α] [DecidablePred P]
    (f : SubConfig L P → α) :
    (∑ S : SubConfig L P, f S) =
      ∑ S : Finset (Mode L), if h : P S then f ⟨S, h⟩ else 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Finset (Mode L))) P]
  have h2 : (∑ S ∈ univ.filter (fun x => ¬ P x), if h : P S then f ⟨S, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun S hS => by simp [(Finset.mem_filter.mp hS).2]
  rw [h2, add_zero]
  refine Finset.sum_bij (fun S _ => S.1) ?_ ?_ ?_ ?_
  · intro S _; exact Finset.mem_filter.mpr ⟨mem_univ _, S.2⟩
  · intro S _ T _ h; exact Subtype.ext h
  · intro S hS; exact ⟨⟨S, (Finset.mem_filter.mp hS).2⟩, mem_univ _, rfl⟩
  · intro S _; simp [S.2]

lemma sum_ite_subconfig {α : Type*} [AddCommMonoid α] [DecidablePred P]
    (f : Finset (Mode L) → α) :
    (∑ S : SubConfig L P, f S.1) =
      ∑ S : Finset (Mode L), if P S then f S else 0 := by
  simpa only [dite_eq_ite] using sum_subconfig (P := P) (fun S : SubConfig L P => f S.1)

lemma overlap_embed [DecidablePred P] (u v : SubConfig L P → ℂ) :
    overlap (embed P u) (embed P v) = ∑ S : SubConfig L P, star (u S) * v S := by
  rw [overlap, sum_subconfig]
  refine Fintype.sum_congr _ _ fun S => ?_
  by_cases hP : P S <;> simp [embed_apply, hP]

lemma dotR_embed [DecidablePred P] (u : SubConfig L P → ℂ) :
    dotR (embed P u) (embed P u) = ∑ S : SubConfig L P, ‖u S‖ ^ 2 := by
  rw [dotR_eq_sum, sum_subconfig]
  refine Fintype.sum_congr _ _ fun S => ?_
  by_cases hP : P S <;> simp [embed_apply, hP]

lemma dotR_project_le [DecidablePred P] (ψ : State L) :
    ∑ S : SubConfig L P, ‖project P ψ S‖ ^ 2 ≤ dotR ψ ψ := by
  simp only [project_apply]
  rw [dotR_eq_sum, sum_ite_subconfig (P := P) (fun S => ‖ψ S‖ ^ 2)]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hP : P S <;> simp [hP]

lemma dotR_project_eq [DecidablePred P] {ψ : State L} (hψ : InSubspace P ψ) :
    ∑ S : SubConfig L P, ‖project P ψ S‖ ^ 2 = dotR ψ ψ := by
  simpa only [embed_project_of_inSubspace hψ] using (dotR_embed (P := P) (project P ψ)).symm

end Subspace

section Restrict

variable {P : Finset (Mode L) → Prop}

/-- Compression / restriction of a physical Fock-space operator `A : Op L` to the
matrix algebra on the configuration subtype `SubConfig L P`. -/
def restrict (P : Finset (Mode L) → Prop) (A : Op L) :
    Matrix (SubConfig L P) (SubConfig L P) ℂ :=
  Matrix.of fun S T => A (basisKet T.1) S.1

lemma restrict_apply (A : Op L) (S T : SubConfig L P) :
    restrict P A S T = A (basisKet T.1) S.1 := rfl

lemma restrict_eq_overlap (A : Op L) (S T : SubConfig L P) :
    restrict P A S T = overlap (basisKet S.1) (A (basisKet T.1)) := by
  rw [restrict_apply, overlap_basisKet]

lemma restrict_zero : restrict P (0 : Op L) = 0 := by
  ext S T
  simp [restrict_apply]

lemma restrict_one : restrict P (1 : Op L) = 1 := by
  ext S T
  simp only [restrict_apply, one_apply_eq_self, basisKet, Matrix.one_apply]
  by_cases h : S = T
  · subst h; simp
  · have hne : S.1 ≠ T.1 := fun he => h (Subtype.ext he)
    simp [h, hne]

lemma restrict_add (A B : Op L) :
    restrict P (A + B) = restrict P A + restrict P B := by
  ext S T
  simp [restrict_apply]

lemma restrict_sub (A B : Op L) :
    restrict P (A - B) = restrict P A - restrict P B := by
  ext S T
  simp [restrict_apply]

lemma restrict_neg (A : Op L) :
    restrict P (-A) = -restrict P A := by
  ext S T
  simp [restrict_apply]

lemma restrict_smul (c : ℂ) (A : Op L) :
    restrict P (c • A) = c • restrict P A := by
  ext S T
  simp [restrict_apply]

lemma restrict_real_smul (r : ℝ) (A : Op L) :
    restrict P ((r : ℂ) • A) = r • restrict P A := by
  ext S T
  simp [restrict_apply, Complex.real_smul]

lemma restrict_sum {ι : Type*} [Fintype ι] (f : ι → Op L) :
    restrict P (∑ i, f i) = ∑ i, restrict P (f i) := by
  ext S T
  simp [restrict_apply, LinearMap.sum_apply, Finset.sum_apply, Matrix.sum_apply]

/-- `restrict P` as a `ℂ`-linear map into the sector matrix algebra. -/
def restrictLin (P : Finset (Mode L) → Prop) :
    Op L →ₗ[ℂ] Matrix (SubConfig L P) (SubConfig L P) ℂ where
  toFun := restrict P
  map_add' := restrict_add
  map_smul' := restrict_smul

lemma restrict_mulVec [DecidablePred P] (A : Op L) (u : SubConfig L P → ℂ) :
    restrict P A *ᵥ u = project P (A (embed P u)) := by
  funext S
  rw [Matrix.mulVec, dotProduct, project_apply, embed_eq_sum_ket, map_sum, Finset.sum_apply]
  refine Fintype.sum_congr _ _ fun T => ?_
  rw [restrict_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

lemma embed_restrict_mulVec [DecidablePred P] {A : Op L} (hA : Preserves P A)
    (u : SubConfig L P → ℂ) :
    embed P (restrict P A *ᵥ u) = A (embed P u) := by
  rw [restrict_mulVec, embed_project_of_inSubspace (hA _ (embed_inSubspace u))]

lemma restrict_mul [DecidablePred P] {A B : Op L} (hB : Preserves P B) :
    restrict P (A * B) = restrict P A * restrict P B := by
  ext S T
  rw [restrict_apply, mul_apply_eq_comp, Matrix.mul_apply]
  have hBT : InSubspace P (B (basisKet T.1)) := hB _ (inSubspace_basisKet T.2)
  conv_lhs => rw [ket_expand_subspace hBT]
  rw [map_sum, Finset.sum_apply]
  refine Fintype.sum_congr _ _ fun R => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, restrict_apply, restrict_apply, mul_comm]

lemma restrict_pow [DecidablePred P] {A : Op L} (hA : Preserves P A) (n : ℕ) :
    restrict P (A ^ n) = (restrict P A) ^ n := by
  induction n with
  | zero => exact restrict_one
  | succ n ih =>
    rw [pow_succ', pow_succ', restrict_mul (preserves_pow hA n), ih]

lemma restrict_commutator [DecidablePred P] {A B : Op L}
    (hA : Preserves P A) (hB : Preserves P B) :
    restrict P (A * B - B * A) =
      restrict P A * restrict P B - restrict P B * restrict P A := by
  rw [restrict_sub, restrict_mul hB, restrict_mul hA]

end Restrict

section NumberSector

/-- Standard physical Fock sectors: `none` = full Fock space (all configurations),
`some N` = canonical sector with fixed total particle number `N`. -/
def sectorPred (L : Graph Δ) : Option ℕ → Finset (Mode L) → Prop
  | none, _ => True
  | some N, S => S.card = N

instance instDecidablePredSectorPred (L : Graph Δ) (sec : Option ℕ) :
    DecidablePred (sectorPred L sec) := by
  cases sec with
  | none =>
    intro S
    change Decidable True
    infer_instance
  | some N =>
    intro S
    change Decidable (S.card = N)
    infer_instance

/-- Subtype of occupation configurations in the chosen sector (`none` = all configs,
`some N` = fixed total particle number `N`). -/
abbrev SectorConfig (L : Graph Δ) (sec : Option ℕ) : Type :=
  SubConfig L (sectorPred L sec)

/-- Match the `half : Bool` flag of `NoGo.Partition.thermalZ`:
`false` selects all configs (`none`), `true` selects half filling `some L.n`. -/
def halfSector (L : Graph Δ) (half : Bool) : Option ℕ :=
  if half then some L.n else none

/-- Restriction of an operator `A : Op L` to `SectorConfig L sec`. -/
abbrev restrictSector (sec : Option ℕ) (A : Op L) :
    Matrix (SectorConfig L sec) (SectorConfig L sec) ℂ :=
  restrict (sectorPred L sec) A

/-- Restriction of an operator `A : Op L` to the `half : Bool` sector of `Partition.lean`. -/
abbrev restrictHalf (half : Bool) (A : Op L) :
    Matrix (SectorConfig L (halfSector L half)) (SectorConfig L (halfSector L half)) ℂ :=
  restrictSector (halfSector L half) A

lemma sectorPred_none (S : Finset (Mode L)) : sectorPred L none S := trivial

lemma sectorPred_some (N : ℕ) (S : Finset (Mode L)) :
    sectorPred L (some N) S ↔ S.card = N := Iff.rfl

lemma sectorPred_halfSector (half : Bool) (S : Finset (Mode L)) :
    sectorPred L (halfSector L half) S ↔ half = false ∨ S.card = L.n := by
  cases half <;> simp [halfSector, sectorPred]

lemma inSubspace_none (ψ : State L) : InSubspace (sectorPred L none) ψ :=
  fun _ _ => trivial

lemma inSubspace_some_iff (N : ℕ) (ψ : State L) :
    InSubspace (sectorPred L (some N)) ψ ↔ Sector N ψ := Iff.rfl

lemma preserves_none (A : Op L) : Preserves (sectorPred L none) A :=
  fun _ _ _ _ => trivial

lemma preserves_some_iff (N : ℕ) (A : Op L) :
    Preserves (sectorPred L (some N)) A ↔ ∀ ψ, Sector N ψ → Sector N (A ψ) := Iff.rfl

/-- Equivalence between `SectorConfig L none` and all configurations `Finset (Mode L)`. -/
def fullConfigEquiv (L : Graph Δ) : SectorConfig L none ≃ Finset (Mode L) where
  toFun S := S.1
  invFun S := ⟨S, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma sectorConfig_nonempty_none (L : Graph Δ) : Nonempty (SectorConfig L none) :=
  ⟨⟨∅, trivial⟩⟩

lemma card_mode_univ (L : Graph Δ) : Fintype.card (Mode L) = 2 * L.n := by
  simp [Mode, Site, Spin, mul_comm]

lemma sectorConfig_nonempty_some {N : ℕ} (hN : N ≤ 2 * L.n) :
    Nonempty (SectorConfig L (some N)) := by
  have hle : N ≤ (univ : Finset (Mode L)).card := by
    simpa only [Finset.card_univ, card_mode_univ] using hN
  obtain ⟨S, _, hcard⟩ := Finset.exists_subset_card_eq hle
  exact ⟨⟨S, hcard⟩⟩

lemma sectorConfig_nonempty_half (L : Graph Δ) (half : Bool) :
    Nonempty (SectorConfig L (halfSector L half)) := by
  cases half
  · exact sectorConfig_nonempty_none L
  · exact sectorConfig_nonempty_some (by omega : L.n ≤ 2 * L.n)

instance instNonemptySectorConfigNone (L : Graph Δ) : Nonempty (SectorConfig L none) :=
  sectorConfig_nonempty_none L

instance instNonemptySectorConfigHalf (L : Graph Δ) (half : Bool) :
    Nonempty (SectorConfig L (halfSector L half)) :=
  sectorConfig_nonempty_half L half

lemma totalN_eq_smul_of_sector {N : ℕ} {ψ : State L} (hψ : Sector N ψ) :
    totalN L ψ = (N : ℂ) • ψ := by
  funext S
  rw [totalN_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : ψ S = 0
  · simp [h]
  · rw [hψ S h]

/-- Commutation with `totalN L` is equivalent to preserving every fixed-number sector. -/
theorem commute_totalN_iff (A : Op L) :
    Commute (totalN L) A ↔ ∀ N, Preserves (sectorPred L (some N)) A := by
  constructor
  · intro h N ψ hψ S hS
    have hcomm : totalN L (A ψ) = A (totalN L ψ) :=
      DFunLike.congr_fun h.eq ψ
    have heig : totalN L (A ψ) = (N : ℂ) • A ψ := by
      rw [hcomm, totalN_eq_smul_of_sector hψ, map_smul]
    have hval := congrFun heig S
    rw [totalN_apply, Pi.smul_apply, smul_eq_mul] at hval
    exact_mod_cast mul_right_cancel₀ hS hval
  · intro h
    change totalN L * A = A * totalN L
    apply LinearMap.ext
    intro ψ
    rw [ket_expand ψ]
    simp only [mul_apply_eq_comp, map_sum, map_smul]
    refine Fintype.sum_congr _ _ fun T => ?_
    congr 1
    have hT : Sector T.card (basisKet T) := inSubspace_basisKet (P := sectorPred L (some T.card)) rfl
    rw [totalN_eq_smul_of_sector (h T.card _ hT), totalN_eq_smul_of_sector hT, map_smul]

lemma preserves_of_commute_totalN {A : Op L} (h : Commute (totalN L) A) (sec : Option ℕ) :
    Preserves (sectorPred L sec) A := by
  cases sec with
  | none => exact preserves_none A
  | some N => exact (commute_totalN_iff A).mp h N

lemma preserves_cre_ann (a b : Mode L) (sec : Option ℕ) :
    Preserves (sectorPred L sec) (cre a * ann b) := by
  cases sec with
  | none => exact preserves_none _
  | some N =>
    intro ψ hψ
    exact sector_hop a b hψ

lemma preserves_number (a : Mode L) (sec : Option ℕ) :
    Preserves (sectorPred L sec) (number a) :=
  preserves_cre_ann a a sec

lemma preserves_centeredCharge (i : Site L) (sec : Option ℕ) :
    Preserves (sectorPred L sec) (centeredCharge i) := by
  cases sec with
  | none => exact preserves_none _
  | some N =>
    intro ψ hψ
    exact charge_sector i hψ

lemma preserves_phys (P M : Mat (Site L)) (W : Matrix (Site L) (Site L) ℝ) (sec : Option ℕ) :
    Preserves (sectorPred L sec) (phys P M W) := by
  cases sec with
  | none => exact preserves_none _
  | some N =>
    intro ψ hψ
    exact phys_sector P M W hψ

end NumberSector

#print axioms restrict_mul
#print axioms commute_totalN_iff
#print axioms preserves_phys

end Hubbard.GraphPair.Reflect
