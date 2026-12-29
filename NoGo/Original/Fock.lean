/-
Adapted from Benedikt Fauseweh, FullDensity.lean, 2026, Zenodo
https://doi.org/10.5281/zenodo.25394137 (CC BY 4.0)
https://creativecommons.org/licenses/by/4.0/
Changes by manybody-lab: split modules, expose intermediate lemmas and
port to Lean/mathlib 4.37.1 for reuse. See PROVENANCE.md.
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import Mathlib.Data.List.Chain
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-!
# No extensive pair occupation on connected bipartite graphs

* `Graph Δ` has vertices numbered from 0 to n−1, symmetric adjacency,
  a uniform degree bound Δ and a path between each two vertices.
  `G.Bipartite` requires the supplied two-coloring to be proper.
* `GroundState U x` uses real unit hopping on edges and exactly n particles.
* `fullPairGram` is indexed by every ordered pair of spin orbitals.
* `full_eigenvalue_limit_eps` gives a single size threshold for all graphs
  and all ground states at fixed Δ, U > 0 and ε > 0.
* `full_eigenvalue_limit` full result
  `no_full_ODLRO` excludes a positive condensate fraction on a subsequence.

Appendix A gives `fullPairGram_max` and `fullPairGram_dual`. From the
maximizer in the latter, `select_channel` chooses one spin channel.
Then `extensive_segment` and `channel_bound` reduce Eq. (6) to a persistent
signal, ruled out by `no_persistent` using `Reflect.Measurement.exclude`.
Its subproof `exclude.gain` is Lemma 3. The variance estimate
`forces_variance` uses `Reflect.spin_moment_uniform` and
the four-phase identity `recover_same`. The only geometric inputs to
the window argument are proved from connectivity in `cyclic_order`
and `lineSite_close`. The partner orbital is entirely unrestricted.
-/

namespace Hubbard.GraphPair

/-- Finite connected undirected graph with a degree bound and a vertex coloring.
The theorem asks that this coloring be proper. -/
structure Graph (Δ : ℕ) where
  n : ℕ
  pos : 0 < n
  adj : Fin n → Finset (Fin n)
  symm : ∀ i j, j ∈ adj i ↔ i ∈ adj j
  degree : ∀ i, (adj i).card ≤ Δ
  color : Fin n → Bool
  connected : ∀ i j, Relation.ReflTransGen (fun i j => j ∈ adj i) i j

variable {Δ : ℕ} {L : Graph Δ}
abbrev Site (L : Graph Δ) := Fin L.n

def Graph.Bipartite (L : Graph Δ) : Prop :=
  ∀ i j, j ∈ L.adj i → L.color i ≠ L.color j

/-- A path with at most r edges. -/
def Near : ℕ → Site L → Site L → Prop
  | 0, i, j => i = j
  | r+1, i, j => i = j ∨ ∃ k, k ∈ L.adj i ∧ Near r k j

end Hubbard.GraphPair

variable {Δ : ℕ}
noncomputable section

/-! ## Occupation basis and canonical energy -/
namespace Hubbard.GraphPair

abbrev Spin := Fin 2  -- 0 = ↑, 1 = ↓
abbrev Mode (L : Graph Δ) := Site L × Spin
abbrev State (L : Graph Δ) := Finset (Mode L) → ℂ
variable {L : Graph Δ}

/-- Real unit hopping along each edge. -/
def hopping (i j : Site L) : ℝ := if j ∈ L.adj i then 1 else 0

theorem hop_row (i : Site L) : (∑ j, |hopping i j|) ≤ (Δ:ℝ) := by
  have hn (j : Site L) : 0 ≤ hopping i j := by unfold hopping; split <;> norm_num
  simp only [abs_of_nonneg (hn _)]
  unfold hopping
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  simpa using (show (((L.adj i).card):ℝ) ≤ Δ by exact_mod_cast L.degree i)

def overlap (φ ψ : State L) : ℂ := ∑ S, star (φ S) * ψ S

/-- Annihilation in the occupation basis, with modes ordered by (vertex,spin). -/
def annihilate (a : Mode L) (ψ : State L) : State L := fun S =>
  let key := fun b : Mode L => toLex (b.1, b.2)
  if a ∈ S then 0 else
    (-1 : ℂ) ^ (S.filter fun b => key b < key a).card * ψ (insert a S)

def doubleOccupancy (ψ : State L) (i : Site L) : ℝ :=
  let v := annihilate (i, 1) (annihilate (i, 0) ψ)
  (overlap v v).re

/-- Hubbard energy at t = 1. The ordered sum includes both hopping directions. -/
def energy (U : ℝ) (ψ : State L) : ℝ :=
  U * (∑ i, doubleOccupancy ψ i) -
    ∑ i : Site L, ∑ j : Site L, ∑ s : Spin,
      hopping i j * (overlap (annihilate (i, s) ψ) (annihilate (j, s) ψ)).re

/-- Normalization and exactly one particle per vertex on average. -/
def Admissible (ψ : State L) : Prop :=
  overlap ψ ψ = 1 ∧ ∀ S, ψ S ≠ 0 → S.card = L.n

/-- A canonical minimizer at half filling. -/
def GroundState (U : ℝ) (ψ : State L) : Prop :=
  Admissible ψ ∧ ∀ φ : State L, Admissible φ → energy U ψ ≤ energy U φ

abbrev Op (L : Graph Δ) := Module.End ℂ (State L)

def modeKey (a : Mode L) := toLex (a.1, a.2)

def phase (a : Mode L) (S : Finset (Mode L)) : ℂ :=
  (-1 : ℂ) ^ (S.filter fun b => modeKey b < modeKey a).card

def ann (a : Mode L) : Op L where
  toFun := annihilate a
  map_add' ψ φ := by
    funext S
    simp [annihilate, mul_add, ite_add_ite]
  map_smul' c ψ := by
    funext S
    simp [annihilate, mul_ite, mul_left_comm]

lemma ann_apply (a : Mode L) (ψ : State L) : ann a ψ = annihilate a ψ := rfl

lemma ov_flip (x y : State L) : star (overlap x y) = overlap y x := by
  simp [overlap, mul_comm]

end Hubbard.GraphPair

/-! ## The full two-particle density matrix

Both indices range independently over all ordered pairs of spin orbitals.
The ordering counts both orientations and gives trace N(N-1) on an
N-particle state. All estimates are uniform in the canonical minimizer.
-/

namespace Hubbard.GraphPair
open Matrix Finset
open scoped ComplexOrder
variable {L : Graph Δ} {U ε : ℝ}

abbrev PairIndex (L : Graph Δ) := Mode L × Mode L

def removePair (x : State L) (p : PairIndex L) : State L := ann p.2 (ann p.1 x)

def combination (x : State L) (a : PairIndex L → ℂ) : State L :=
  ∑ p, a p • removePair x p

/-- The unreduced Gram matrix ⟨cᵦ cₐ x, c𝒹 c𝒸 x⟩ on every pair of modes. -/
def fullPairGram (x : State L) : Matrix (PairIndex L) (PairIndex L) ℂ :=
  Matrix.of fun p q => overlap (removePair x p) (removePair x q)

lemma fullPairGram_hermitian (x : State L) : (fullPairGram x).IsHermitian := by
  apply Matrix.ext
  intro p q
  rw [conjTranspose_apply, fullPairGram, of_apply, of_apply, ov_flip]

lemma pairIndex_nonempty (L : Graph Δ) : (univ : Finset (PairIndex L)).Nonempty :=
  ⟨((⟨0,L.pos⟩,0),(⟨0,L.pos⟩,1)), mem_univ _⟩

/-- The maximum over all eigenvalues of the full Gram matrix. -/
def largestFullEigenvalue (x : State L) : ℝ :=
  univ.sup' (pairIndex_nonempty L) (fullPairGram_hermitian x).eigenvalues

end Hubbard.GraphPair

/-! ## Positive block matrices -/
namespace Hubbard.GraphPair
open Matrix
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]

def frobSq (C : Matrix ι ι ℂ) : ℝ := (Cᴴ * C).trace.re

omit [DecidableEq ι] in
lemma reflection_row_sq (C : Matrix ι ι ℂ) (i : ι) :
    (C * Cᴴ) i i = ((∑ j, ‖C i j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_sum]

omit [DecidableEq ι] in
lemma frobSq_eq_sum (C : Matrix ι ι ℂ) : frobSq C = ∑ i, ∑ j, ‖C i j‖ ^ 2 := by
  rw [frobSq, trace_mul_comm]
  simp only [Matrix.trace, diag_apply, reflection_row_sq, Complex.re_sum, Complex.ofReal_re]

end Hubbard.GraphPair

namespace Hubbard.GraphPair
open Matrix
open scoped MatrixOrder ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- If C and Q have identical Gram matrices, the isometry Qv ↦ Cv on
the range of Q extends to a unitary matrix on the full space. -/
lemma unitary_factor {C Q : Matrix ι ι ℂ} (h : Cᴴ * C = Qᴴ * Q) :
    ∃ W : Matrix ι ι ℂ, Wᴴ * W = 1 ∧ C = W * Q := by
  let c := C.toEuclideanLin
  let q := Q.toEuclideanLin
  have hm (A B : Matrix ι ι ℂ) : (A * B).toEuclideanLin =
      A.toEuclideanLin.comp B.toEuclideanLin := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_mul
      (v₂ := (EuclideanSpace.basisFun ι ℂ).toBasis)]
  have he : c.adjoint.comp c = q.adjoint.comp q := by
    simp only [c, q, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← hm, h]
  have hn (v : EuclideanSpace ℂ ι) : ‖c v‖ = ‖q v‖ := by
    have hh := LinearMap.congr_fun he v
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at hh
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) (q v),
      ← LinearMap.adjoint_inner_right, hh, LinearMap.adjoint_inner_right]
  obtain ⟨g,hg⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  have hgq (v : q.range) : q (g v) = v :=
    congrArg Subtype.val (LinearMap.congr_fun hg v)
  let i : q.range →ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
    { toLinearMap := c.comp g
      norm_map' := fun v => by
        change ‖c (g v)‖ = ‖v‖
        rw [hn, hgq]
        rfl }
  let W := (Matrix.toEuclideanLin (𝕜:=ℂ) (m:=ι) (n:=ι)).symm i.extend.toLinearMap
  have hw : W.toEuclideanLin = i.extend.toLinearMap := LinearEquiv.apply_symm_apply _ _
  refine ⟨W, ?_, ?_⟩
  · apply Matrix.toEuclideanLin.injective
    rw [hm, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hw,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
    apply LinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro y
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    exact i.extend.inner_map_map _ _
  · apply Matrix.toEuclideanLin.injective
    rw [hm, hw]
    apply LinearMap.ext
    intro v
    change c v = i.extend (q.rangeRestrict v)
    rw [LinearIsometry.extend_apply]
    change c v = c (g (q.rangeRestrict v))
    rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, hn, map_sub, hgq]
    simp

/-- Singular-value decomposition with nonnegative diagonal entries. -/
lemma matrix_svd (C : Matrix ι ι ℂ) :
    ∃ (U V : Matrix ι ι ℂ) (s : ι → ℝ), Uᴴ*U = 1 ∧ Vᴴ*V = 1 ∧
      (∀ j, 0 ≤ s j) ∧ C = U * diagonal (fun j => (s j : ℂ)) * Vᴴ := by
  let Q := CFC.abs C
  have hq : Q.PosSemidef := (CFC.abs_nonneg _).posSemidef
  have he : Cᴴ*C = Qᴴ*Q := by
    rw [hq.isHermitian.eq]
    exact (CFC.abs_mul_abs C).symm
  obtain ⟨W,hw,hC⟩ := unitary_factor he
  let V : Matrix ι ι ℂ := hq.isHermitian.eigenvectorUnitary
  have hv : Vᴴ*V = 1 := hq.isHermitian.eigenvectorUnitary.property.1
  refine ⟨W*V,V,hq.isHermitian.eigenvalues,?_,hv,hq.eigenvalues_nonneg,?_⟩
  · rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Vᴴ, hw, Matrix.mul_one, hv]
  · have hq' := hq.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hq'
    rw [hC]
    conv_lhs => rw [hq']
    simp only [Matrix.mul_assoc]
    rfl

/-- The two halves of the SVD-based block factor W₊ are U₁√Σ and U₂√Σ. -/
lemma svd_factors (C : Matrix ι ι ℂ) :
    ∃ L R : Matrix ι ι ℂ, C = L * Rᴴ ∧ Lᴴ * L = Rᴴ * R := by
  obtain ⟨U,V,s,hu,hv,hs,hc⟩ := matrix_svd C
  let S := diagonal (fun j => (s j : ℂ))
  have hs' : S.PosSemidef := posSemidef_diagonal_iff.mpr fun j => by
    exact_mod_cast hs j
  let T := CFC.sqrt S
  have ht : Tᴴ = T := (CFC.sqrt_nonneg S).posSemidef.isHermitian.eq
  have htt : T * T = S := CFC.sqrt_mul_sqrt_self _ hs'.nonneg
  refine ⟨U*T, V*T, ?_, ?_⟩
  · rw [conjTranspose_mul, ht, ← Matrix.mul_assoc, Matrix.mul_assoc U T T, htt]
    exact hc
  · simp only [conjTranspose_mul, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc Tᴴ Uᴴ, hu, Matrix.mul_assoc Tᴴ Vᴴ, hv]

/-- The block factors W₊ and W₋ satisfy W₊†W₋ = 0. -/
theorem reflection_blocks (C : Matrix ι ι ℂ) :
    ∃ P Q : Matrix ι ι ℂ, P.PosSemidef ∧ Q.PosSemidef ∧
      P * P = C * Cᴴ ∧ Q * Q = Cᴴ * C ∧ (fromBlocks P C Cᴴ Q).PosSemidef ∧
      (fromBlocks P (-C) (-Cᴴ) Q).PosSemidef ∧
      fromBlocks P C Cᴴ Q * fromBlocks P (-C) (-Cᴴ) Q = 0 ∧
      ∃ L R : Matrix ι ι ℂ, C = L * Rᴴ ∧ P = L * Lᴴ ∧ Q = R * Rᴴ := by
  obtain ⟨L,R,hc,hg⟩ := svd_factors C
  let W (A : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) ι ℂ := Matrix.of (Sum.elim L A)
  have he (A : Matrix ι ι ℂ) : W A * (W A)ᴴ =
      fromBlocks (L * Lᴴ) (L * Aᴴ) (A * Lᴴ) (A * Aᴴ) := by
    ext (_ | _) (_ | _) <;> rfl
  have hx : W R * (W R)ᴴ = fromBlocks (L * Lᴴ) C Cᴴ (R * Rᴴ) := by
    rw [he, hc, conjTranspose_mul, conjTranspose_conjTranspose]
  have hy : W (-R) * (W (-R))ᴴ = fromBlocks (L * Lᴴ) (-C) (-Cᴴ) (R * Rᴴ) := by
    rw [he, hc, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_neg,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  have hz : (W R)ᴴ * W (-R) = 0 := by
    suffices h : (W R)ᴴ * W (-R) = Lᴴ*L + Rᴴ*(-R) by rw [h, hg, Matrix.mul_neg, add_neg_cancel]
    ext i j
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.add_apply]
    rfl
  refine ⟨L*Lᴴ, R*Rᴴ, posSemidef_self_mul_conjTranspose _,
    posSemidef_self_mul_conjTranspose _, ?_, ?_, ?_, ?_, ?_, L,R,hc,rfl,rfl⟩
  · rw [hc, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc (L * Rᴴ), Matrix.mul_assoc L Lᴴ L, Matrix.mul_assoc L Rᴴ R, hg]
  · rw [hc, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc (R * Lᴴ), Matrix.mul_assoc R Rᴴ R, Matrix.mul_assoc R Lᴴ L, hg]
  · rw [← hx]
    exact posSemidef_self_mul_conjTranspose _
  · rw [← hy]
    exact posSemidef_self_mul_conjTranspose _
  · rw [← hx, ← hy, ← Matrix.mul_assoc, Matrix.mul_assoc (W R), hz, Matrix.mul_zero,
      Matrix.zero_mul]

omit [DecidableEq ι]
lemma nonzero_diag {P : Matrix ι ι ℂ} (hp : P.PosSemidef) (h : frobSq P = 1) :
    ∃ i, P i i ≠ 0 := by
  by_contra! hz
  have ht : P.trace = 0 := by simp [Matrix.trace, hz]
  rw [hp.trace_eq_zero_iff.mp ht] at h
  simp [frobSq] at h

end Hubbard.GraphPair

/-! ## Hilbert–Schmidt inner product and reflected energy operator -/
namespace Hubbard.GraphPair.Reflect
open Matrix
open scoped MatrixOrder ComplexOrder
abbrev Mat (ι : Type) := Matrix ι ι ℂ
variable {ι α : Type} [Fintype ι]

def ip (A B : Mat ι) : ℝ := (Aᴴ * B).trace.re

def Positive (H : Mat ι →ₗ[ℂ] Mat ι) : Prop :=
  (∀ A B, ip A (H B) = ip (H A) B) ∧ (∀ A, 0 ≤ ip A (H A))

def Off (H : Mat ι →ₗ[ℂ] Mat ι) : Prop :=
  ∀ X Y : Mat ι, X.PosSemidef → Y.PosSemidef → X*Y = 0 → ip X (H Y) ≤ 0

def sandwich (A : Mat ι) : Mat ι →ₗ[ℂ] Mat ι :=
  (LinearMap.mulLeft ℂ A).comp (LinearMap.mulRight ℂ Aᴴ)

lemma sandwich_apply (A X : Mat ι) : sandwich A X = A * X * Aᴴ := (Matrix.mul_assoc _ _ _).symm

def gen [Fintype α] (K : Mat ι) (N : α → Mat ι) (U : ℝ) : Mat ι →ₗ[ℂ] Mat ι :=
  LinearMap.mulLeft ℂ K + LinearMap.mulRight ℂ K - (U : ℂ) • ∑ i, sandwich (N i)

lemma gen_apply [Fintype α] (K : Mat ι) (N : α → Mat ι) (U : ℝ) (X : Mat ι) :
    gen K N U X = K*X + X*K - (U:ℂ) • ∑ i, (N i * X * (N i)ᴴ) := by
  simp [gen, LinearMap.sum_apply, sandwich_apply]

lemma ip_self (A : Mat ι) : ip A A = frobSq A := rfl

lemma ip_comm (A B : Mat ι) : ip A B = ip B A := by
  have h := congrArg Complex.re (trace_conjTranspose (Aᴴ * B))
  simpa [ip, Complex.star_def] using h.symm

lemma ip_add_left (A B C : Mat ι) : ip (A+B) C = ip A C + ip B C := by
  simp [ip, Matrix.add_mul]

lemma ip_add_right (A B C : Mat ι) : ip A (B+C) = ip A B + ip A C := by
  simp [ip, Matrix.mul_add]

lemma ip_sub_left (A B C : Mat ι) : ip (A-B) C = ip A C - ip B C := by
  simp [ip, Matrix.sub_mul]

lemma ip_sub_right (A B C : Mat ι) : ip A (B-C) = ip A B - ip A C := by
  simp [ip, Matrix.mul_sub]

lemma ip_psd {X Y : Mat ι} (hX : X.PosSemidef) (hY : Y.PosSemidef) : 0 ≤ ip X Y := by
  classical
  let R := CFC.sqrt Y
  have hr : Rᴴ = R := (CFC.sqrt_nonneg Y).posSemidef.isHermitian.eq
  have he : R*R = Y := CFC.sqrt_mul_sqrt_self _ hY.nonneg
  have h := (Complex.nonneg_iff.mp (hX.conjTranspose_mul_mul_same R).trace_nonneg).1
  rw [hr, trace_mul_cycle, he] at h
  rwa [ip,hX.isHermitian.eq, trace_mul_comm]

end Hubbard.GraphPair.Reflect

/-! ## Canonical anticommutation relations and local norm bounds -/
namespace Hubbard.GraphPair
variable {L : Graph Δ}

def cre (a : Mode L) : Op L where
  toFun ψ S := if a ∈ S then phase a S * ψ (S.erase a) else 0
  map_add' ψ φ := by
    funext S
    simp [mul_add, ite_add_ite]
  map_smul' c ψ := by
    funext S
    simp [mul_ite, mul_left_comm]

def Sector (N : ℕ) (ψ : State L) : Prop := ∀ S, ψ S ≠ 0 → S.card = N

lemma ann_sector {N : ℕ} (a : Mode L) {ψ : State L} (h : Sector N ψ) :
    Sector (N - 1) (ann a ψ) := by
  intro S hS
  by_cases ha : a ∈ S
  · simp [ann_apply, annihilate, ha] at hS
  have hn := h (insert a S) (fun he => hS (by simp [ann_apply, annihilate, he]))
  rw [Finset.card_insert_of_notMem ha] at hn
  omega

lemma ann_eval (a : Mode L) (ψ : State L) (S : Finset (Mode L)) :
    ann a ψ S = if a ∈ S then 0 else phase a S * ψ (insert a S) := rfl

lemma cre_eval (a : Mode L) (ψ : State L) (S : Finset (Mode L)) :
    cre a ψ S = if a ∈ S then phase a S * ψ (S.erase a) else 0 := rfl

-- Inserting or erasing an earlier mode reverses the sign.
lemma phase_ins (a b : Mode L) {S : Finset (Mode L)} (ha : a ∉ S) :
    phase b (insert a S) =
      if modeKey a < modeKey b then -phase b S else phase b S := by
  unfold phase
  rw [Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (Finset.notMem_mono (Finset.filter_subset _ _) ha)]
    simp [pow_succ]
  · rfl

lemma phase_del (a b : Mode L) {S : Finset (Mode L)} (ha : a ∈ S) :
    phase b (S.erase a) =
      if modeKey a < modeKey b then -phase b S else phase b S := by
  have ht := phase_ins a b (Finset.notMem_erase a S)
  rw [Finset.insert_erase ha] at ht
  rw [ht]
  split <;> simp

lemma phase_sq (a : Mode L) (S : Finset (Mode L)) : phase a S * phase a S = 1 := by
  unfold phase
  rw [← mul_pow]
  simp

-- Toggling one occupation is a permutation of all configurations.
def flipOcc (a : Mode L) (S : Finset (Mode L)) : Finset (Mode L) :=
  if a ∈ S then S.erase a else insert a S

lemma flipOcc_invol (a : Mode L) : Function.Involutive (flipOcc a) := by
  intro S
  by_cases ha : a ∈ S <;> simp [flipOcc, ha]

lemma phase_star (a : Mode L) (S : Finset (Mode L)) : star (phase a S) = phase a S := by
  simp [phase, star_pow]

lemma adj_ann (a : Mode L) (ψ φ : State L) :
    overlap (ann a ψ) φ = overlap ψ (cre a φ) := by
  unfold overlap
  apply Fintype.sum_equiv ⟨flipOcc a, flipOcc a, flipOcc_invol a, flipOcc_invol a⟩
  intro S
  change star (ann a ψ S) * φ S = star (ψ (flipOcc a S)) * cre a φ (flipOcc a S)
  by_cases ha : a ∈ S
  · simp [ann_eval, cre_eval, flipOcc, ha]
  · simp [ann_eval, cre_eval, flipOcc, ha, phase_ins _ _ ha,
      star_mul, phase_star, mul_assoc]

lemma adj_cre (a : Mode L) (ψ φ : State L) :
    overlap (cre a ψ) φ = overlap ψ (ann a φ) := by
  have hstar (v w : State L) : star (overlap v w) = overlap w v := by
    simp [overlap, mul_comm]
  rw [← hstar, ← adj_ann, hstar]

lemma ann_nil (a : Mode L) : ann a * ann a = 0 := by
  apply LinearMap.ext
  intro ψ
  funext S
  change ann a (ann a ψ) S = 0
  simp [ann_eval]

lemma cre_nil (a : Mode L) : cre a * cre a = 0 := by
  apply LinearMap.ext
  intro ψ
  funext S
  change cre a (cre a ψ) S = 0
  simp [cre_eval]

lemma car_same (a : Mode L) : ann a * cre a + cre a * ann a = 1 := by
  apply LinearMap.ext
  intro ψ
  funext S
  change ann a (cre a ψ) S + cre a (ann a ψ) S = ψ S
  by_cases ha : a ∈ S
  · simp [ann_eval, cre_eval, ha, phase_del _ _ ha, ← mul_assoc, phase_sq]
  · simp [ann_eval, cre_eval, ha, phase_ins _ _ ha, ← mul_assoc, phase_sq]

lemma ann_cre_norm (a : Mode L) (ψ : State L) :
    overlap (ann a ψ) (ann a ψ) + overlap (cre a ψ) (cre a ψ) = overlap ψ ψ := by
  rw [add_comm, adj_ann, adj_cre]
  change overlap ψ ((ann a * cre a) ψ) + overlap ψ ((cre a * ann a) ψ) = overlap ψ ψ
  have hadd (v w : State L) : overlap ψ v + overlap ψ w = overlap ψ (v + w) := by
    simp [overlap, Finset.sum_add_distrib, mul_add]
  rw [hadd, ← LinearMap.add_apply, car_same, one_apply_eq_self]

lemma nonneg_overlap_re (ψ : State L) : 0 ≤ (overlap ψ ψ).re := by
  rw [overlap, Complex.re_sum]
  apply Finset.sum_nonneg
  intro S _
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

lemma ann_bound (a : Mode L) (ψ : State L) :
    (overlap (ann a ψ) (ann a ψ)).re ≤ (overlap ψ ψ).re := by
  rw [← ann_cre_norm a ψ, Complex.add_re]
  exact le_add_of_nonneg_right (nonneg_overlap_re _)

lemma cre_bound (a : Mode L) (ψ : State L) :
    (overlap (cre a ψ) (cre a ψ)).re ≤ (overlap ψ ψ).re := by
  rw [← ann_cre_norm a ψ, Complex.add_re]
  exact le_add_of_nonneg_left (nonneg_overlap_re _)

lemma modeKey_ne (a b : Mode L) (h : a ≠ b) : modeKey a ≠ modeKey b := by
  intro he
  have hc := toLex.injective he
  exact h (Prod.ext (congrArg Prod.fst hc) (congrArg Prod.snd hc))

lemma phase_swap (a b : Mode L) (h : a ≠ b) (S : Finset (Mode L)) (z : ℂ) :
    phase a S * ((if modeKey a < modeKey b then -phase b S else phase b S) * z) =
    -(phase b S * ((if modeKey b < modeKey a then -phase a S else phase a S) * z)) := by
  rcases lt_or_gt_of_ne (modeKey_ne a b h) with hab | hba
  · simp [hab, not_lt.mpr hab.le, mul_left_comm]
  · simp [hba, not_lt.mpr hba.le, mul_left_comm]

lemma ann_ann (a b : Mode L) (h : a ≠ b) : ann a * ann b = -(ann b * ann a) := by
  apply LinearMap.ext
  intro ψ
  funext S
  change ann a (ann b ψ) S = -ann b (ann a ψ) S
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ann_eval, ha, hb, h, h.symm]
  rw [phase_ins _ _ ha, phase_ins _ _ hb, Finset.insert_comm b a, phase_swap a b h]

lemma ann_cre (a b : Mode L) (h : a ≠ b) : ann a * cre b = -(cre b * ann a) := by
  apply LinearMap.ext
  intro ψ
  funext S
  change ann a (cre b ψ) S = -cre b (ann a ψ) S
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ann_eval, cre_eval, ha, hb, h, h.symm]
  rw [phase_ins _ _ ha, phase_del _ _ hb, Finset.erase_insert_of_ne h, phase_swap a b h]

lemma cre_ann (a b : Mode L) (h : a ≠ b) : cre a * ann b = -(ann b * cre a) := by
  rw [ann_cre b a h.symm, neg_neg]

lemma cre_cre (a b : Mode L) (h : a ≠ b) : cre a * cre b = -(cre b * cre a) := by
  apply LinearMap.ext
  intro ψ
  funext S
  change cre a (cre b ψ) S = -cre b (cre a ψ) S
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [cre_eval, ha, hb, h, h.symm]
  rw [phase_del _ _ ha, phase_del _ _ hb, Finset.erase_right_comm, phase_swap a b h]

end Hubbard.GraphPair

namespace Hubbard.GraphPair
open Finset
variable {L : Graph Δ}

abbrev HopIdx (L : Graph Δ) := Site L × Site L × Spin

def dotR (x y : State L) : ℝ := (overlap x y).re

lemma ov_sum {ι : Type} [Fintype ι] (x : State L) (y : ι → State L) :
    overlap x (∑ i, y i) = ∑ i, overlap x (y i) := by
  simp only [overlap, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma ov_smul (x y : State L) (c : ℂ) : overlap x (c • y) = c * overlap x y := by
  simp [overlap, Finset.mul_sum, mul_left_comm]

lemma ov_add (x y z : State L) : overlap x (y + z) = overlap x y + overlap x z := by
  simp [overlap, mul_add, Finset.sum_add_distrib]

lemma ov_sub (x y z : State L) : overlap x (y - z) = overlap x y - overlap x z := by
  simp [overlap, mul_sub, Finset.sum_sub_distrib]

lemma ov_sum_left {ι : Type} [Fintype ι] (y : ι → State L) (x : State L) :
    overlap (∑ i, y i) x = ∑ i, overlap (y i) x := by
  rw [← ov_flip, ov_sum]
  simp only [Complex.star_def, map_sum]
  exact Fintype.sum_congr _ _ fun _ => ov_flip _ _

lemma ov_smul_left (x y : State L) (c : ℂ) :
    overlap (c • x) y = star c * overlap x y := by
  rw [← ov_flip, ov_smul, star_mul, ov_flip, mul_comm]

lemma dotR_comm (x y : State L) : dotR x y = dotR y x := by
  rw [dotR, dotR, ← ov_flip x, Complex.star_def, Complex.conj_re]

lemma dotR_add (x y z : State L) : dotR x (y + z) = dotR x y + dotR x z := by
  simp [dotR, ov_add]

lemma dotR_rmul (x y : State L) (c : ℝ) : dotR x ((c : ℂ) • y) = c * dotR x y := by
  simp only [dotR, ov_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma dotR_sum {ι : Type} [Fintype ι] (x : State L) (y : ι → State L) :
    dotR x (∑ i, y i) = ∑ i, dotR x (y i) := by
  unfold dotR
  rw [ov_sum]
  exact map_sum Complex.reAddGroupHom _ _

lemma dotR_eq_sum (x : State L) : dotR x x = ∑ S, ‖x S‖ ^ 2 := by
  trans ∑ S, (star (x S) * x S).re
  · exact map_sum Complex.reAddGroupHom _ _
  · simp only [Complex.star_def, mul_comm _ (x _), Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma ov_self (x : State L) : overlap x x = (dotR x x : ℂ) := by
  have he := ov_flip x x
  apply Complex.ext
  · rfl
  · have := congrArg Complex.im he
    simp at this
    simp [show (overlap x x).im = 0 by linarith]

lemma normalized_dot {x : State L} (h : overlap x x = 1) : dotR x x = 1 := by
  simp [dotR, h]

lemma dotR_pos {x : State L} (h : x ≠ 0) : 0 < dotR x x := by
  rw [dotR_eq_sum]
  obtain ⟨S, hS⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨S, Finset.mem_univ _, sq_pos_of_pos
    (norm_pos_iff.mpr hS)⟩

lemma ov_unit_bound {x y : State L} (hx : dotR x x ≤ 1) (hy : dotR y y ≤ 1) :
    ‖overlap x y‖ ≤ 1 := by
  rw [dotR_eq_sum] at hx hy
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ S, (‖x S‖ ^ 2 + ‖y S‖ ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro S _
      rw [Complex.norm_mul, Complex.star_def, Complex.norm_conj]
      nlinarith [sq_nonneg (‖x S‖ - ‖y S‖)]
    _ ≤ 1 := by simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]; linarith

/-- The two disjoint kinds of terms in the Hamiltonian. -/
abbrev HIdx (L : Graph Δ) := Site L ⊕ HopIdx L

def hWeight (U : ℝ) : HIdx L → ℂ
  | .inl _ => U
  | .inr p => ↑(-hopping p.1 p.2.1)

def hTerm : HIdx L → Op L
  | .inl i => (cre (i, 0) * cre (i, 1)) * (ann (i, 1) * ann (i, 0))
  | .inr p => cre (p.1, p.2.2) * ann (p.2.1, p.2.2)

def ham (U : ℝ) : Op L := ∑ p : HIdx L, hWeight U p • hTerm p

lemma sector_sum {ι : Type} [Fintype ι] {N : ℕ} (x : ι → State L)
    (h : ∀ i, Sector N (x i)) : Sector N (∑ i, x i) := by
  intro S hs
  by_contra hn
  apply hs
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by_contra fun hh => hn (h i S hh)

lemma sector_smul {N : ℕ} {x : State L} (h : Sector N x) (c : ℂ) : Sector N (c • x) := by
  exact fun S hs => h S fun he => hs (by simp [he])

end Hubbard.GraphPair

namespace Hubbard.GraphPair

variable {L : Graph Δ}

def Contract (T : Op L) : Prop := ∀ x : State L, dotR (T x) (T x) ≤ dotR x x

lemma Contract.mul {A B : Op L} (hA : Contract A) (hB : Contract B) : Contract (A * B) :=
  fun x => (hA (B x)).trans (hB x)

lemma ann_contract (a : Mode L) : Contract (ann a) := ann_bound a
lemma cre_contract (a : Mode L) : Contract (cre a) := cre_bound a

def bracket (A B : Op L) := A * B - B * A

def number (a : Mode L) : Op L := cre a * ann a

lemma swap_ann_ann (a b : Mode L) : ann a * ann b = -(ann b * ann a) := by
  by_cases h : a = b
  · subst b
    rw [ann_nil, neg_zero]
  · exact ann_ann _ _ h

lemma swap_ann_cre (a b : Mode L) :
    ann a * cre b + cre b * ann a = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst b
    simp [car_same]
  · rw [ann_cre a b h, neg_add_cancel, ite_eq_right h]

lemma swap_product {R : Type} [Ring R] {a b c : R}
    (h : a * c = -(c * a)) : a * (b * c) - b * c * a = (a*b + b*a)*c := by
  rw [add_mul, mul_assoc a b c, mul_assoc b a c, h, mul_neg,
    mul_assoc b c a, sub_eq_add_neg]

lemma ann_bilinear (a b c : Mode L) :
    bracket (ann a) (cre b * ann c) = if a = b then ann c else 0 := by
  rw [bracket, swap_product (swap_ann_ann a c), swap_ann_cre]
  split <;> simp

lemma ann_number_comm (a b : Mode L) (h : a ≠ b) : Commute (ann a) (number b) := by
  exact sub_eq_zero.mp ((ann_bilinear a b b).trans (ite_eq_right h))

lemma swap_product' {R : Type} [Ring R] {a b c : R}
    (h : a * b = -(b * a)) (h' : a * c = -(c * a)) : Commute a (b*c) := by
  change a * (b*c) = b*c*a
  rw [← mul_assoc, h, neg_mul, mul_assoc, h', mul_neg, neg_neg, mul_assoc]

lemma cre_number_comm (a b : Mode L) (h : a ≠ b) : Commute (cre a) (number b) :=
  swap_product' (cre_cre _ _ h) (cre_ann _ _ h)

lemma number_comm (a b : Mode L) : Commute (number a) (number b) := by
  by_cases h : a = b
  · subst b
    exact Commute.refl _
  · exact (cre_number_comm a b h).mul_left (ann_number_comm a b h)

lemma adj_number (a : Mode L) (x y : State L) : overlap (number a x) y = overlap x (number a y) := by
  simp only [number, mul_apply_eq_comp, adj_cre, adj_ann]

lemma hTerm_number (i : Site L) :
    hTerm (.inl i) = number (i,0) * number (i,1) := by
  change (cre (i,0) * cre (i,1)) * (ann (i,1) * ann (i,0)) = _
  rw [mul_assoc, ← mul_assoc (cre (i,1))]
  change cre (i,0) * (number (i,1) * ann (i,0)) = _
  rw [(ann_number_comm (i,0) (i,1) (by simp)).symm.eq, ← mul_assoc]
  rfl

end Hubbard.GraphPair

/-! ## Fixed particle number and the ground-state equation -/
namespace Hubbard.GraphPair
variable {L : Graph Δ}

lemma ham_form (U : ℝ) (x y : State L) :
    dotR x (ham U y) =
      U * (∑ i, dotR (ann (i, 1) (ann (i, 0) x)) (ann (i, 1) (ann (i, 0) y))) -
      ∑ i : Site L, ∑ j : Site L, ∑ s : Spin,
        hopping i j * dotR (ann (i, s) x) (ann (j, s) y) := by
  rw [ham, LinearMap.sum_apply, dotR_sum, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, hTerm, hWeight, LinearMap.smul_apply, dotR_rmul,
    mul_apply_eq_comp, neg_mul, Finset.sum_neg_distrib, Finset.mul_sum, sub_eq_add_neg]
  simp only [dotR, ← adj_ann]

lemma ham_energy (U : ℝ) (x : State L) : dotR x (ham U x) = energy U x := by
  rw [ham_form]
  rfl

lemma hopping_symm (i j : Site L) : hopping i j = hopping j i := by
  unfold hopping
  simp only [L.symm i j]

lemma ham_symm (U : ℝ) (x y : State L) :
    dotR x (ham U y) = dotR y (ham U x) := by
  rw [ham_form, ham_form]
  apply congrArg₂ (· - ·)
  · apply congrArg (U * ·)
    apply Fintype.sum_congr
    intro i
    exact dotR_comm _ _
  · rw [Finset.sum_comm]
    apply Fintype.sum_congr
    intro i
    apply Fintype.sum_congr
    intro j
    apply Fintype.sum_congr
    intro s
    exact congrArg₂ (· * ·) (hopping_symm j i) (dotR_comm _ _)

end Hubbard.GraphPair

namespace Hubbard.GraphPair

variable {L : Graph Δ}

def unitState (x : State L) : State L := (↑((Real.sqrt (dotR x x))⁻¹ : ℝ) : ℂ) • x

lemma unit_sector {N : ℕ} {x : State L} (h : Sector N x) : Sector N (unitState x) := by
  exact sector_smul h _

lemma dot_scale_left (x y : State L) (c : ℝ) :
    dotR ((c : ℂ) • x) y = c * dotR x y := by
  rw [dotR_comm, dotR_rmul, dotR_comm]

lemma dot_scale_pair (x y : State L) (c : ℝ) (hc : 0 < c) :
    dotR ((↑((Real.sqrt c)⁻¹ : ℝ) : ℂ) • x) ((↑((Real.sqrt c)⁻¹ : ℝ) : ℂ) • y) =
      dotR x y / c := by
  rw [dot_scale_left, dotR_rmul, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hc.le,
    div_eq_mul_inv, mul_comm]

lemma unit_overlap {x : State L} (h : 0 < dotR x x) :
    overlap (unitState x) (unitState x) = 1 := by
  rw [ov_self, unitState, dot_scale_pair x x _ h, div_self h.ne', Complex.ofReal_one]

lemma unit_energy (U : ℝ) {x : State L} (h : 0 < dotR x x) :
    energy U (unitState x) = energy U x / dotR x x := by
  rw [← ham_energy, unitState, map_smul, dot_scale_pair _ _ _ h, ham_energy]

lemma ground_bound {U : ℝ} {x y : State L} (hx : GroundState U x)
    (hy : Sector L.n y) :
    energy U x * dotR y y ≤ dotR y (ham U y) := by
  by_cases hy0 : y = 0
  · simp [hy0, dotR, overlap]
  have h := hx.2 (unitState y) ⟨unit_overlap (dotR_pos hy0), unit_sector hy⟩
  rw [unit_energy U (dotR_pos hy0)] at h
  rw [ham_energy]
  exact (le_div_iff₀ (dotR_pos hy0)).mp h

lemma add_sector {N : ℕ} {x y : State L} (hx : Sector N x) (hy : Sector N y) :
    Sector N (x + y) := by
  intro S hs
  by_cases h : x S = 0
  · exact hy S (fun hy' => hs (by simp [h, hy']))
  · exact hx S h

lemma dot_add_left (x y z : State L) : dotR (x + y) z = dotR x z + dotR y z := by
  rw [dotR_comm, dotR_add, dotR_comm z x, dotR_comm z y]

/-- At fixed particle number a minimizer is stationary along every tangent
direction. In the shifted quadratic form the coefficient of t² vanishes,
so nonnegativity on the entire real line forces the linear term to vanish. -/
lemma stationary {U : ℝ} {x y : State L} (hx : GroundState U x)
    (hy : Sector L.n y) :
    dotR y (ham U x) = energy U x * dotR y x := by
  let E := energy U x
  let b := dotR y (ham U x) - E * dotR y x
  let c := dotR y (ham U y) - E * dotR y y
  have hn : ∀ t : ℝ, 0 ≤ c + t * (2 * b) := by
    intro t
    have h := ground_bound hx (add_sector hy (sector_smul hx.1.2 (t : ℂ)))
    simp only [map_add, map_smul, dotR_add, dot_add_left, dot_scale_left, dotR_rmul,
      normalized_dot hx.1.1, ham_symm U x y, ham_energy U x, dotR_comm x y] at h
    unfold c b E
    linarith
  apply sub_eq_zero.mp
  change b = 0
  by_contra hb
  have h := hn ((-c - 1) / (2 * b))
  rw [div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hb)] at h
  linarith

end Hubbard.GraphPair

namespace Hubbard.GraphPair

variable {L : Graph Δ}

def doubles (S : Finset (Mode L)) : Finset (Site L) :=
  Finset.univ.filter fun i => (i,0) ∈ S ∧ (i,1) ∈ S

end Hubbard.GraphPair

namespace Hubbard.GraphPair
variable {L : Graph Δ}

lemma number_apply (a : Mode L) (x : State L) (S : Finset (Mode L)) :
    cre a (ann a x) S = if a ∈ S then x S else 0 := by
  change (if a ∈ S then phase a S * (if a ∈ S.erase a then 0 else
    phase a (S.erase a) * x (insert a (S.erase a))) else 0) = _
  have he : phase a (S.erase a) = phase a S := by
    unfold phase
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp)]
  by_cases ha : a ∈ S
  · rw [ite_eq_left ha, ite_eq_right (Finset.notMem_erase _ _), he, Finset.insert_erase ha,
      ← mul_assoc, ite_eq_left ha]
    unfold phase
    rw [← mul_pow]
    simp
  · simp [ha]

lemma interaction_apply (i : Site L) (x : State L) (S : Finset (Mode L)) :
    hTerm (.inl i) x S = if i ∈ doubles S then x S else 0 := by
  simp only [hTerm, mul_apply_eq_comp]
  change (if (i,0) ∈ S then phase (i,0) S *
    cre (i,1) (ann (i,1) (ann (i,0) x)) (S.erase (i,0)) else 0) = _
  have hh := number_apply (i,0) x S
  change (if (i,0) ∈ S then phase (i,0) S * ann (i,0) x (S.erase (i,0)) else 0) = _ at hh
  rw [number_apply]
  by_cases h : (i,1) ∈ S
  · simpa [doubles, h] using hh
  · simp [doubles, h]

def doubleCount (x : State L) : State L := fun S => ((doubles S).card : ℂ) * x S

lemma ham_split (U : ℝ) (x : State L) :
    ham U x = ham 0 x + (U : ℂ) • doubleCount x := by
  funext S
  rw [ham, ham, Fintype.sum_sum_type, Fintype.sum_sum_type, LinearMap.add_apply, LinearMap.add_apply]
  simp only [LinearMap.sum_apply, Pi.add_apply, Finset.sum_apply,
    LinearMap.smul_apply, Pi.smul_apply, hWeight, interaction_apply, smul_eq_mul, mul_ite,
    Complex.ofReal_zero, mul_zero, zero_mul, ite_self, Finset.sum_const_zero, zero_add,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, doubleCount]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  ring

lemma sector_hop {N : ℕ} (a b : Mode L) {x : State L} (h : Sector N x) :
    Sector N (cre a (ann b x)) := by
  intro S hs
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ S.erase a
    · simp [cre, ann_apply, annihilate, hb] at hs
    have hu := h (insert b (S.erase a)) (fun he => hs (by simp [cre, ann_apply, annihilate, he]))
    rw [Finset.card_insert_of_notMem hb, Finset.card_erase_add_one ha] at hu
    exact hu
  · simp [cre, ha] at hs

lemma ham_sector {N : ℕ} (U : ℝ) {x : State L} (h : Sector N x) :
    Sector N (ham U x) := by
  simp only [ham, LinearMap.sum_apply, LinearMap.smul_apply]
  apply sector_sum
  intro p
  apply sector_smul
  cases p with
  | inl i =>
    intro S hs
    exact h S (fun he => hs (by simp [interaction_apply, he]))
  | inr p => exact sector_hop _ _ h

theorem ground_eigen {U : ℝ} {x : State L} (hx : GroundState U x) :
    ham U x = (energy U x : ℂ) • x := by
  let y := ham U x - (energy U x : ℂ) • x
  have hy : Sector L.n y := by
    intro S hs
    by_cases h : x S = 0
    · exact ham_sector U hx.1.2 S (fun he => hs (by simp [y, h, he]))
    · exact hx.1.2 S h
  have hz : dotR y y = 0 := by
    change dotR y (ham U x - (energy U x : ℂ) • x) = 0
    rw [dotR, ov_sub, Complex.sub_re]
    exact sub_eq_zero.mpr ((stationary hx hy).trans (dotR_rmul _ _ _).symm)
  exact sub_eq_zero.mp (show y = 0 from by_contra fun h => (dotR_pos h).ne' hz)

end Hubbard.GraphPair

namespace Hubbard.GraphPair
variable {L : Graph Δ}

def checker (i : Site L) : ℝ := if L.color i then -1 else 1

lemma checker_sq (i : Site L) : checker i ^ 2 = 1 := by
  unfold checker
  split <;> norm_num

lemma checker_edge (hL : L.Bipartite) {i j : Site L} (h : hopping i j ≠ 0) :
    checker i = -checker j := by
  have hn := hL i j (by simpa [hopping] using h)
  unfold checker
  cases hi : L.color i <;> cases hj : L.color j <;> simp_all

def totalN (L : Graph Δ) : Op L := ∑ a : Mode L, number a

def grand (U : ℝ) : Op L := ham U - ((U/2:ℝ):ℂ) • totalN L

abbrev SpinSet (L : Graph Δ) := Finset (Site L)

def occVal (i : Site L) (a : SpinSet L) : ℝ := if i ∈ a then 1 else 0

lemma number_diag (a : Mode L) (x : State L) (S : Finset (Mode L)) :
    number a x S = if a ∈ S then x S else 0 := by
  change (if a ∈ S then phase a S * (if a ∈ S.erase a then 0 else
    phase a (S.erase a) * x (insert a (S.erase a))) else 0) = _
  have he : phase a (S.erase a) = phase a S := by
    unfold phase
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp)]
  by_cases ha : a ∈ S
  · rw [ite_eq_left ha, ite_eq_right (Finset.notMem_erase _ _), he, Finset.insert_erase ha,
      ← mul_assoc, ite_eq_left ha]
    unfold phase
    rw [← mul_pow]
    simp
  · simp [ha]

lemma totalN_apply (x : State L) (S : Finset (Mode L)) :
    totalN L x S = (S.card:ℂ) * x S := by
  rw [totalN, LinearMap.sum_apply, Finset.sum_apply]
  simp only [number_diag, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

end Hubbard.GraphPair

/-! ## Occupation matrices for up particles and down holes -/
namespace Hubbard.GraphPair.SpinBasis
open Finset
variable {L : Graph Δ}

def tag (s : Spin) : Site L ↪ Mode L := ⟨fun i => (i,s), fun _ _ h => congrArg Prod.fst h⟩

@[simp] lemma tag_apply (s : Spin) (i : Site L) : tag s i = (i,s) := rfl

def config (a b : SpinSet L) : Finset (Mode L) :=
  a.map (tag 0) ∪ bᶜ.map (tag 1)

@[simp] lemma up_mem (i : Site L) (a b : SpinSet L) : (i,0) ∈ config a b ↔ i ∈ a := by
  simp [config, mem_map, -Prod.exists]

@[simp] lemma down_mem (i : Site L) (a b : SpinSet L) : (i,1) ∈ config a b ↔ i ∉ b := by
  simp [config, mem_map, -Prod.exists]

lemma tagged_disjoint (a b : SpinSet L) :
    Disjoint (a.map (tag 0)) (b.map (tag 1)) := by
  rw [disjoint_left]
  rintro p hp hq
  obtain ⟨i, _, rfl⟩ := mem_map.mp hp
  obtain ⟨j, _, he⟩ := mem_map.mp hq
  have : (1 : Spin) = 0 := congrArg Prod.snd he
  exact one_ne_zero this

lemma config_card (a b : SpinSet L) : (config a b).card = a.card + bᶜ.card := by
  rw [config, card_union_of_disjoint (tagged_disjoint _ _), card_map, card_map]

lemma diag_card (a : SpinSet L) : (config a a).card = L.n := by
  rw [config_card, card_add_card_compl]
  simp [Site]

def configEquiv (L : Graph Δ) : SpinSet L × SpinSet L ≃ Finset (Mode L) where
  toFun p := config p.1 p.2
  invFun S := (univ.filter (fun i => (i,0) ∈ S), univ.filter (fun i => (i,1) ∉ S))
  left_inv := by
    rintro ⟨a,b⟩
    exact Prod.ext (Finset.ext fun i => by simp) (Finset.ext fun i => by simp)
  right_inv := by
    intro S
    ext ⟨i,s⟩
    have hs : s = 0 ∨ s = 1 := (by decide : ∀ s : Spin, s = 0 ∨ s = 1) s
    rcases hs with rfl | rfl <;> simp

lemma config_insert_up (a b : SpinSet L) (i : Site L) :
    config (insert i a) b = insert (i,0) (config a b) := by
  simp [config, map_insert, insert_union]

lemma config_insert_hole (a b : SpinSet L) (i : Site L) :
    config a (insert i b) = (config a b).erase (i,1) := by
  ext ⟨j,s⟩
  have hs : s = 0 ∨ s = 1 := (by decide : ∀ s : Spin, s = 0 ∨ s = 1) s
  rcases hs with rfl | rfl <;> simp

def signAt (a : SpinSet L) (i : Site L) : ℂ :=
  ∏ j ∈ a, if j < i then (-1 : ℂ) else 1

lemma signAt_sq (a : SpinSet L) (i : Site L) : signAt a i * signAt a i = 1 := by
  unfold signAt
  rw [← prod_mul_distrib]
  exact prod_eq_one fun j _ => by split <;> simp

@[simp] lemma signAt_star (a : SpinSet L) (i : Site L) : star (signAt a i) = signAt a i := by
  rw [signAt, star_prod]
  exact prod_congr rfl fun j _ => by split <;> simp

lemma signAt_insert (a : SpinSet L) (i : Site L) : signAt (insert i a) i = signAt a i := by
  by_cases h : i ∈ a
  · rw [insert_eq_of_mem h]
  · simp [signAt, prod_insert h]

lemma signAt_compl (a : SpinSet L) (i : Site L) :
    signAt univ i = signAt a i * signAt aᶜ i :=
  (prod_mul_prod_compl a _).symm

lemma phase_product (i : Site L) (s : Spin) (a b : SpinSet L) :
    phase (i,s) (config a b) =
      (∏ j ∈ a, if modeKey (j,0) < modeKey (i,s) then (-1 : ℂ) else 1) *
      ∏ j ∈ bᶜ, if modeKey (j,1) < modeKey (i,s) then (-1 : ℂ) else 1 := by
  rw [phase, ← prod_const, prod_filter, config, prod_union (tagged_disjoint _ _),
    prod_map, prod_map]
  rfl

lemma phase_up (i : Site L) (a b : SpinSet L) :
    phase (i,0) (config a b) = signAt a i * signAt bᶜ i := by
  have he (j : Site L) (s : Spin) : modeKey (j,s) < modeKey (i,0) ↔ j < i := by
    rw [Prod.Lex.lt_iff]
    change j < i ∨ _ ∧ s < 0 ↔ _
    simp
  rw [phase_product]
  simp only [signAt, he]

lemma phase_down (i : Site L) (a b : SpinSet L) :
    phase (i,1) (config a b) =
      (∏ j ∈ a, if i < j then (1 : ℂ) else -1) * signAt bᶜ i := by
  have he (j : Site L) : modeKey (j,1) < modeKey (i,1) ↔ j < i := by
    rw [Prod.Lex.lt_iff]
    change j < i ∨ _ ∧ (1 : Spin) < 1 ↔ _
    simp
  have hf (j : Site L) : modeKey (j,0) < modeKey (i,1) ↔ ¬ i < j := by
    rw [Prod.Lex.lt_iff]
    change j < i ∨ j = i ∧ (0 : Spin) < 1 ↔ _
    rw [not_lt, le_iff_lt_or_eq]
    simp
  rw [phase_product]
  simp only [signAt, he, hf, ite_not]

lemma phase_up_ins (a b : SpinSet L) (i : Site L) :
    phase (i,0) (config (insert i a) b) = phase (i,0) (config a b) := by
  rw [phase_up, phase_up, signAt_insert]

lemma phase_down_ins (a b : SpinSet L) (i : Site L) :
    phase (i,1) (config a (insert i b)) = phase (i,1) (config a b) := by
  rw [phase_down, phase_down, compl_insert]
  by_cases h : i ∈ bᶜ
  · rw [← signAt_insert (bᶜ.erase i), insert_erase h]
  · rw [erase_eq_of_notMem h]

lemma phase_square (i : Mode L) (S : Finset (Mode L)) : phase i S * phase i S = 1 := by
  unfold phase
  rw [← mul_pow]
  simp

def gauge (a b : SpinSet L) : ℂ :=
  (∏ j ∈ a, signAt bᶜ j) * ∏ j ∈ b, signAt univ j * (checker j : ℂ)

def downSign (a : SpinSet L) (i : Site L) : ℂ := (-1 : ℂ) ^ a.card * (checker i : ℂ)

lemma checker_mul (i : Site L) : (checker i : ℂ) * checker i = 1 := by
  rw [← Complex.ofReal_mul, ← sq, checker_sq, Complex.ofReal_one]

lemma downSign_sq (a : SpinSet L) (i : Site L) : downSign a i * downSign a i = 1 := by
  rw [downSign, mul_mul_mul_comm, checker_mul, ← mul_pow]
  simp

lemma gauge_star (a b : SpinSet L) : star (gauge a b) = gauge a b := by
  have hc (j : Site L) : star (checker j : ℂ) = checker j := Complex.conj_ofReal _
  simp only [gauge, star_prod, star_mul, signAt_star, hc, mul_comm]

lemma gauge_sq (a b : SpinSet L) : gauge a b * gauge a b = 1 := by
  rw [gauge, mul_mul_mul_comm, ← prod_mul_distrib, ← prod_mul_distrib]
  simp only [signAt_sq, prod_const_one, one_mul]
  apply prod_eq_one
  intro i _
  rw [mul_mul_mul_comm, signAt_sq, checker_mul, mul_one]

lemma gauge_insert_up {a : SpinSet L} (b : SpinSet L) {i : Site L} (hi : i ∉ a) :
    gauge (insert i a) b = phase (i,0) (config a b) * signAt a i * gauge a b := by
  rw [phase_up, mul_right_comm (signAt a i), signAt_sq, one_mul, gauge, gauge,
    prod_insert hi, mul_assoc]

lemma signAt_compl_insert {b : SpinSet L} {i : Site L} (hi : i ∉ b) (j : Site L) :
    signAt (insert i b)ᶜ j = (if i < j then -1 else 1) * signAt bᶜ j := by
  have h : i ∈ bᶜ := mem_compl.mpr hi
  rw [compl_insert]
  have he := prod_insert (f := fun k => if k < j then (-1 : ℂ) else 1)
    (notMem_erase i bᶜ)
  rw [insert_erase h] at he
  unfold signAt
  rw [he, ← mul_assoc]
  split <;> simp

lemma gauge_insert_hole (a : SpinSet L) {b : SpinSet L} {i : Site L} (hi : i ∉ b) :
    gauge a (insert i b) =
      phase (i,1) (config a b) * signAt b i * downSign a i * gauge a b := by
  have htail :
      (∏ j ∈ a, if i < j then (-1 : ℂ) else 1) =
        (∏ j ∈ a, if i < j then (1 : ℂ) else -1) * (-1 : ℂ) ^ a.card := by
    rw [← prod_const, ← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    split <;> simp
  rw [gauge, gauge, phase_down, downSign, prod_insert hi, signAt_compl b]
  simp only [signAt_compl_insert hi, prod_mul_distrib, htail]
  ring

end Hubbard.GraphPair.SpinBasis

namespace Hubbard.GraphPair.SpinBasis
open Finset
open scoped Matrix
variable {L : Graph Δ}

abbrev Coeff (L : Graph Δ) := Matrix (SpinSet L) (SpinSet L) ℂ

def transform (L : Graph Δ) : State L ≃ₗ[ℂ] Coeff L where
  toFun x := Matrix.of fun a b => gauge a b * x (config a b)
  invFun M S :=
    let p := (configEquiv L).symm S
    gauge p.1 p.2 * M p.1 p.2
  map_add' x y := by
    apply Matrix.ext
    intro a b
    exact mul_add _ _ _
  map_smul' c x := by
    apply Matrix.ext
    intro a b
    exact mul_left_comm _ _ _
  left_inv x := by
    funext S
    obtain ⟨⟨a,b⟩, rfl⟩ := (configEquiv L).surjective S
    simp only [Equiv.symm_apply_apply, Matrix.of_apply, ← mul_assoc, gauge_sq, one_mul]
    rfl
  right_inv M := by
    apply Matrix.ext
    intro a b
    change gauge a b * (gauge ((configEquiv L).symm (configEquiv L (a,b))).1
      ((configEquiv L).symm (configEquiv L (a,b))).2 * _) = _
    simp only [Equiv.symm_apply_apply]
    change gauge a b * (gauge a b * M ((configEquiv L).symm (configEquiv L (a,b))).1
      ((configEquiv L).symm (configEquiv L (a,b))).2) = _
    rw [Equiv.symm_apply_apply, ← mul_assoc, gauge_sq, one_mul]

lemma transform_apply (x : State L) (a b : SpinSet L) :
    transform L x a b = gauge a b * x (config a b) := rfl

lemma transform_overlap (x y : State L) :
    overlap x y = ∑ a, ∑ b, star (transform L x a b) * transform L y a b := by
  rw [overlap, ← Equiv.sum_comp (configEquiv L), Fintype.sum_prod_type]
  apply Fintype.sum_congr
  intro a
  apply Fintype.sum_congr
  intro b
  rw [transform_apply, transform_apply, star_mul, gauge_star,
    mul_assoc, ← mul_assoc (gauge a b), gauge_sq, one_mul]
  rfl

lemma transform_diag (x : State L) (a : SpinSet L) (h : transform L x a a ≠ 0) :
    ∃ S : Finset (Mode L), S.card = L.n ∧ x S ≠ 0 :=
  ⟨config a a, diag_card a, fun he => h (by rw [transform_apply, he, mul_zero])⟩

def oneAnn (i : Site L) : Coeff L :=
  Matrix.of fun a b => if i ∈ a then 0 else if insert i a = b then signAt a i else 0

lemma oneAnn_apply (i : Site L) (a b : SpinSet L) :
    oneAnn i a b = if i ∈ a then 0 else if insert i a = b then signAt a i else 0 := rfl

lemma oneAnn_real (i : Site L) (a b : SpinSet L) : star (oneAnn i a b) = oneAnn i a b := by
  rw [oneAnn_apply]
  split_ifs <;> simp only [star_zero, signAt_star]

lemma oneAnn_adj (i : Site L) (a b : SpinSet L) :
    oneAnn i b a = if i ∈ a then (if a.erase i = b then signAt a i else 0) else 0 := by
  rw [oneAnn_apply]
  by_cases ha : i ∈ a
  · rw [ite_eq_left ha]
    by_cases h : a.erase i = b
    · subst b
      rw [ite_eq_right (notMem_erase i a), insert_erase ha, ite_eq_left rfl, ite_eq_left rfl,
        ← signAt_insert (a.erase i), insert_erase ha]
    rw [ite_eq_right h]
    split
    · rfl
    next hi =>
      apply ite_eq_right
      intro he
      exact h (by rw [← he, erase_insert hi])
  · rw [ite_eq_right ha]
    have hn : insert i b ≠ a := by rintro rfl; exact ha (mem_insert_self _ _)
    simp [hn]

lemma oneAnn_mul (i : Site L) (C : Coeff L) (a b : SpinSet L) :
    (oneAnn i * C) a b = if i ∈ a then 0 else signAt a i * C (insert i a) b := by
  rw [Matrix.mul_apply]
  by_cases h : i ∈ a <;> simp [oneAnn_apply, h, ite_mul]

lemma oneCre_mul (i : Site L) (C : Coeff L) (a b : SpinSet L) :
    ((oneAnn i)ᴴ * C) a b = if i ∈ a then signAt a i * C (a.erase i) b else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, oneAnn_real]
  simp only [oneAnn_adj i a]
  by_cases h : i ∈ a <;> simp [h, ite_mul]

lemma mul_oneAnn (i : Site L) (C : Coeff L) (a b : SpinSet L) :
    (C * oneAnn i) a b = if i ∈ b then signAt b i * C a (b.erase i) else 0 := by
  rw [Matrix.mul_apply]
  simp only [oneAnn_adj i b]
  by_cases h : i ∈ b <;> simp [h, mul_ite, mul_comm]

lemma mul_oneCre (i : Site L) (C : Coeff L) (a b : SpinSet L) :
    (C * (oneAnn i)ᴴ) a b = if i ∈ b then 0 else signAt b i * C a (insert i b) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, oneAnn_real]
  simp only [oneAnn_apply]
  by_cases h : i ∈ b <;> simp [h, mul_ite, mul_comm]

lemma ann_eval (m : Mode L) (x : State L) (S : Finset (Mode L)) :
    ann m x S = if m ∈ S then 0 else phase m S * x (insert m S) := rfl

lemma cre_eval (m : Mode L) (x : State L) (S : Finset (Mode L)) :
    cre m x S = if m ∈ S then phase m S * x (S.erase m) else 0 := rfl

lemma up_ann (i : Site L) (x : State L) :
    transform L (ann (i,0) x) = oneAnn i * transform L x := by
  apply Matrix.ext
  intro a b
  rw [oneAnn_mul, transform_apply, ann_eval]
  by_cases h : i ∈ a
  · simp [h]
  rw [ite_eq_right (mt (up_mem _ _ _).mp h), ite_eq_right h, ← config_insert_up,
    transform_apply, gauge_insert_up _ h]
  calc
    _ = (signAt a i * signAt a i) * (gauge a b * (phase (i,0) (config a b) *
          x (config (insert i a) b))) := by rw [signAt_sq, one_mul]
    _ = _ := by ring

lemma up_cre (i : Site L) (x : State L) :
    transform L (cre (i,0) x) = (oneAnn i)ᴴ * transform L x := by
  apply Matrix.ext
  intro a b
  rw [oneCre_mul, transform_apply, cre_eval]
  by_cases h : i ∈ a
  · obtain ⟨a, ha, rfl⟩ : ∃ t : SpinSet L, i ∉ t ∧ a = insert i t :=
      ⟨a.erase i, notMem_erase _ _, (insert_erase h).symm⟩
    rw [ite_eq_left ((up_mem _ _ _).mpr h), ite_eq_left h, erase_insert ha,
      phase_up_ins, gauge_insert_up _ ha, config_insert_up, erase_insert
        (mt (up_mem _ _ _).mp ha), transform_apply, signAt_insert]
    calc
      _ = (phase (i,0) (config a b) * phase (i,0) (config a b)) *
            (signAt a i * (gauge a b * x (config a b))) := by ring
      _ = _ := by rw [phase_square, one_mul]
  · simp [h]

lemma down_cre (i : Site L) (x : State L) (a b : SpinSet L) :
    transform L (cre (i,1) x) a b = downSign a i * (transform L x * (oneAnn i)ᴴ) a b := by
  rw [mul_oneCre, transform_apply, cre_eval]
  by_cases h : i ∈ b
  · simp [h]
  rw [ite_eq_left ((down_mem _ _ _).mpr h), ite_eq_right h, ← config_insert_hole,
    transform_apply, gauge_insert_hole _ h]
  calc
    _ = (signAt b i * signAt b i) * (downSign a i * downSign a i) *
        (gauge a b * (phase (i,1) (config a b) * x (config a (insert i b)))) := by
          rw [signAt_sq, downSign_sq, mul_one, one_mul]
    _ = _ := by ring

lemma down_ann (i : Site L) (x : State L) (a b : SpinSet L) :
    transform L (ann (i,1) x) a b = downSign a i * (transform L x * oneAnn i) a b := by
  rw [mul_oneAnn, transform_apply, ann_eval]
  by_cases h : i ∈ b
  · obtain ⟨b, hb, rfl⟩ : ∃ t : SpinSet L, i ∉ t ∧ b = insert i t :=
      ⟨b.erase i, notMem_erase _ _, (insert_erase h).symm⟩
    rw [ite_eq_right (mt (down_mem _ _ _).mp (not_not.mpr h)), ite_eq_left h,
      erase_insert hb, phase_down_ins, gauge_insert_hole _ hb, config_insert_hole,
      insert_erase ((down_mem _ _ _).mpr hb), transform_apply, signAt_insert]
    calc
      _ = (phase (i,1) (config a b) * phase (i,1) (config a b)) *
            (downSign a i * (signAt b i * (gauge a b * x (config a b)))) := by ring
      _ = _ := by rw [phase_square, one_mul]
  · simp [h]

lemma up_hop (i j : Site L) (x : State L) :
    transform L ((cre (i,0) * ann (j,0)) x) = ((oneAnn i)ᴴ * oneAnn j) * transform L x := by
  rw [mul_apply_eq_comp, up_cre, up_ann, Matrix.mul_assoc]

lemma down_hop (hL : L.Bipartite) {i j : Site L} (h : hopping i j ≠ 0) (x : State L) :
    transform L ((cre (i,1) * ann (j,1)) x) = transform L x * ((oneAnn i)ᴴ * oneAnn j) := by
  have hn : (i, (1 : Spin)) ≠ (j,1) := by
    intro he
    have hij := congrArg Prod.fst he
    change i = j at hij
    subst i
    exact h (by simp [hopping, show j ∉ L.adj j from fun hh => hL j j hh rfl])
  rw [cre_ann _ _ hn, LinearMap.neg_apply, map_neg, mul_apply_eq_comp, ← Matrix.mul_assoc]
  apply Matrix.ext
  intro a b
  have hs : downSign a j * downSign a i = -1 := by
    have he : downSign a i = -downSign a j := by
      rw [downSign, downSign, checker_edge hL h, Complex.ofReal_neg, mul_neg]
    rw [he, mul_neg, downSign_sq]
  rw [Matrix.neg_apply, down_ann, Matrix.mul_apply, Matrix.mul_apply]
  simp only [down_cre, mul_assoc, ← Finset.mul_sum]
  rw [← mul_assoc, hs, neg_one_mul, neg_neg]

end Hubbard.GraphPair.SpinBasis

namespace Hubbard.GraphPair
variable {L : Graph Δ}

namespace SpinBasis
open Finset
open scoped Matrix

def kinetic (L : Graph Δ) : Coeff L :=
  ∑ i : Site L, ∑ j : Site L, ((-hopping i j : ℝ) : ℂ) • ((oneAnn i)ᴴ * oneAnn j)

lemma kinetic_hermitian (L : Graph Δ) : (kinetic L).IsHermitian := by
  rw [Matrix.IsHermitian, kinetic]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal]
  rw [sum_comm]
  apply Fintype.sum_congr
  intro i
  apply Fintype.sum_congr
  intro j
  rw [hopping_symm j i]

lemma transform_kinetic (hL : L.Bipartite) (x : State L) :
    transform L (ham 0 x) = kinetic L * transform L x + transform L x * kinetic L := by
  rw [ham, Fintype.sum_sum_type]
  simp only [hWeight, Complex.ofReal_zero, zero_smul, sum_const_zero, zero_add,
    Fintype.sum_prod_type (α₁ := Site L), Fin.sum_univ_two, hTerm, LinearMap.sum_apply,
    LinearMap.add_apply, LinearMap.smul_apply, map_sum, map_add, map_smul,
    kinetic, sum_mul, mul_sum, ← sum_add_distrib]
  apply Fintype.sum_congr
  intro i
  apply Fintype.sum_congr
  intro j
  by_cases h : hopping i j = 0
  · simp [h]
  rw [up_hop, down_hop hL h, smul_mul_assoc, mul_smul_comm]

lemma card_sum (a : SpinSet L) :
    (a.card : ℝ) = ∑ i, if i ∈ a then (1 : ℝ) else 0 := by
  simp [sum_ite_mem]

lemma count_diff (a b : SpinSet L) :
    2 * ((doubles (config a b)).card : ℝ) - (config a b).card =
      (∑ i, (occVal i a - occVal i b)^2) - (L.n:ℝ) := by
  have he : (L.n:ℝ) = ∑ _ : Site L, (1:ℝ) := by simp [Site]
  rw [config_card, Nat.cast_add, card_sum, card_sum, card_sum, he, mul_sum,
    ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  apply Fintype.sum_congr
  intro i
  by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;>
    norm_num [doubles, occVal, ha, hb]

lemma transform_grand (hL : L.Bipartite) (U : ℝ) (x : State L) (a b : SpinSet L) :
    transform L (grand U x) a b = (kinetic L * transform L x + transform L x * kinetic L) a b +
      ((U/2 * ((∑ i, (occVal i a - occVal i b)^2) - (L.n:ℝ)) : ℝ) : ℂ) *
        transform L x a b := by
  rw [grand, LinearMap.sub_apply, LinearMap.smul_apply, ham_split, map_sub, map_add, map_smul,
    map_smul, transform_kinetic hL, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, transform_apply (doubleCount x),
    transform_apply (totalN L x), doubleCount, totalN_apply, transform_apply, ← count_diff]
  push_cast
  ring

end SpinBasis

end Hubbard.GraphPair
