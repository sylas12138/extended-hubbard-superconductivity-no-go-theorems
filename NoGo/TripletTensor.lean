module
public import NoGo.TripletFields
@[expose] public section

/-!
# PR 110 §6. Symmetric triplet pairs, reflected rank-4 tensor, and polar bound

We represent spin-1 pairs by the symmetric two-index spinor tensor `tripOp`
and the reflected neutral observable by the full four-index tensor `refOp`.
This avoids Clebsch–Gordan coefficients while preserving exact SU(2) unitarity,
and matches `quartic_uniform` directly on the equal-spin `(0, 0)` component.
-/

noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Matrix Finset SpinBasis SpinBound Rotation
open scoped ComplexOrder
variable {Δ r m : ℕ} {G : Graph Δ} {S : Frame} {W : Op G}

abbrev Quad := Index × Index

def ColUnit {J : Type} [Fintype J] [DecidableEq J] (U : J → J → ℂ) : Prop :=
  ∀ j k, (∑ i, star (U i j) * U i k) = if j = k then 1 else 0

lemma ColUnit.frame (S : Frame) : ColUnit S.entry := S.column

lemma ColUnit.prod {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    {U : J → J → ℂ} {V : K → K → ℂ} (hu : ColUnit U) (hv : ColUnit V) :
    ColUnit (prodCoeff U V) := by
  intro j k
  rw [Fintype.sum_prod_type]
  have h : (∑ a, ∑ b, star (prodCoeff U V (a, b) j) * prodCoeff U V (a, b) k) =
      (∑ a, star (U a j.1) * U a k.1) * (∑ b, star (V b j.2) * V b k.2) := by
    rw [Finset.sum_mul]
    refine sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine sum_congr rfl (fun b _ => ?_)
    simp only [prodCoeff, star_mul]
    ring
  rw [h, hu j.1 k.1, hv j.2 k.2]
  by_cases h1 : j.1 = k.1 <;> by_cases h2 : j.2 = k.2 <;>
    simp [h1, h2, Prod.ext_iff]

def U2 (S : Frame) : Index → Index → ℂ := prodCoeff S.entry S.entry
def U4 (S : Frame) : Quad → Quad → ℂ := prodCoeff (U2 S) (U2 S)

lemma ColUnit.U2 (S : Frame) : ColUnit (U2 S) := (ColUnit.frame S).prod (ColUnit.frame S)
lemma ColUnit.U4 (S : Frame) : ColUnit (U4 S) := (ColUnit.U2 S).prod (ColUnit.U2 S)

lemma ColUnit.act_inner {J : Type} [Fintype J] [DecidableEq J] {U : J → J → ℂ} (hu : ColUnit U)
    (v w : J → ℂ) :
    (∑ i, act U v i * star (act U w i)) = ∑ i, v i * star (w i) := by
  have hexp (i : J) : act U v i * star (act U w i) =
      ∑ j, ∑ k, U i j * v j * (star (U i k) * star (w k)) := by
    simp only [act, star_sum, star_mul]
    rw [Finset.sum_mul]
    refine sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
    exact sum_congr rfl (fun k _ => by ring)
  simp_rw [hexp]
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  rw [sum_comm]
  have h (k : J) :
      (∑ i, U i j * v j * (star (U i k) * star (w k))) =
        if k = j then v j * star (w k) else 0 := by
    calc
      (∑ i, U i j * v j * (star (U i k) * star (w k)))
      _ = (∑ i, star (U i k) * U i j) * (v j * star (w k)) := by
        rw [Finset.sum_mul]
        exact sum_congr rfl (fun i _ => by ring)
      _ = (if k = j then 1 else 0) * (v j * star (w k)) := by rw [hu k j]
      _ = if k = j then v j * star (w k) else 0 := by split_ifs <;> ring
  exact (sum_congr rfl (fun k _ => h k)).trans (by simp)

lemma ColUnit.act_norm_sq {J : Type} [Fintype J] [DecidableEq J] {U : J → J → ℂ} (hu : ColUnit U)
    (v : J → ℂ) : (∑ i, ‖act U v i‖^2) = ∑ i, ‖v i‖^2 := by
  apply Complex.ofReal_injective
  have h := hu.act_inner v v
  simpa only [Complex.star_def, Complex.mul_conj', Complex.ofReal_sum, Complex.ofReal_pow] using h

lemma cov_contract {J : Type} [Fintype J] [DecidableEq J] {U : J → J → ℂ} {X Y : J → Op G}
    (hx : Cov W U X) (hy : Cov W U Y) (hw : IsUnitary W) (hu : ColUnit U) :
    Commute (∑ i, X i * dag (Y i)) W := by
  unfold Commute SemiconjBy
  rw [Finset.sum_mul, Finset.mul_sum]
  have step (i : J) : X i * dag (Y i) * W =
      ∑ b, ∑ a, (star (U i b) * U i a) • (W * (X a * dag (Y b))) := by
    rw [mul_assoc, (hy.star hw) i, Finset.mul_sum]
    refine sum_congr rfl (fun b _ => ?_)
    rw [mul_smul_comm, ← mul_assoc, hx i, Finset.sum_mul, Finset.smul_sum]
    refine sum_congr rfl (fun a _ => ?_)
    rw [smul_mul_assoc, smul_smul, mul_assoc]
  simp_rw [step]
  rw [sum_comm]
  have hinner (b : J) :
      (∑ x, ∑ a, (star (U x b) * U x a) • (W * (X a * dag (Y b)))) =
        W * (X b * dag (Y b)) := by
    rw [sum_comm]
    have h1 (a : J) :
        (∑ x, (star (U x b) * U x a) • (W * (X a * dag (Y b)))) =
          if b = a then W * (X a * dag (Y b)) else 0 := by
      rw [← Finset.sum_smul, hu b a]
      split_ifs <;> simp
    simp_rw [h1]
    simp
  exact sum_congr rfl (fun b _ => hinner b)

lemma eps_frame (S : Frame) (a' c' : Spin) :
    (∑ a : Spin, ∑ c : Spin, eps a c * S.entry a a' * S.entry c c') = eps a' c' := by
  have h := S.norm_eq
  rw [Complex.star_def] at h
  fin_cases a' <;> fin_cases c' <;>
    simp [Fin.sum_univ_two, eps, Frame.entry] <;>
    first | ring1 | linear_combination h | linear_combination -h

def epsQuad (q : Quad) : ℂ := eps q.1.1 q.2.1 * eps q.1.2 q.2.2

lemma epsQuad_frame (S : Frame) (q' : Quad) :
    (∑ q : Quad, epsQuad q * U4 S q q') = epsQuad q' := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, epsQuad, U4, U2, prodCoeff]
  have h : (∑ a : Spin, ∑ b : Spin, ∑ c : Spin, ∑ d : Spin,
      eps a c * eps b d * (S.entry a q'.1.1 * S.entry b q'.1.2 * (S.entry c q'.2.1 * S.entry d q'.2.2))) =
      (∑ a : Spin, ∑ c : Spin, eps a c * S.entry a q'.1.1 * S.entry c q'.2.1) *
      (∑ b : Spin, ∑ d : Spin, eps b d * S.entry b q'.1.2 * S.entry d q'.2.2) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine sum_congr rfl (fun a _ => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun b _ => ?_)
    refine sum_congr rfl (fun c _ => ?_)
    refine sum_congr rfl (fun d _ => by ring)
  rw [h, eps_frame, eps_frame]

/-- Ordered spin-scalar determinant of a two-index spinor tensor. -/
def detOp (D : Index → Op G) : Op G :=
  (2 : ℂ)⁻¹ • ∑ q : Quad, epsQuad q • (D q.1 * D q.2)

lemma detOp_expand (D : Index → Op G) :
    detOp D = (2 : ℂ)⁻¹ • (D (0, 0) * D (1, 1) + D (1, 1) * D (0, 0) -
      D (0, 1) * D (1, 0) - D (1, 0) * D (0, 1)) := by
  unfold detOp
  congr 1
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, epsQuad, eps, ↓reduceIte,
    show (1 : Spin) ≠ 0 by decide]
  module

lemma detOp_comm {D : Index → Op G} (hd : Cov W (U2 S) D) :
    Commute (detOp D) W := by
  apply Commute.smul_left
  unfold Commute SemiconjBy
  rw [Finset.sum_mul, Finset.mul_sum]
  have hmul : Cov W (U4 S) (fun q : Quad => D q.1 * D q.2) := hd.mul hd
  have step (q : Quad) : epsQuad q • (D q.1 * D q.2) * W =
      ∑ q' : Quad, (epsQuad q * U4 S q q') • (W * (D q'.1 * D q'.2)) := by
    rw [smul_mul_assoc, hmul q, Finset.smul_sum]
    exact sum_congr rfl (fun q' _ => by rw [smul_smul])
  simp only [step]
  rw [sum_comm]
  refine sum_congr rfl (fun q' _ => ?_)
  rw [← Finset.sum_smul, epsQuad_frame, mul_smul_comm]

lemma detOp_unit {o : Site G} {D : Index → Op G} (hD : ∀ i, LocalUnit o r (D i)) :
    LocalUnit o r ((2 : ℂ)⁻¹ • detOp D) := by
  have heq : (2 : ℂ)⁻¹ • detOp D =
      (2 : ℂ)⁻¹ • ((2 : ℂ)⁻¹ • (D (0, 0) * D (1, 1) + D (1, 1) * D (0, 0)) +
      (2 : ℂ)⁻¹ • ((-(1 : ℂ) • (D (0, 1) * D (1, 0))) + (-(1 : ℂ) • (D (1, 0) * D (0, 1))))) := by
    rw [detOp_expand]
    module
  rw [heq]
  exact local_half_add
    (local_half_add ((hD _).mul (hD _)) ((hD _).mul (hD _)))
    (local_half_add (((hD _).mul (hD _)).scale (by simp)) (((hD _).mul (hD _)).scale (by simp)))

lemma detOp_grade {k : ℤ} {D : Index → Op G} (hD : ∀ i, Grade k (D i)) :
    Grade (k + k) (detOp D) := by
  unfold detOp
  exact (Grade.sum (X := fun q : Quad => epsQuad q • (D q.1 * D q.2))
    (fun q => ((hD q.1).mul (hD q.2)).scale _)).scale _

/-- Dressed charge-4 spin scalar contracting `D ⊗ D` against `R†`. -/
def cop (D : Index → Op G) (R : Quad → Op G) : Op G :=
  ∑ q : Quad, D q.1 * D q.2 * dag (R q)

lemma cop_comm {D : Index → Op G} {R : Quad → Op G}
    (hd : Cov W (U2 S) D) (hr : Cov W (U4 S) R) (hw : IsUnitary W) :
    Commute (cop D R) W := by
  unfold cop
  exact cov_contract (U := U4 S) (X := fun q : Quad => D q.1 * D q.2) (hd.mul hd) hr hw (ColUnit.U4 S)

lemma cop_unit {o : Site G} {D : Index → Op G} {R : Quad → Op G}
    (hD : ∀ i, LocalUnit o r (D i)) (hR : ∀ q, LocalUnit o r (R q)) :
    LocalUnit o r ((16 : ℂ)⁻¹ • cop D R) := by
  have hloc : EvenAt (ball r o) ((16 : ℂ)⁻¹ • cop D R) :=
    (EvenAt.sum (fun q => (((hD q.1).loc.mul (hD q.2).loc).mul (hR q).loc.star))).scale _
  have hbnd : OpBound (cop D R) 16 := by
    have hsum : OpBound (∑ q : Quad, D q.1 * D q.2 * dag (R q)) (∑ _ : Quad, (1 : ℝ)) :=
      OpBound.sum (fun q _ => (((hD q.1).mul (hD q.2)).mul (hR q).star).bnd)
    refine hsum.mono ?_
    simp [Quad, Index, Spin]
  refine ⟨hloc, (hbnd.smul _).mono ?_⟩
  norm_num

lemma cop_grade {k : ℤ} {D : Index → Op G} {R : Quad → Op G}
    (hD : ∀ i, Grade k (D i)) (hR : ∀ q, Grade 0 (R q)) :
    Grade (k + k) (cop D R) :=
  Grade.sum (fun q => by
    have hr : Grade 0 (dag (R q)) := by simpa using (hR q).dagger
    simpa only [add_zero] using ((hD q.1).mul (hD q.2)).mul hr)

/-! ### Concrete symmetric triplet pairs and reflected neutral tensor -/

def tripOp (x y : Site G) (i : Index) : Op G :=
  (2 : ℂ)⁻¹ • (ann (y, i.1) * ann (x, i.2) + ann (y, i.2) * ann (x, i.1))

lemma tripOp_symm (x y : Site G) (a b : Spin) :
    tripOp x y (a, b) = tripOp x y (b, a) := by
  simp only [tripOp, add_comm]

lemma tripOp_top (x y : Site G) :
    tripOp x y (0, 0) = ann (y, 0) * ann (x, 0) := by
  unfold tripOp
  module

lemma tripOp_unit {o x y : Site G} (hx : Near r o x) (hy : Near r o y) (i : Index) :
    LocalUnit o r (tripOp x y i) :=
  local_half_add (spinor_unit hy hx false false i.1 i.2) (spinor_unit hy hx false false i.2 i.1)

lemma tripOp_grade (x y : Site G) (i : Index) : Grade 2 (tripOp x y i) := by
  have h1 : Grade 2 (ann (y, i.1) * ann (x, i.2)) := (Grade.ann _).mul (Grade.ann _)
  have h2 : Grade 2 (ann (y, i.2) * ann (x, i.1)) := (Grade.ann _).mul (Grade.ann _)
  exact (h1.add h2).scale _

lemma tripOp_lowers (x y : Site G) (i : Index) : Lowers 2 (tripOp x y i) := by
  have h (a b : Spin) : Lowers 2 (ann (y, a) * ann (x, b)) :=
    Lowers.mul (fun _ _ hs => ann_sector _ hs) (fun _ _ hs => ann_sector _ hs)
  exact ((h i.1 i.2).add (h i.2 i.1)).scale _

lemma tripOp_cov (h : Implements (spin G) S.matrix W) (x y : Site G) :
    Cov W (U2 S) (tripOp x y) := by
  have h1 : Cov W (U2 S) (fun i : Index => ann (y, i.1) * ann (x, i.2)) :=
    (psi_cov h false y).mul (psi_cov h false x)
  have h2 : Cov W (U2 S) (fun i : Index => ann (y, i.2) * ann (x, i.1)) := by
    intro i
    have hm := ((psi_cov h false y).mul (psi_cov h false x)) (i.2, i.1)
    rw [Fintype.sum_prod_type] at hm ⊢
    rw [sum_comm]
    refine hm.trans (sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_)))
    simp only [U2, prodCoeff, psi, Bool.false_eq_true, ↓reduceIte, mul_comm (S.entry i.2 a)]
  exact (h1.add h2).scale _

def refOp (x y : Site G) (q : Quad) : Op G :=
  ((checker y : ℂ) • (psi true y q.1.1 * psi false y q.1.2)) *
  ((checker x : ℂ) • (psi true x q.2.1 * psi false x q.2.2))

lemma refOp_top (x y : Site G) : refOp x y ((0, 0), (0, 0)) = magOp y * magOp x := by
  simp [refOp, psi, magOp]

lemma refOp_unit {o x y : Site G} (hx : Near r o x) (hy : Near r o y) (q : Quad) :
    LocalUnit o r (refOp x y q) := by
  have hcy : ‖(checker y : ℂ)‖ ≤ 1 := by rw [SpinBound.checker_norm]
  have hcx : ‖(checker x : ℂ)‖ ≤ 1 := by rw [SpinBound.checker_norm]
  exact ((spinor_unit hy hy true false q.1.1 q.1.2).scale hcy).mul
    ((spinor_unit hx hx true false q.2.1 q.2.2).scale hcx)

lemma refOp_grade (x y : Site G) (q : Quad) : Grade 0 (refOp x y q) := by
  have hf (z : Site G) (a b : Spin) : Grade 0 ((checker z : ℂ) • (psi true z a * psi false z b)) := by
    have h : Grade (-1 + 1) (psi true z a * psi false z b) :=
      (psi_grade true z a).mul (psi_grade false z b)
    exact (by simpa using h : Grade 0 _).scale _
  exact (hf y q.1.1 q.1.2).mul (hf x q.2.1 q.2.2)

lemma refOp_cov (h : Implements (spin G) S.matrix W) (x y : Site G) :
    Cov W (U4 S) (refOp x y) := by
  have hy : Cov W (U2 S) (fun i : Index => (checker y : ℂ) • (psi true y i.1 * psi false y i.2)) :=
    ((psi_cov h true y).mul (psi_cov h false y)).scale _
  have hx : Cov W (U2 S) (fun i : Index => (checker x : ℂ) • (psi true x i.1 * psi false x i.2)) :=
    ((psi_cov h true x).mul (psi_cov h false x)).scale _
  exact hy.mul hx

/-! ### Particle–hole action and uniform quartic bound for the `(0, 0)` component -/

lemma field_deltaOrb (x : Site G) : field (deltaOrb x) = oneAnn x := by
  simp [field, deltaOrb]

def pairSigns : Fin 2 → Bool := fun _ => false

lemma mixed_delta_pair (x y : Site G) :
    mixed pairSigns ![deltaOrb y, deltaOrb x] = oneAnn y * oneAnn x := by
  simp [mixed, pairSigns, side, field_deltaOrb]

lemma rowSign_add_two (n : ℕ) : rowSign (n + 2) = -rowSign n := by
  rw [show n + 2 = (n + 1) + 1 from rfl, rowSign_succ, rowSign_succ, mul_assoc, ← pow_add,
    show n + (n + 1) = 2 * n + 1 from by omega, pow_add, pow_mul]
  norm_num

lemma up_pair_ph (x y : Site G) :
    Action (-(ann (y, 0) * ann (x, 0))) (oneAnn y * oneAnn x) 1 := by
  intro z
  rw [Matrix.mul_one, LinearMap.neg_apply, adjusted_eq, map_neg, Matrix.mul_neg]
  ext a b
  rw [Matrix.neg_apply, rowPhase, diagonal_mul, mul_apply_eq_comp, up_ann, up_ann,
    Matrix.mul_assoc]
  simp only [oneAnn_mul]
  by_cases hy : y ∈ a
  · simp [hy]
  rw [ite_eq_right hy, ite_eq_right hy]
  by_cases hx : x ∈ insert y a
  · simp [hx]
  rw [ite_eq_right hx, ite_eq_right hx, adjusted_eq, rowPhase, diagonal_mul,
    Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hy, rowSign_add_two]
  ring

lemma ref_top_ph (x y : Site G) :
    Action (refOp x y ((0, 0), (0, 0))) (oneAnn y * oneAnn x) (oneAnn y * oneAnn x)ᴴ := by
  intro z
  rw [refOp_top, mul_apply_eq_comp, adjusted_mag, adjusted_mag, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-! ### Uniform triplet family along a graph -/

structure TripFamily (G : Graph Δ) (r : ℕ) where
  x : Site G → Site G
  y : Site G → Site G
  c : Site G → ℂ
  nearX : ∀ i, Near r i (x i)
  nearY : ∀ i, Near r i (y i)
  weight : ∀ i, ‖c i‖ ≤ 1

namespace TripFamily
variable (F : TripFamily G r)

def D (a : Index) (i : Site G) : Op G := F.c i • tripOp (F.x i) (F.y i) a
def R (q : Quad) (i : Site G) : Op G := refOp (F.x i) (F.y i) q

lemma D_unit (a : Index) (i : Site G) : LocalUnit i r (F.D a i) :=
  (tripOp_unit (F.nearX i) (F.nearY i) a).scale (F.weight i)

lemma R_unit (q : Quad) (i : Site G) : LocalUnit i r (F.R q i) :=
  refOp_unit (F.nearX i) (F.nearY i) q

lemma D_symm (i : Site G) (a b : Spin) : F.D (a, b) i = F.D (b, a) i :=
  congrArg (F.c i • ·) (tripOp_symm _ _ a b)

lemma D_grade (a : Index) (i : Site G) : Grade 2 (F.D a i) :=
  (tripOp_grade _ _ a).scale _

lemma R_grade (q : Quad) (i : Site G) : Grade 0 (F.R q i) :=
  refOp_grade _ _ q

lemma D_lowers (a : Index) (i : Site G) : Lowers 2 (F.D a i) :=
  (tripOp_lowers _ _ a).scale _

lemma D_cov (h : Implements (spin G) S.matrix W) (i : Site G) :
    Cov W (U2 S) (fun a => F.D a i) :=
  (tripOp_cov h (F.x i) (F.y i)).scale (F.c i)

lemma R_cov (h : Implements (spin G) S.matrix W) (i : Site G) :
    Cov W (U4 S) (fun q => F.R q i) :=
  refOp_cov h (F.x i) (F.y i)

lemma lineD_cov (h : Implements (spin G) S.matrix W) (m : ℕ) (i : Site G) :
    Cov W (U2 S) (fun a => lineOp (F.D a) m i) :=
  cov_avg (A := fun (k : Fin m) a => F.D a (lineSite i k)) (fun k => F.D_cov h (lineSite i k))

lemma lineR_cov (h : Implements (spin G) S.matrix W) (m : ℕ) (i : Site G) :
    Cov W (U4 S) (fun q => lineOp (F.R q) m i) :=
  cov_avg (A := fun (k : Fin m) q => F.R q (lineSite i k)) (fun k => F.R_cov h (lineSite i k))

lemma lineD_symm (m : ℕ) (i : Site G) (a b : Spin) :
    lineOp (F.D (a, b)) m i = lineOp (F.D (b, a)) m i := by
  simp only [lineOp, F.D_symm]

end TripFamily

/-- Uniform quartic bound on the `(0, 0)` equal-spin triplet component of any
segment of length `m`, directly from `quartic_uniform`. -/
theorem triplet_quartic (Δ R r m : ℕ) (hm : 0 < m) {l u b w δ : ℝ}
    (hl : 0 < l) (hb : 0 < b) (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {G : Graph Δ} (C : Couplings G l u b w R)
      (x z : State G) (i : Site G) (F : TripFamily G r),
      G.Bipartite → Canonical (phys C.K C.K C.W) x → overlap z z = 1 →
      deltaE C.K C.W x z ≤ ε →
      ‖expect (lineOp (F.D (0, 0)) m i) z‖^4 ≤
        2 * dotR (lineOp (F.R ((0, 0), (0, 0))) m i z)
          (lineOp (F.R ((0, 0), (0, 0))) m i z) + δ := by
  obtain ⟨ε, hε, hq⟩ := quartic_uniform Δ R (3 * m + r) pairSigns (u := u) (w := w) hl hb hd
  refine ⟨ε, hε, ?_⟩
  intro G C x z i F he hg hz hE
  let orb : Fin m → Fin 2 → Orbital G :=
    fun k => ![deltaOrb (F.y (lineSite i k)), deltaOrb (F.x (lineSite i k))]
  have horb (k : Fin m) (a : Fin 2) : OnBall i (3 * m + r) (orb k a) := by
    have hreach : Near (3 * m) i (lineSite i k) :=
      (lineSite_reach i k).mono (Nat.mul_le_mul_left 3 k.isLt.le)
    fin_cases a
    · exact deltaOrb_onBall (hreach.trans (F.nearY _))
    · exact deltaOrb_onBall (hreach.trans (F.nearX _))
  have hA (k : Fin m) : LeftWord (F.D (0, 0) (lineSite i k)) (mixed pairSigns (orb k)) := by
    refine ⟨-F.c (lineSite i k), -(ann (F.y (lineSite i k), 0) * ann (F.x (lineSite i k), 0)),
      1, by simpa using F.weight _, fun X => by simp, ?_, ?_⟩
    · rw [mixed_delta_pair]
      exact up_pair_ph _ _
    · simp only [TripFamily.D, tripOp_top, neg_smul, smul_neg, neg_neg]
  have hB (k : Fin m) : Action (F.R ((0, 0), (0, 0)) (lineSite i k))
      (mixed pairSigns (orb k)) (mixed pairSigns (orb k))ᴴ := by
    rw [mixed_delta_pair]
    exact ref_top_ph _ _
  exact hq C x z i hm orb (fun k => F.D (0, 0) (lineSite i k))
    (fun k => F.R ((0, 0), (0, 0)) (lineSite i k)) he hg hz hE horb hA hB

#print axioms detOp_comm
#print axioms cop_comm
#print axioms triplet_quartic
end Hubbard.GraphPair.Reflect.Extended.Triplet
