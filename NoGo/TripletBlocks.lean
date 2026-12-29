module
public import NoGo.TripletCompact
public import NoGo.TripletSynth
@[expose] public section

/-!
# PR 110 §§7–8. Near-maximal good blocks, sharpness, and triplet exclusion

We combine `Probe.gain` and `Probe.split` on the spin-invariant functional
`S_I = ‖d_I‖² + α ‖r_I‖²` to obtain a single fixed length `k` where every
near-maximal `k`-block has simultaneously small quadrature variances across
all spin rotations. By `compact_gap` and noncommuting product factorization,
every good `k`-block exhibits a uniform positive real expectation for either
`blockB` or `blockC`. On long multiples `M = q * k`, at least 60% of the
`k`-subblocks are good, producing a long-segment charge-4 spin scalar that
contradicts `QuietMeans`.

We record both the conditional bridge from `(dressed Δ (3*k+r) 2).QuietMeans`
and the unconditional proof via `TripletSynth` (`blockLaw_quiet`).
-/

noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset Measurement SpinBound Rotation
open scoped ComplexOrder
variable {Δ r R m : ℕ} {G : Graph Δ} {l u b w : ℝ}

abbrev TripAxes := (Index × Bool) ⊕ (Quad × Bool)

lemma card_tripAxes : Fintype.card TripAxes = 40 := by
  simp [TripAxes, Quad, Index, Spin]

lemma line_smul (c : ℂ) (A : Site G → Op G) (m : ℕ) (i : Site G) :
    lineOp (fun j => c • A j) m i = c • lineOp A m i := by
  rw [lineOp, lineOp, ← Finset.smul_sum, smul_comm]

lemma axisVar_smul_real (s : ℝ) (X : Op G) (z : State G) :
    axisVar ((s : ℂ) • X) z = s^2 * axisVar X z := by
  unfold axisVar
  have h1 : dotR (((s : ℂ) • X) z) (((s : ℂ) • X) z) = s^2 * dotR (X z) (X z) := by
    rw [LinearMap.smul_apply, dotR_rmul, dotR_comm, dotR_rmul, dotR_comm]
    ring
  have h2 : dotR z (((s : ℂ) • X) z) = s * dotR z (X z) := by
    rw [LinearMap.smul_apply, dotR_rmul]
  rw [h1, h2]
  ring

namespace TripFamily
variable (F : TripFamily G r)

def probe (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : Probe G r TripAxes where
  D := fun _ => 0
  M := fun j i => match j with
    | Sum.inl (a, q) => quadrature q (F.D a i)
    | Sum.inr (q, b) => (s : ℂ) • quadrature b (F.R q i)
  dunit := fun i => local_zero i r
  munit := fun j i => by
    cases j with
    | inl p => exact (F.D_unit p.1 i).real p.2
    | inr p => exact ((F.R_unit p.1 i).real p.2).scale (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]; exact hs1)
  dsymm := fun _ x y => by simp [dotR, overlap]
  msymm := fun j i x y => by
    cases j with
    | inl p => exact quadrature_symm p.2 _ x y
    | inr p =>
      simp only [LinearMap.smul_apply, dotR_rmul]
      exact congrArg (s * ·) (quadrature_symm p.2 _ x y)

lemma probe_D_zero (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (m : ℕ) (i : Site G) :
    lineOp (F.probe s hs0 hs1).D m i = 0 := by
  simp [probe, lineOp]

lemma probe_M_inl (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (m : ℕ) (i : Site G)
    (a : Index) (q : Bool) :
    lineOp ((F.probe s hs0 hs1).M (Sum.inl (a, q))) m i =
      quadrature q (lineOp (F.D a) m i) :=
  line_quadrature (F.D a) q m i

lemma probe_M_inr (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (m : ℕ) (i : Site G)
    (q : Quad) (b : Bool) :
    lineOp ((F.probe s hs0 hs1).M (Sum.inr (q, b))) m i =
      (s : ℂ) • quadrature b (lineOp (F.R q) m i) := by
  change lineOp (fun j => (s : ℂ) • quadrature b (F.R q j)) m i = _
  rw [line_smul, line_quadrature]

lemma probe_score_eq (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (m : ℕ) (i : Site G) (z : State G) :
    (F.probe s hs0 hs1).score 1 m i z =
      (∑ a : Index, ‖expect (lineOp (F.D a) m i) z‖^2) +
        s^2 * ∑ q : Quad, ‖expect (lineOp (F.R q) m i) z‖^2 := by
  rw [Probe.score, Measurement.score, F.probe_D_zero, LinearMap.zero_apply,
    show dotR z (0 : State G) = 0 by simp [dotR, overlap], zero_add, one_mul,
    Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl (fun a _ => ?_)
    simp only [probe_M_inl, quad_norm]
  · rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl (fun q _ => ?_)
    have hq : (∑ b : Bool, dotR z (lineOp ((F.probe s hs0 hs1).M (Sum.inr (q, b))) m i z)^2) =
        s^2 * ∑ b : Bool, dotR z (quadrature b (lineOp (F.R q) m i) z)^2 := by
      rw [mul_sum]
      refine sum_congr rfl (fun b _ => ?_)
      rw [probe_M_inr, LinearMap.smul_apply, dotR_rmul, mul_pow]
    rw [hq, quad_norm]

lemma probe_score_le (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {m : ℕ} (hm : 0 < m)
    (i : Site G) {z : State G} (hz : overlap z z = 1) :
    (F.probe s hs0 hs1).score 1 m i z ≤ 4 + 16 * s^2 := by
  rw [F.probe_score_eq]
  have hD : (∑ a : Index, ‖expect (lineOp (F.D a) m i) z‖^2) ≤ 4 := by
    refine (sum_le_sum (g := fun _ => (1 : ℝ)) (fun a _ => ?_)).trans (by simp [Index, Spin])
    exact pow_le_one₀ (norm_nonneg _) (expect_norm_le (line_bound (F.D_unit a) hm i) hz)
  have hR : (∑ q : Quad, ‖expect (lineOp (F.R q) m i) z‖^2) ≤ 16 := by
    refine (sum_le_sum (g := fun _ => (1 : ℝ)) (fun q _ => ?_)).trans (by simp [Quad, Index, Spin])
    exact pow_le_one₀ (norm_nonneg _) (expect_norm_le (line_bound (F.R_unit q) hm i) hz)
  nlinarith [sq_nonneg s]

lemma probe_score_rotate {S : Frame} {W : Op G} (h : Implements (spin G) S.matrix W)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (m : ℕ) (i : Site G) (z : State G) :
    (F.probe s hs0 hs1).score 1 m i (W z) = (F.probe s hs0 hs1).score 1 m i z := by
  rw [F.probe_score_eq, F.probe_score_eq]
  have hD : (fun a => expect (lineOp (F.D a) m i) (W z)) =
      act (U2 S) (fun a => expect (lineOp (F.D a) m i) z) :=
    (F.lineD_cov h m i).mean h.unitary z
  have hR : (fun q => expect (lineOp (F.R q) m i) (W z)) =
      act (U4 S) (fun q => expect (lineOp (F.R q) m i) z) :=
    (F.lineR_cov h m i).mean h.unitary z
  have hDnorm : (∑ a : Index, ‖expect (lineOp (F.D a) m i) (W z)‖^2) =
      ∑ a : Index, ‖expect (lineOp (F.D a) m i) z‖^2 := by
    have he := congrArg (fun v : Index → ℂ => ∑ a, ‖v a‖^2) hD
    exact he.trans ((ColUnit.U2 S).act_norm_sq _)
  have hRnorm : (∑ q : Quad, ‖expect (lineOp (F.R q) m i) (W z)‖^2) =
      ∑ q : Quad, ‖expect (lineOp (F.R q) m i) z‖^2 := by
    have he := congrArg (fun v : Quad → ℂ => ∑ q, ‖v q‖^2) hR
    exact he.trans ((ColUnit.U4 S).act_norm_sq _)
  rw [hDnorm, hRnorm]

lemma probe_score_avg (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {q k : ℕ}
    (hk : 0 < k) (hq : 0 < q) (i : Site G) (z : State G) :
    (q : ℝ) * (F.probe s hs0 hs1).score 1 (q * k) i z ≤
      ∑ l : Fin q, (F.probe s hs0 hs1).score 1 k (lineSite i (k * l.val)) z := by
  let P := F.probe s hs0 hs1
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have haxis (j : TripAxes) :
      (q : ℝ) * dotR z (lineOp (P.M j) (q * k) i z)^2 ≤
        ∑ l : Fin q, dotR z (lineOp (P.M j) k (lineSite i (k * l.val)) z)^2 := by
    have havg : (q : ℝ) * dotR z (lineOp (P.M j) (q * k) i z) =
        ∑ l : Fin q, dotR z (lineOp (P.M j) k (lineSite i (k * l.val)) z) :=
      line_averages (P.M j) hk hq i z
    have hsq := sq_sum_le_card_mul_sum_sq (s := univ)
      (f := fun l : Fin q => dotR z (lineOp (P.M j) k (lineSite i (k * l.val)) z))
    rw [card_univ, Fintype.card_fin, ← havg, mul_pow] at hsq
    nlinarith only [hsq, hqpos]
  have hscore (n : ℕ) (o : Site G) :
      P.score 1 n o z = ∑ j : TripAxes, dotR z (lineOp (P.M j) n o z)^2 := by
    rw [Probe.score, Measurement.score, F.probe_D_zero, LinearMap.zero_apply,
      show dotR z (0 : State G) = 0 by simp [dotR, overlap], zero_add, one_mul]
  change (q : ℝ) * P.score 1 (q * k) i z ≤ ∑ l : Fin q, P.score 1 k (lineSite i (k * l.val)) z
  rw [hscore]
  simp_rw [hscore]
  rw [mul_sum, sum_comm]
  exact sum_le_sum (fun j _ => haxis j)

end TripFamily

/-! ### Fixed-`k` block scalar operators, dressed membership, and direct `Synth` -/

def blockB (F : TripFamily G r) (k : ℕ) (i : Site G) : Op G :=
  (2 : ℂ)⁻¹ • detOp (fun a => lineOp (F.D a) k i)

def blockC (F : TripFamily G r) (k : ℕ) (i : Site G) : Op G :=
  (16 : ℂ)⁻¹ • cop (fun a => lineOp (F.D a) k i) (fun q => lineOp (F.R q) k i)

lemma blockB_unit (F : TripFamily G r) {k : ℕ} (hk : 0 < k) (i : Site G) :
    LocalUnit i (3 * k + r) (blockB F k i) :=
  detOp_unit (fun a => local_line (F.D_unit a) hk)

lemma blockC_unit (F : TripFamily G r) {k : ℕ} (hk : 0 < k) (i : Site G) :
    LocalUnit i (3 * k + r) (blockC F k i) :=
  cop_unit (fun a => local_line (F.D_unit a) hk) (fun q => local_line (F.R_unit q) hk)

lemma blockB_grade (F : TripFamily G r) (k : ℕ) (i : Site G) :
    Grade (2 * 2) (blockB F k i) :=
  (detOp_grade (fun a => Grade.line (F.D_grade a) k i)).scale _

lemma blockC_grade (F : TripFamily G r) (k : ℕ) (i : Site G) :
    Grade (2 * 2) (blockC F k i) :=
  (cop_grade (fun a => Grade.line (F.D_grade a) k i)
    (fun q => Grade.line (F.R_grade q) k i)).scale _

lemma blockB_scalar (F : TripFamily G r) (k : ℕ) (i : Site G) :
    Scalar (blockB F k i) :=
  fun _ _ h => (detOp_comm (F.lineD_cov h k i)).smul_left _

lemma blockC_scalar (F : TripFamily G r) (k : ℕ) (i : Site G) :
    Scalar (blockC F k i) :=
  fun _ _ h => (cop_comm (F.lineD_cov h k i) (F.lineR_cov h k i) h.unitary).smul_left _

lemma blockB_dressed (F : TripFamily G r) {k : ℕ} (hk : 0 < k) (i : Site G) :
    (dressed Δ (3 * k + r) 2).allows G i (blockB F k i) :=
  ⟨blockB_unit F hk i, blockB_grade F k i, blockB_scalar F k i⟩

lemma blockC_dressed (F : TripFamily G r) {k : ℕ} (hk : 0 < k) (i : Site G) :
    (dressed Δ (3 * k + r) 2).allows G i (blockC F k i) :=
  ⟨blockC_unit F hk i, blockC_grade F k i, blockC_scalar F k i⟩

/-- The concrete charge-4 spin-scalar family generated by `blockB` and `blockC`
on `k`-blocks of radius-`r` triplet families. -/
def blockLaw (Δ r k : ℕ) (hk : 0 < k) : Law Δ (3 * k + r) where
  allows := fun G i A =>
    A = 0 ∨ ∃ (F : TripFamily G r) (φ : ℂ), ‖φ‖ ≤ 1 ∧
      (A = φ • blockB F k i ∨ A = φ • blockC F k i)
  loc := by
    rintro G i A (rfl | ⟨F, φ, hφ, rfl | rfl⟩)
    · exact local_zero i (3 * k + r)
    · exact (blockB_unit F hk i).scale hφ
    · exact (blockC_unit F hk i).scale hφ
  scale := by
    rintro G i A c (rfl | ⟨F, φ, hφ, rfl | rfl⟩) hc
    · left; simp
    · right
      refine ⟨F, c * φ, by
        rw [norm_mul]
        exact (mul_le_mul hc hφ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1), Or.inl ?_⟩
      rw [smul_smul]
    · right
      refine ⟨F, c * φ, by
        rw [norm_mul]
        exact (mul_le_mul hc hφ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1), Or.inr ?_⟩
      rw [smul_smul]

lemma blockLaw_to_dressed {k : ℕ} (hk : 0 < k) {i : Site G} {A : Op G}
    (h : (blockLaw Δ r k hk).allows G i A) :
    (dressed Δ (3 * k + r) 2).allows G i A := by
  rcases h with rfl | ⟨F, φ, hφ, rfl | rfl⟩
  · exact ⟨local_zero i _, Grade.zero _, Scalar.zero⟩
  · exact (dressed Δ (3 * k + r) 2).scale (blockB_dressed F hk i) hφ
  · exact (dressed Δ (3 * k + r) 2).scale (blockC_dressed F hk i) hφ

/-- Scalar bridge: any dressed-scalar `QuietMeans` theorem at charge `2` and
radius `3*k + r` immediately supplies `(blockLaw Δ r k hk).QuietMeans`. -/
lemma blockLaw_of_dressed {k : ℕ} (hk : 0 < k)
    (h : (dressed Δ (3 * k + r) 2).QuietMeans R l u b w) :
    (blockLaw Δ r k hk).QuietMeans R l u b w := by
  intro σ hσ
  obtain ⟨N, ε, hε, hsmall⟩ := (dressed Δ (3 * k + r) 2).real_small h hσ
  refine ⟨N, ε, hε, ?_⟩
  intro G C x z i v m hm hG he hg hz hE
  exact hsmall C x z i (fun j => (v j).val) (fun j => blockLaw_to_dressed hk (v j).property)
    hm hG he hg hz hE

/-- Unconditional synthesis of `blockLaw` into `Bundle.Synth` at net pair charge `2`. -/
theorem blockLaw_synth (Δ r k : ℕ) (hk : 0 < k) :
    Bundle.Synth (context (blockLaw Δ r k hk).tag) (3 * k + r) 2 (blockLaw Δ r k hk).X := by
  classical
  let P := blockLaw Δ r k hk
  let D := context P.tag
  let dummyF (G : Graph Δ) : TripFamily G r :=
    ⟨id, id, fun _ => 0, fun i => Near.refl r i, fun i => Near.refl r i, fun _ => by simp⟩
  let hasW (e : D.I) : Prop :=
    ∃ (F : TripFamily e.1 r) (φ : ℂ), ‖φ‖ ≤ 1 ∧
      (e.2.2.val = φ • blockB F k e.2.1 ∨ e.2.2.val = φ • blockC F k e.2.1)
  let pickF (e : D.I) : TripFamily e.1 r :=
    if h : hasW e then h.choose else dummyF e.1
  let pickPhi (e : D.I) : ℂ :=
    if h : hasW e then h.choose_spec.choose else 0
  have hphi_norm (e : D.I) : ‖pickPhi e‖ ≤ 1 := by
    dsimp only [pickPhi]
    split_ifs with h
    · exact h.choose_spec.choose_spec.1
    · norm_num
  let cB : D.Scalars := fun e =>
    if hasW e then
      if e.2.2.val = pickPhi e • blockB (pickF e) k e.2.1 then pickPhi e * (2 : ℂ)⁻¹ else 0
    else 0
  let cC : D.Scalars := fun e =>
    if hasW e then
      if e.2.2.val = pickPhi e • blockB (pickF e) k e.2.1 then 0 else pickPhi e * (16 : ℂ)⁻¹
    else 0
  have hcB : D.Bounded cB := ⟨1, fun e => by
    dsimp only [cB]
    split_ifs
    · rw [norm_mul]
      have h2 : ‖(2 : ℂ)⁻¹‖ ≤ 1 := by norm_num
      exact (mul_le_mul (hphi_norm e) h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · norm_num
    · norm_num⟩
  have hcC : D.Bounded cC := ⟨1, fun e => by
    dsimp only [cC]
    split_ifs
    · norm_num
    · rw [norm_mul]
      have h16 : ‖(16 : ℂ)⁻¹‖ ≤ 1 := by norm_num
      exact (mul_le_mul (hphi_norm e) h16 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · norm_num⟩
  let xLoc (t : Fin k) : D.Loc (3 * k + r) := fun e =>
    ⟨(pickF e).x (lineSite e.2.1 t),
      ((lineSite_reach e.2.1 t).mono (Nat.mul_le_mul_left 3 t.isLt.le)).trans
        ((pickF e).nearX _)⟩
  let yLoc (t : Fin k) : D.Loc (3 * k + r) := fun e =>
    ⟨(pickF e).y (lineSite e.2.1 t),
      ((lineSite_reach e.2.1 t).mono (Nat.mul_le_mul_left 3 t.isLt.le)).trans
        ((pickF e).nearY _)⟩
  let cLoc (t : Fin k) : D.Scalars := fun e => (pickF e).c (lineSite e.2.1 t)
  have hcLoc (t : Fin k) : D.Bounded (cLoc t) := ⟨1, fun e => (pickF e).weight _⟩
  have hB := (detOp_block_synth k xLoc yLoc cLoc hcLoc).smul hcB
  have hC := (cop_block_synth k xLoc yLoc cLoc hcLoc).smul hcC
  convert hB.add hC using 1
  funext e
  change e.2.2.val =
    cB e • detOp (fun a => lineOp ((pickF e).D a) k e.2.1) +
    cC e • cop (fun a => lineOp ((pickF e).D a) k e.2.1) (fun q => lineOp ((pickF e).R q) k e.2.1)
  by_cases h : hasW e
  · have hspec : e.2.2.val = pickPhi e • blockB (pickF e) k e.2.1 ∨
        e.2.2.val = pickPhi e • blockC (pickF e) k e.2.1 := by
      simpa only [pickF, pickPhi, dite_eq_left h] using h.choose_spec.choose_spec.2
    by_cases hBcase : e.2.2.val = pickPhi e • blockB (pickF e) k e.2.1
    · have hcBe : cB e = pickPhi e * (2 : ℂ)⁻¹ := by simp [cB, h, hBcase]
      have hcCe : cC e = 0 := by simp [cC, h, hBcase]
      rw [hcBe, hcCe, zero_smul, add_zero, hBcase, blockB, smul_smul]
    · have hCcase : e.2.2.val = pickPhi e • blockC (pickF e) k e.2.1 :=
        hspec.resolve_left hBcase
      have hcBe : cB e = 0 := by simp [cB, h, hBcase]
      have hcCe : cC e = pickPhi e * (16 : ℂ)⁻¹ := by simp [cC, h, hBcase]
      rw [hcBe, hcCe, zero_smul, zero_add, hCcase, blockC, smul_smul]
  · have hzero : e.2.2.val = 0 := e.2.2.property.resolve_right h
    have hcBe : cB e = 0 := by simp [cB, h]
    have hcCe : cC e = 0 := by simp [cC, h]
    rw [hcBe, hcCe, zero_smul, zero_smul, add_zero, hzero]

/-- Unconditional `QuietMeans` for the fixed-`k` triplet block scalar law. -/
theorem blockLaw_quiet (Δ R r k : ℕ) (hk : 0 < k) {l u b w : ℝ}
    (hl : 0 < l) (hb : 0 < b) :
    (blockLaw Δ r k hk).QuietMeans R l u b w :=
  small_of_synth R hl hb (blockLaw_synth Δ r k hk) (by decide)

/-! ### Monotone decreasing energy cutoffs and main good-block exclusion -/

def monTol (tol : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => min (monTol tol n) (min (tol (n + 1)) (1 / (n + 1 : ℝ)))

lemma monTol_pos {tol : ℕ → ℝ} (htol : ∀ m, 0 < m → 0 < tol m) :
    ∀ n, 0 < monTol tol n
  | 0 => zero_lt_one
  | n + 1 => lt_min (monTol_pos htol n)
      (lt_min (htol (n + 1) (Nat.succ_pos n)) (by positivity))

lemma monTol_anti (tol : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    monTol tol n ≤ monTol tol m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (min_le_left _ _).trans ih

lemma monTol_le_tol (tol : ℕ → ℝ) {m : ℕ} (hm : 0 < m) :
    monTol tol m ≤ tol m := by
  cases m with
  | zero => exact absurd hm (lt_irrefl 0)
  | succ n => exact (min_le_right _ _).trans (min_le_left _ _)

lemma monTol_le_inv (tol : ℕ → ℝ) {m : ℕ} (hm : 0 < m) :
    monTol tol m ≤ 1 / (m : ℝ) := by
  cases m with
  | zero => exact absurd hm (lt_irrefl 0)
  | succ n =>
    have h : monTol tol (n + 1) ≤ 1 / (n + 1 : ℝ) :=
      (min_le_right (monTol tol n) (min (tol (n + 1)) (1 / (n + 1 : ℝ)))).trans (min_le_right _ _)
    simpa only [Nat.cast_succ] using h

/-- Main §§7–8 exclusion theorem, parameterized explicitly by `QuietMeans` on
`blockLaw Δ r k hk`. -/
theorem triplet_no_start_of_quiet (Δ R r : ℕ) {l u b w c0 : ℝ}
    (hl : 0 < l) (hb : 0 < b) (hc0 : 0 < c0)
    (hquiet : ∀ (k : ℕ) (hk : 0 < k), (blockLaw Δ r k hk).QuietMeans R l u b w)
    (hstart : ∀ (m : ℕ), 0 < m → ∀ (ε : ℝ), 0 < ε →
      ∃ (G : Graph Δ) (C : Couplings G l u b w R) (x z : State G)
        (i : Site G) (F : TripFamily G r),
        m ≤ G.n ∧ G.Bipartite ∧ Canonical (phys C.K C.K C.W) x ∧
        overlap z z = 1 ∧ deltaE C.K C.W x z ≤ ε ∧
        c0 ≤ ∑ a : Index, ‖expect (lineOp (F.D a) m i) z‖^2) : False := by
  classical
  -- Step 1: Choose α, s, d0, compactness constant c1, variance threshold v, and gain g.
  let α : ℝ := min 1 (c0 / 32)
  have hα : 0 < α := lt_min zero_lt_one (by positivity)
  have hα1 : α ≤ 1 := min_le_left _ _
  have hαc : 16 * α ≤ c0 / 2 := by
    have h : α ≤ c0 / 32 := min_le_right _ _
    linarith only [h]
  let s : ℝ := Real.sqrt α
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr hα1
  have hs2 : s^2 = α := Real.sq_sqrt hα.le
  let d0 : ℝ := Real.sqrt (c0 / 4)
  have hd0 : 0 < d0 := Real.sqrt_pos.mpr (by positivity)
  have hd02 : d0^2 = c0 / 4 := Real.sq_sqrt (by positivity)
  obtain ⟨c1, hc1, hgap⟩ := compact_gap hd0
  let v : ℝ := min (min (d0^4 / 32) ((c1 / 128)^2)) 1
  have hv : 0 < v := lt_min (lt_min (by positivity) (by positivity)) zero_lt_one
  have hv_pol : 8 * v ≤ d0^4 / 4 := by
    have h : v ≤ d0^4 / 32 := (min_le_left _ _).trans (min_le_left _ _)
    linarith only [h]
  have hv_sqrt : 64 * Real.sqrt v ≤ c1 / 2 := by
    have h : v ≤ (c1 / 128)^2 := (min_le_left _ _).trans (min_le_right _ _)
    have hsr := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq (by positivity)] at hsr
    linarith only [hsr]
  have hv1 : v ≤ 1 := min_le_right _ _
  let g : ℝ := (α * v)^2 / 8
  have hg : 0 < g := by unfold g; positivity
  have hgc : g ≤ c0 := by
    have h1 : α * v ≤ α := mul_le_of_le_one_right hα.le hv1
    have h2 : (α * v)^2 ≤ α^2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : α^2 ≤ α := by nlinarith only [hα, hα1]
    change (α * v)^2 / 8 ≤ c0
    linarith only [h2, h3, hαc, hc0]
  -- Step 2: Monotone decreasing energy cutoff sequence ε_m ≤ ε_quartic(m) and ≤ 1/m.
  have hquart : ∀ m : ℕ, 0 < m → ∃ e : ℝ, 0 < e ∧
      ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x z : State G) (i : Site G)
        (F : TripFamily G r), G.Bipartite → Canonical (phys C.K C.K C.W) x →
        overlap z z = 1 → deltaE C.K C.W x z ≤ e →
        ‖expect (lineOp (F.D (0, 0)) m i) z‖^4 ≤
          2 * dotR (lineOp (F.R ((0, 0), (0, 0))) m i z)
            (lineOp (F.R ((0, 0), (0, 0))) m i z) + d0^4 / 4 :=
    fun m hm => triplet_quartic Δ R r m hm hl hb (by positivity)
  choose! tol htol hpol_bound using hquart
  let ε : ℕ → ℝ := monTol tol
  have hε_pos (m : ℕ) : 0 < ε m := monTol_pos htol m
  -- Step 3: Score sets, suprema M_m, and infimum Mstar.
  let scores (m : ℕ) : Set ℝ := { y |
    ∃ (G : Graph Δ) (C : Couplings G l u b w R) (x z : State G)
      (i : Site G) (F : TripFamily G r),
      m ≤ G.n ∧ G.Bipartite ∧ Canonical (phys C.K C.K C.W) x ∧
      overlap z z = 1 ∧ deltaE C.K C.W x z ≤ ε m ∧
      (F.probe s hs0 hs1).score 1 m i z = y }
  have hne (m : ℕ) (hm : 0 < m) : (scores m).Nonempty := by
    obtain ⟨G, C, x, z, i, F, hG, hB, hcan, hz, hE, hD⟩ := hstart m hm (ε m) (hε_pos m)
    exact ⟨_, G, C, x, z, i, F, hG, hB, hcan, hz, hE, rfl⟩
  have hbdd (m : ℕ) (hm : 0 < m) : BddAbove (scores m) := by
    refine ⟨4 + 16 * s^2, ?_⟩
    rintro _ ⟨G, C, x, z, i, F, _, _, _, hz, _, rfl⟩
    exact F.probe_score_le s hs0 hs1 hm i hz
  have hsup_ge (m : ℕ) (hm : 0 < m) : c0 ≤ sSup (scores m) := by
    obtain ⟨G, C, x, z, i, F, hG, hB, hcan, hz, hE, hD⟩ := hstart m hm (ε m) (hε_pos m)
    have hmem : (F.probe s hs0 hs1).score 1 m i z ∈ scores m :=
      ⟨G, C, x, z, i, F, hG, hB, hcan, hz, hE, rfl⟩
    have hge : c0 ≤ (F.probe s hs0 hs1).score 1 m i z := by
      rw [F.probe_score_eq]
      have hnn : 0 ≤ s^2 * ∑ q : Quad, ‖expect (lineOp (F.R q) m i) z‖^2 :=
        mul_nonneg (sq_nonneg s) (sum_nonneg (fun _ _ => sq_nonneg _))
      linarith only [hD, hnn]
    exact hge.trans (le_csSup (hbdd m hm) hmem)
  let bounds : Set ℝ := { y | ∃ m : ℕ, 0 < m ∧ sSup (scores m) = y }
  have hbounds_ne : bounds.Nonempty := ⟨_, 1, zero_lt_one, rfl⟩
  have hbounds_bdd : BddBelow bounds := by
    refine ⟨c0, ?_⟩
    rintro _ ⟨m, hm, rfl⟩
    exact hsup_ge m hm
  let Mstar : ℝ := sInf bounds
  have hMstar_ge : c0 ≤ Mstar := le_csInf hbounds_ne (by
    rintro _ ⟨m, hm, rfl⟩; exact hsup_ge m hm)
  have hMstar_le (m : ℕ) (hm : 0 < m) : Mstar ≤ sSup (scores m) :=
    csInf_le hbounds_bdd ⟨m, hm, rfl⟩
  -- Step 4: Fix j with M_j < Mstar + g / 16, then fix multiple k = q0 * j for sharpness.
  obtain ⟨_, ⟨j, hj, rfl⟩, hMj_lt⟩ :=
    exists_lt_of_csInf_lt hbounds_ne (lt_add_of_pos_right Mstar (by positivity : 0 < g / 16))
  let M_cost : ℝ := cost Δ R r u w
  have hM_cost : 0 ≤ M_cost := cost_nonneg Δ R r u w
  let η : ℝ := min (ε j / 4) (g / 81)
  have hη : 0 < η := lt_min (div_pos (hε_pos j) (by norm_num)) (div_pos hg (by norm_num))
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((1 + M_cost) / η)
  let q0 : ℕ := N0 + 1
  have hq0 : 0 < q0 := Nat.succ_pos N0
  let k : ℕ := q0 * j
  have hk : 0 < k := Nat.mul_pos hq0 hj
  have hjk : j ≤ k := Nat.le_mul_of_pos_left j hq0
  have hk_bound : (1 + M_cost) / (k : ℝ) ≤ η := by
    have hk_ge : N0 ≤ k := by
      have : N0 ≤ q0 := Nat.le_succ N0
      exact this.trans (Nat.le_mul_of_pos_right q0 hj)
    rw [div_le_iff₀ (Nat.cast_pos.mpr hk), mul_comm η]
    exact ((div_lt_iff₀ hη).mp (hN0.trans_le (Nat.cast_le.mpr hk_ge))).le
  have hk_energy : 4 * (1 / (k : ℝ) + M_cost / (k : ℝ)) ≤ ε j := by
    have h1 : (1 + M_cost) / (k : ℝ) ≤ ε j / 4 := hk_bound.trans (min_le_left _ _)
    rw [← add_div]
    linarith only [h1]
  have hk_dist : 81 * (M_cost / (k : ℝ)) ≤ g := by
    have h1 : M_cost / (k : ℝ) ≤ (1 + M_cost) / (k : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : M_cost / (k : ℝ) ≤ g / 81 := h1.trans (hk_bound.trans (min_le_right _ _))
    linarith only [h2]
  -- Step 5: Upper bound and sharpness on every admissible k-block.
  have hk_le_Mj : ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x z : State G)
      (i : Site G) (F : TripFamily G r), k ≤ G.n → G.Bipartite →
      Canonical (phys C.K C.K C.W) x → overlap z z = 1 → deltaE C.K C.W x z ≤ ε k →
      (F.probe s hs0 hs1).score 1 k i z ≤ sSup (scores j) := by
    intro G C x z i F hG hB hcan hz hE
    obtain ⟨t, ht⟩ := (F.probe s hs0 hs1).split zero_le_one hj hq0 i z
    have hmem : (F.probe s hs0 hs1).score 1 j (lineSite i (j * t.val)) z ∈ scores j :=
      ⟨G, C, x, z, lineSite i (j * t.val), F, hjk.trans hG, hB, hcan, hz,
        hE.trans (monTol_anti tol hjk), rfl⟩
    exact ht.trans (le_csSup (hbdd j hj) hmem)
  have hk_sharp : ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x z : State G)
      (i : Site G) (F : TripFamily G r), k ≤ G.n → G.Bipartite →
      Canonical (phys C.K C.K C.W) x → overlap z z = 1 → deltaE C.K C.W x z ≤ ε k →
      Mstar - g / 4 ≤ (F.probe s hs0 hs1).score 1 k i z →
      (∀ a q, axisVar (quadrature q (lineOp (F.D a) k i)) z ≤ v) ∧
      (∀ p q, axisVar (quadrature q (lineOp (F.R p) k i)) z ≤ v) := by
    intro G C x z i F hG hB hcan hz hE hS
    have haxis : ∀ ax : TripAxes,
        axisVar (lineOp ((F.probe s hs0 hs1).M ax) k i) z < α * v := by
      intro ax
      by_contra hnot
      have hvar : α * v ≤ axisVar (lineOp ((F.probe s hs0 hs1).M ax) k i) z := le_of_not_gt hnot
      obtain ⟨z', hz', hzE, hzS⟩ := (F.probe s hs0 hs1).gain C hb zero_lt_one
        (mul_pos hα hv) hk hG hB hcan hz i hvar
      have hzE' : deltaE C.K C.W x z' ≤ ε j := by
        have h1 : deltaE C.K C.W x z ≤ 1 / (k : ℝ) := hE.trans (monTol_le_inv tol hk)
        change deltaE C.K C.W x z' ≤ 4 * (deltaE C.K C.W x z + M_cost / (k : ℝ)) at hzE
        linarith only [hzE, h1, hk_energy]
      have hzS' : Mstar + 3 * g / 4 ≤ (F.probe s hs0 hs1).score 1 k i z' := by
        rw [card_tripAxes] at hzS
        change (F.probe s hs0 hs1).score 1 k i z + 1 * (α * v)^2 / 4 -
          (1 + 2 * 1 * (40 : ℝ)) * (M_cost / (k : ℝ)) ≤ _ at hzS
        have h81 : (1 + 2 * 1 * (40 : ℝ)) * (M_cost / (k : ℝ)) ≤ g := by
          linarith only [hk_dist]
        linarith only [hzS, hS, h81, show g = (α * v)^2 / 8 from rfl]
      obtain ⟨t, ht⟩ := (F.probe s hs0 hs1).split zero_le_one hj hq0 i z'
      have hmem : (F.probe s hs0 hs1).score 1 j (lineSite i (j * t.val)) z' ∈ scores j :=
        ⟨G, C, x, z', lineSite i (j * t.val), F, hjk.trans hG, hB, hcan, hz', hzE', rfl⟩
      have hle := le_csSup (hbdd j hj) hmem
      linarith only [hzS', ht, hle, hMj_lt, hg]
    constructor
    · intro a q
      have h1 := haxis (Sum.inl (a, q))
      rw [F.probe_M_inl] at h1
      have h2 : α * v ≤ v := mul_le_of_le_one_left hv.le hα1
      linarith only [h1, h2]
    · intro p q
      have h1 := haxis (Sum.inr (p, q))
      rw [F.probe_M_inr, axisVar_smul_real, hs2] at h1
      have hlt : axisVar (quadrature q (lineOp (F.R p) k i)) z < v := by
        nlinarith only [h1, hα]
      exact hlt.le
  -- Step 6: Every good k-block yields a concrete blockLaw witness with real expectation ≥ c1 / 32.
  have hk_good_witness : ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x z : State G)
      (i : Site G) (F : TripFamily G r), k ≤ G.n → G.Bipartite →
      Canonical (phys C.K C.K C.W) x → overlap z z = 1 → deltaE C.K C.W x z ≤ ε k →
      Mstar - g / 4 ≤ (F.probe s hs0 hs1).score 1 k i z →
      ∃ A : Op G, (blockLaw Δ r k hk).allows G i A ∧ c1 / 32 ≤ dotR z (A z) := by
    intro G C x z i F hG hB hcan hz hE hS
    let Dline : Index → Op G := fun a => lineOp (F.D a) k i
    let Rline : Quad → Op G := fun q => lineOp (F.R q) k i
    let dvec : Index → ℂ := fun a => expect (Dline a) z
    let rvec : Quad → ℂ := fun q => expect (Rline q) z
    have hD_bnd (a : Index) : OpBound (Dline a) 1 := line_bound (F.D_unit a) hk i
    have hR_bnd (q : Quad) : OpBound (Rline q) 1 := line_bound (F.R_unit q) hk i
    have hK : (dvec, rvec) ∈ Kset d0 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [dvec, Dline, F.lineD_symm]
      · intro a; exact expect_norm_le (hD_bnd a) hz
      · intro q; exact expect_norm_le (hR_bnd q) hz
      · have hRsum : (∑ q : Quad, ‖rvec q‖^2) ≤ 16 := by
          refine (sum_le_sum (g := fun _ => (1 : ℝ)) (fun q _ => ?_)).trans (by simp [Quad, Index, Spin])
          exact pow_le_one₀ (norm_nonneg _) (expect_norm_le (hR_bnd q) hz)
        rw [F.probe_score_eq, hs2] at hS
        have h1 : α * ∑ q : Quad, ‖rvec q‖^2 ≤ 16 * α :=
          (mul_le_mul_of_nonneg_left hRsum hα.le).trans_eq (mul_comm α 16)
        change d0^2 ≤ ∑ a : Index, ‖dvec a‖^2
        linarith only [hS, h1, hMstar_ge, hgc, hαc, hd02]
      · intro S
        obtain ⟨W, _, hW, _, _, _⟩ := spin_rotation G S.columns
        have hy_norm : overlap (W z) (W z) = 1 := (hW.unitary z z).trans hz
        have hy_E : deltaE C.K C.W x (W z) ≤ ε k := by
          rw [hW.delta]; exact hE
        have hy_S : Mstar - g / 4 ≤ (F.probe s hs0 hs1).score 1 k i (W z) := by
          rw [F.probe_score_rotate hW]; exact hS
        have hsharpW := (hk_sharp C x (W z) i F hG hB hcan hy_norm hy_E hy_S).2
        have hpolW := hpol_bound k hk C x (W z) i F hB hcan hy_norm
          (hy_E.trans (monTol_le_tol tol hk))
        have hDmean : expect (Dline (0, 0)) (W z) = act (U2 S) dvec (0, 0) :=
          congrFun ((F.lineD_cov hW k i).mean hW.unitary z) (0, 0)
        have hRmean : expect (Rline ((0, 0), (0, 0))) (W z) = act (U4 S) rvec ((0, 0), (0, 0)) :=
          congrFun ((F.lineR_cov hW k i).mean hW.unitary z) ((0, 0), (0, 0))
        have hsec := second_moment_le (Rline ((0, 0), (0, 0))) hy_norm
        have hRvar : 2 * (axisVar (quadrature false (Rline ((0, 0), (0, 0)))) (W z) +
            axisVar (quadrature true (Rline ((0, 0), (0, 0)))) (W z)) ≤ 4 * v := by
          linarith only [hsharpW ((0, 0), (0, 0)) false, hsharpW ((0, 0), (0, 0)) true]
        change ‖expect (Dline (0, 0)) (W z)‖^4 ≤
          2 * dotR (Rline ((0, 0), (0, 0)) (W z)) (Rline ((0, 0), (0, 0)) (W z)) + d0^4 / 4 at hpolW
        rw [hDmean] at hpolW
        rw [hRmean] at hsec
        linarith only [hpolW, hsec, hRvar, hv_pol]
    have hsharpD := (hk_sharp C x z i F hG hB hcan hz hE hS).1
    rcases hgap dvec rvec hK with hBbig | hCbig
    · have happ := detOp_approx hD_bnd hz hv.le hsharpD
      have h4 : 4 * Real.sqrt v ≤ c1 / 2 := by
        have hsr0 : 0 ≤ Real.sqrt v := Real.sqrt_nonneg _
        linarith only [hv_sqrt, hsr0]
      have hnorm : c1 / 2 ≤ ‖expect (detOp Dline) z‖ := by
        have htr := norm_sub_norm_le (Bpoly dvec) (expect (detOp Dline) z)
        rw [norm_sub_rev] at htr
        linarith only [hBbig, happ, h4, htr]
      obtain ⟨φ, hφ, hφ'⟩ := magnetic_phase (expect (blockB F k i) z)
      refine ⟨star φ • blockB F k i, Or.inr ⟨F, star φ, by rw [norm_star, hφ], Or.inl rfl⟩, ?_⟩
      have hBnorm : c1 / 4 ≤ ‖expect (blockB F k i) z‖ := by
        change c1 / 4 ≤ ‖expect ((2 : ℂ)⁻¹ • detOp Dline) z‖
        rw [expect, LinearMap.smul_apply, ov_smul, ← expect, norm_mul,
          show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num]
        linarith only [hnorm]
      have hre : dotR z ((star φ • blockB F k i) z) = ‖expect (blockB F k i) z‖ := by
        rw [LinearMap.smul_apply, dotR, ov_smul, ← expect, hφ']
      rw [hre]
      linarith only [hBnorm, hc1]
    · have happ := cop_approx hD_bnd hR_bnd hz hv.le hsharpD
      have hnorm : c1 / 2 ≤ ‖expect (cop Dline Rline) z‖ := by
        have htr := norm_sub_norm_le (Cpoly dvec rvec) (expect (cop Dline Rline) z)
        rw [norm_sub_rev] at htr
        linarith only [hCbig, happ, hv_sqrt, htr]
      obtain ⟨φ, hφ, hφ'⟩ := magnetic_phase (expect (blockC F k i) z)
      refine ⟨star φ • blockC F k i, Or.inr ⟨F, star φ, by rw [norm_star, hφ], Or.inr rfl⟩, ?_⟩
      have hCnorm : c1 / 32 ≤ ‖expect (blockC F k i) z‖ := by
        change c1 / 32 ≤ ‖expect ((16 : ℂ)⁻¹ • cop Dline Rline) z‖
        rw [expect, LinearMap.smul_apply, ov_smul, ← expect, norm_mul,
          show ‖(16 : ℂ)⁻¹‖ = (16 : ℝ)⁻¹ by norm_num]
        linarith only [hnorm]
      have hre : dotR z ((star φ • blockC F k i) z) = ‖expect (blockC F k i) z‖ := by
        rw [LinearMap.smul_apply, dotR, ov_smul, ← expect, hφ']
      rw [hre]
      exact hCnorm
  -- Step 7: Apply QuietMeans at the fixed radius `3*k + r` and contradict via a long multiple `M = q * k`.
  let σ : ℝ := 3 * (c1 / 32) / (5 * (k : ℝ))
  have hσ : 0 < σ := by unfold σ; positivity
  obtain ⟨N1, ε1, hε1, hsmall⟩ := (blockLaw Δ r k hk).real_small (hquiet k hk) hσ
  obtain ⟨N2, hN2⟩ := exists_nat_gt (1 / ε1)
  let q : ℕ := max 1 (max N1 N2)
  have hq : 0 < q := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let M : ℕ := q * k
  have hM : 0 < M := Nat.mul_pos hq hk
  have hMN1 : N1 ≤ M :=
    ((le_max_left N1 N2).trans (le_max_right 1 _)).trans (Nat.le_mul_of_pos_right q hk)
  have hMN2 : N2 ≤ M :=
    ((le_max_right N1 N2).trans (le_max_right 1 _)).trans (Nat.le_mul_of_pos_right q hk)
  have hεM_le : ε M ≤ ε1 := by
    have h1 := monTol_le_inv tol hM
    have h2 : 1 / (M : ℝ) ≤ ε1 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hM)]
      have h3 := (div_lt_iff₀ hε1).mp (hN2.trans_le (Nat.cast_le.mpr hMN2))
      linarith only [h3]
    exact h1.trans h2
  have hMk : k ≤ M := Nat.le_mul_of_pos_left k hq
  obtain ⟨_, ⟨G, C, x, z, i, F, hG, hB, hcan, hz, hE, rfl⟩, hS_M⟩ :=
    exists_lt_of_lt_csSup (hne M hM) (sub_lt_self (sSup (scores M)) (by positivity : 0 < g / 16))
  have hS_M' : Mstar - g / 16 ≤ (F.probe s hs0 hs1).score 1 M i z := by
    linarith only [hS_M, hMstar_le M hM]
  -- Step 8: At least 60% of the q subblocks of length k are good.
  let subScore (l : Fin q) : ℝ := (F.probe s hs0 hs1).score 1 k (lineSite i (k * l.val)) z
  let Good : Finset (Fin q) := univ.filter (fun l => Mstar - g / 4 ≤ subScore l)
  have hsub_le (l : Fin q) : subScore l ≤ Mstar + g / 16 := by
    have hle := hk_le_Mj C x z (lineSite i (k * l.val)) F (hMk.trans hG) hB hcan hz
      (hE.trans (monTol_anti tol hMk))
    linarith only [hle, hMj_lt]
  have hsum_ge : (q : ℝ) * (Mstar - g / 16) ≤ ∑ l : Fin q, subScore l := by
    have h1 := mul_le_mul_of_nonneg_left hS_M' (Nat.cast_nonneg q)
    exact h1.trans (F.probe_score_avg s hs0 hs1 hk hq i z)
  have hsum_le : (∑ l : Fin q, subScore l) ≤
      (Good.card : ℝ) * (Mstar + g / 16) +
        ((q - Good.card : ℕ) : ℝ) * (Mstar - g / 4) := by
    rw [← sum_filter_add_sum_filter_not univ (fun l : Fin q => Mstar - g / 4 ≤ subScore l)]
    have h1 : (∑ l ∈ Good, subScore l) ≤ (Good.card : ℝ) * (Mstar + g / 16) := by
      refine (sum_le_sum (fun l _ => hsub_le l)).trans ?_
      rw [sum_const, nsmul_eq_mul]
    have hbad_card : (univ.filter (fun l : Fin q => ¬ Mstar - g / 4 ≤ subScore l)).card =
        q - Good.card := by
      have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin q)))
        (p := fun l : Fin q => Mstar - g / 4 ≤ subScore l)
      rw [card_univ, Fintype.card_fin] at htot
      change Good.card + (univ.filter (fun l : Fin q => ¬ Mstar - g / 4 ≤ subScore l)).card = q at htot
      omega
    have h2 : (∑ l ∈ univ.filter (fun l : Fin q => ¬ Mstar - g / 4 ≤ subScore l), subScore l) ≤
        ((q - Good.card : ℕ) : ℝ) * (Mstar - g / 4) := by
      refine (sum_le_sum (fun l hl => (lt_of_not_ge (mem_filter.mp hl).2).le)).trans ?_
      rw [sum_const, hbad_card, nsmul_eq_mul]
    exact add_le_add h1 h2
  have hgood_card : (3 / 5 : ℝ) * (q : ℝ) ≤ (Good.card : ℝ) := by
    have hle_q : Good.card ≤ q := (card_le_univ Good).trans (by simp)
    have hsub_cast : ((q - Good.card : ℕ) : ℝ) = (q : ℝ) - (Good.card : ℝ) :=
      Nat.cast_sub hle_q
    rw [hsub_cast] at hsum_le
    have hdiff : (q : ℝ) * (Mstar - g / 16) ≤
        (Good.card : ℝ) * (Mstar + g / 16) + ((q : ℝ) - (Good.card : ℝ)) * (Mstar - g / 4) :=
      hsum_ge.trans hsum_le
    nlinarith only [hdiff, hg]
  -- Step 9: Place the normalized charge-4 scalar at the head of each good k-block and 0 elsewhere.
  have hgood_ex (l : Fin q) (hl : l ∈ Good) :
      ∃ A : Op G, (blockLaw Δ r k hk).allows G (lineSite i (k * l.val)) A ∧
        c1 / 32 ≤ dotR z (A z) :=
    hk_good_witness C x z (lineSite i (k * l.val)) F (hMk.trans hG) hB hcan hz
      (hE.trans (monTol_anti tol hMk)) (mem_filter.mp hl).2
  let isHead (u : Site G) : Prop := ∃ l : Fin q, l ∈ Good ∧ lineSite i (k * l.val) = u
  let O : Site G → Op G := fun u =>
    if h : isHead u then
      (hgood_ex h.choose h.choose_spec.1).choose
    else 0
  have hO_allow (u : Site G) : (blockLaw Δ r k hk).allows G u (O u) := by
    dsimp only [O]
    split_ifs with h
    · set A := (hgood_ex h.choose h.choose_spec.1).choose
      have hallow : (blockLaw Δ r k hk).allows G (lineSite i (k * h.choose.val)) A :=
        (hgood_ex h.choose h.choose_spec.1).choose_spec.1
      rw [h.choose_spec.2] at hallow
      exact hallow
    · exact Or.inl rfl
  have hO_nonneg (u : Site G) : 0 ≤ dotR z (O u z) := by
    dsimp only [O]
    split_ifs with h
    · have hge := (hgood_ex h.choose h.choose_spec.1).choose_spec.2
      linarith only [hge, hc1]
    · simp [dotR, overlap]
  have hO_good (l : Fin q) (hl : l ∈ Good) : c1 / 32 ≤ dotR z (O (lineSite i (k * l.val)) z) := by
    have hh : isHead (lineSite i (k * l.val)) := ⟨l, hl, rfl⟩
    dsimp only [O]
    rw [dite_eq_left hh]
    exact (hgood_ex hh.choose hh.choose_spec.1).choose_spec.2
  have hkl_lt (l : Fin q) : k * l.val < M := by
    have hlt : k * l.val < k * q := Nat.mul_lt_mul_of_pos_left l.isLt hk
    simpa only [M, Nat.mul_comm q k] using hlt
  have hinj : Function.Injective (fun l : Fin q => (⟨k * l.val, hkl_lt l⟩ : Fin M)) := by
    intro a b hab
    have hval : k * a.val = k * b.val := congrArg Fin.val hab
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hk hval)
  let emb : Fin q ↪ Fin M := ⟨fun l => ⟨k * l.val, hkl_lt l⟩, hinj⟩
  have hsum_O : (Good.card : ℝ) * (c1 / 32) ≤ ∑ t : Fin M, dotR z (O (lineSite i t) z) := by
    have h1 : (∑ t ∈ Good.map emb, dotR z (O (lineSite i t) z)) ≤
        ∑ t : Fin M, dotR z (O (lineSite i t) z) :=
      sum_le_univ_sum_of_nonneg (fun t => hO_nonneg _)
    rw [sum_map] at h1
    refine le_trans ?_ h1
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun l hl => hO_good l hl)
  have hline_ge : σ ≤ dotR z (lineOp O M i z) := by
    rw [lineOp_dot]
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    rw [le_inv_mul_iff₀ hMpos]
    have hprod : (M : ℝ) * σ = (3 / 5 : ℝ) * (q : ℝ) * (c1 / 32) := by
      have hMcast : (M : ℝ) = (q : ℝ) * (k : ℝ) := by simp [M]
      rw [hMcast]
      unfold σ
      have hkpos : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
      field_simp [hkpos]
    rw [hprod]
    exact (mul_le_mul_of_nonneg_right hgood_card (by positivity)).trans hsum_O
  have hline_lt := hsmall C x z i O hO_allow hMN1 hG hB hcan hz (hE.trans hεM_le)
  exact hline_lt.not_ge hline_ge

/-- Conditional corollary recording the exact dressed-scalar bridge
`∀ r', (dressed Δ r' 2).QuietMeans R l u b w`. -/
theorem triplet_no_start_of_dressed (Δ R r : ℕ) {l u b w c0 : ℝ}
    (hl : 0 < l) (hb : 0 < b) (hc0 : 0 < c0)
    (hdressed : ∀ r' : ℕ, (dressed Δ r' 2).QuietMeans R l u b w)
    (hstart : ∀ (m : ℕ), 0 < m → ∀ (ε : ℝ), 0 < ε →
      ∃ (G : Graph Δ) (C : Couplings G l u b w R) (x z : State G)
        (i : Site G) (F : TripFamily G r),
        m ≤ G.n ∧ G.Bipartite ∧ Canonical (phys C.K C.K C.W) x ∧
        overlap z z = 1 ∧ deltaE C.K C.W x z ≤ ε ∧
        c0 ≤ ∑ a : Index, ‖expect (lineOp (F.D a) m i) z‖^2) : False :=
  triplet_no_start_of_quiet Δ R r hl hb hc0
    (fun k hk => blockLaw_of_dressed hk (hdressed (3 * k + r))) hstart

/-- Unconditional exclusion of persistent triplet order on long low-energy segments. -/
theorem triplet_no_start (Δ R r : ℕ) {l u b w c0 : ℝ}
    (hl : 0 < l) (hb : 0 < b) (hc0 : 0 < c0)
    (hstart : ∀ (m : ℕ), 0 < m → ∀ (ε : ℝ), 0 < ε →
      ∃ (G : Graph Δ) (C : Couplings G l u b w R) (x z : State G)
        (i : Site G) (F : TripFamily G r),
        m ≤ G.n ∧ G.Bipartite ∧ Canonical (phys C.K C.K C.W) x ∧
        overlap z z = 1 ∧ deltaE C.K C.W x z ≤ ε ∧
        c0 ≤ ∑ a : Index, ‖expect (lineOp (F.D a) m i) z‖^2) : False :=
  triplet_no_start_of_quiet Δ R r hl hb hc0
    (fun k hk => blockLaw_quiet Δ R r k hk hl hb) hstart

/-- Uniform volume decay of the whole-lattice triplet pair norm on any fixed-range
triplet family in any half-filled ground state. -/
theorem triplet_no_large_signal (Δ R r : ℕ) {l u b w σ : ℝ}
    (hl : 0 < l) (hb : 0 < b) (hσ : 0 < σ) :
    ∃ N : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x : State G)
      (F : TripFamily G r) (a : Index), N ≤ G.n → G.Bipartite →
      Canonical (phys C.K C.K C.W) x →
      dotR (whole (F.D a) x) (whole (F.D a) x) < σ := by
  by_contra! h
  refine triplet_no_start Δ R r (l := l) (u := u) (w := w) hl hb
    (c0 := (σ / 2)^2) (by positivity) ?_
  intro m hm ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (cost Δ R r u w / ε)
  obtain ⟨G, C, x, F, a, hG, hB, hcan, hv⟩ := h (N + m + 4)
  obtain ⟨z, i, hz, hE, hD⟩ := trial C hb hB hcan (F.D a) (F.D_unit a)
    (by decide : 0 < 2) (by omega : 2 * 2 ≤ G.n) (F.D_lowers a) hm hv
  have hE' : deltaE C.K C.W x z ≤ ε := by
    refine hE.trans ?_
    rw [div_le_iff₀ (Nat.cast_pos.mpr G.pos), mul_comm ε]
    exact ((div_lt_iff₀ hε).mp (hN.trans_le (Nat.cast_le.mpr (by omega : N ≤ G.n)))).le
  have hnorm : (σ / 2)^2 ≤ ∑ a' : Index, ‖expect (lineOp (F.D a') m i) z‖^2 := by
    have h1 : σ / 2 ≤ ‖expect (lineOp (F.D a) m i) z‖ :=
      hD.trans (Complex.re_le_norm _)
    have h2 : (σ / 2)^2 ≤ ‖expect (lineOp (F.D a) m i) z‖^2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    exact h2.trans (single_le_sum (f := fun a' : Index => ‖expect (lineOp (F.D a') m i) z‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ a))
  exact ⟨G, C, x, z, i, F, by omega, hB, hcan, hz, hE', hnorm⟩

#print axioms blockLaw_quiet
#print axioms triplet_no_start_of_dressed
#print axioms triplet_no_start
#print axioms triplet_no_large_signal
end Hubbard.GraphPair.Reflect.Extended.Triplet
