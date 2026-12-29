module
public import NoGo.TripletReadout
public import NoGo.Invariant
@[expose] public section

/-!
# Local spinor fields, charge, and spin invariance

Here a positive `Grade` is a lowering charge, counted in electron units.
The dual spinor is `(c†↓, -c†↑)`. It transforms by exactly the same matrix
as the annihilator spinor, with the physical order of factors unchanged.
-/

noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound Rotation
variable {Δ r m : ℕ} {G : Graph Δ} {A B W : Op G} {k d : ℤ} {S : Frame}

def Grade (k : ℤ) (A : Op G) := bracket (totalN G) A = (-(k:ℂ)) • A

lemma totalN_eq_density : totalN G = Hubbard.GraphPair.density (fun _ : Site G => (1 : ℝ)) := by
  simp [totalN, Hubbard.GraphPair.density]

lemma Grade.zero (k : ℤ) : Grade k (0 : Op G) := by simp [Grade, bracket]
lemma Grade.one : Grade 0 (1 : Op G) := by simp [Grade, bracket]

lemma Grade.scale (h : Grade k A) (c : ℂ) : Grade k (c • A) := by
  rw [Grade, ← adLeft_apply, map_smul, adLeft_apply, h, smul_comm]

lemma Grade.neg (h : Grade k A) : Grade k (-A) := by
  rw [Grade, ← adLeft_apply, map_neg, adLeft_apply, h, smul_neg]

lemma Grade.add (h : Grade k A) (g : Grade k B) : Grade k (A + B) := by
  rw [Grade, ← adLeft_apply, map_add, adLeft_apply, adLeft_apply, h, g, smul_add]

lemma Grade.sub (h : Grade k A) (g : Grade k B) : Grade k (A - B) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

lemma Grade.mul (h : Grade k A) (g : Grade d B) : Grade (k + d) (A * B) := by
  rw [Grade, bracket_deriv, h, g, smul_mul_assoc, mul_smul_comm, Int.cast_add, neg_add, add_smul]

lemma Grade.sum {J : Type} [Fintype J] {X : J → Op G} (h : ∀ i, Grade k (X i)) :
    Grade k (∑ i, X i) := by
  rw [Grade, ← adLeft_apply, map_sum, Finset.smul_sum]
  exact sum_congr rfl (fun i _ => h i)

lemma Grade.line {F : Site G → Op G} (h : ∀ i, Grade k (F i)) (m : ℕ) (i : Site G) :
    Grade k (lineOp F m i) :=
  (Grade.sum (X := fun j : Fin m => F (lineSite i j)) (fun _ => h _)).scale _

lemma Grade.ann (a : Mode G) : Grade 1 (Hubbard.GraphPair.ann a) := by
  rw [Grade, totalN_eq_density, density_ann]
  simp

lemma Grade.cre (a : Mode G) : Grade (-1) (Hubbard.GraphPair.cre a) := by
  rw [Grade, totalN_eq_density, density_cre]
  simp

lemma dag_sub (X Y : Op G) : dag (X - Y) = dag X - dag Y := by
  apply dag_unique
  intro x y
  rw [LinearMap.sub_apply, LinearMap.sub_apply, ov_sub]
  simp only [sub_eq_add_neg, plus_left, ← neg_one_smul ℂ (Y x), ov_smul_left,
    star_neg, star_one, neg_mul, one_mul, dag_ov]

lemma dag_neg (X : Op G) : dag (-X) = -dag X := by
  rw [← zero_sub, dag_sub, show dag (0 : Op G) = 0 from dag_unique (by simp [overlap]), zero_sub]

lemma Grade.dagger (h : Grade k A) : Grade (-k) (dag A) := by
  have hn : dag (totalN G) = totalN G := by
    simp only [totalN, number, dag_sum, dag_mul, dag_ann, dag_cre]
  have hg := congrArg dag h
  rw [bracket, dag_sub, dag_mul, dag_mul, hn, dag_smul, star_neg, star_intCast] at hg
  rw [Grade, bracket, ← neg_sub, hg, Int.cast_neg, neg_neg]
  module

def Scalar (A : Op G) := ∀ (S : Frame) (W : Op G), Implements (spin G) S.matrix W → Commute A W

lemma Scalar.zero : Scalar (0 : Op G) := fun _ _ _ => Commute.zero_left _
lemma Scalar.one : Scalar (1 : Op G) := fun _ _ _ => Commute.one_left _
lemma Scalar.scale (ha : Scalar A) (c : ℂ) : Scalar (c • A) := fun S W h => (ha S W h).smul_left _
lemma Scalar.neg (ha : Scalar A) : Scalar (-A) := by
  rw [← neg_one_smul ℂ A]
  exact ha.scale _
lemma Scalar.add (ha : Scalar A) (hb : Scalar B) : Scalar (A + B) :=
  fun S W h => (ha S W h).add_left (hb S W h)
lemma Scalar.sub (ha : Scalar A) (hb : Scalar B) : Scalar (A - B) :=
  fun S W h => (ha S W h).sub_left (hb S W h)
lemma Scalar.mul (ha : Scalar A) (hb : Scalar B) : Scalar (A * B) :=
  fun S W h => (ha S W h).mul_left (hb S W h)
lemma Scalar.sum {J : Type} [Fintype J] {X : J → Op G} (h : ∀ i, Scalar (X i)) :
    Scalar (∑ i, X i) :=
  fun S W hw => Commute.sum_left _ _ _ (fun i _ => h i S W hw)
lemma Scalar.dagger (ha : Scalar A) : Scalar (dag A) :=
  fun S W h => dag_rotate h.unitary (ha S W h).eq

lemma Bundle.Synth.scalar {D : Bundle Δ} {A : D.Ops} (ha : D.Synth r k A) (i : D.I) :
    Scalar (A i) := by
  induction ha with
  | zero => exact Scalar.zero
  | term s f hc => exact (show Scalar (Bundle.wordOp s f i) from
      fun _ _ h => signed_pair_invariant h _ _).scale _
  | add _ _ h g => exact h.add g

def dressed (Δ r : ℕ) (k : ℤ) : Law Δ r where
  allows := fun _ i X => LocalUnit i r X ∧ Grade (2 * k) X ∧ Scalar X
  loc := fun h => h.1
  scale := fun h hc => ⟨h.1.scale hc, h.2.1.scale _, h.2.2.scale _⟩

def psi (e : Bool) (x : Site G) (s : Spin) : Op G :=
  if e then (if s = 0 then cre (x, 1) else -cre (x, 0)) else ann (x, s)

lemma psi_grade (e : Bool) (x : Site G) (s : Spin) : Grade (weight e) (psi e x s) := by
  cases e
  · exact Grade.ann _
  · by_cases hs : s = 0 <;> simp only [psi, weight, ↓reduceIte, hs]
    · exact Grade.cre _
    · exact (Grade.cre _).neg

lemma psi_odd {x : Site G} {t : Finset (Site G)} (hx : x ∈ t) (e : Bool) (s : Spin) :
    OddAt t (psi e x s) := by
  cases e
  · exact .destroy hx _
  · by_cases hs : s = 0 <;> simp only [psi, ↓reduceIte, hs]
    · exact .create hx _
    · rw [← neg_one_smul ℂ]
      exact (OddAt.create hx _).scale _

lemma psi_contract (e : Bool) (x : Site G) (s : Spin) : Contract (psi e x s) := by
  cases e
  · exact ann_contract _
  · by_cases hs : s = 0 <;> simp only [psi, ↓reduceIte, hs]
    · exact cre_contract _
    · exact Measurement.neg_contract (cre_contract _)

lemma op_mul_neg (A B : Op G) : A * (-B) = -(A * B) := by
  ext z; simp

lemma op_neg_mul (A B : Op G) : (-A) * B = -(A * B) := by
  ext z; simp

lemma psi_cov (h : Implements (spin G) S.matrix W) (e : Bool) (x : Site G) :
    Cov W S.entry (psi e x) := by
  cases e
  · exact h.ann_rotate x
  · intro s
    have h0 : psi true x 0 = cre (x, 1) := by simp [psi]
    have h1 : psi true x 1 = -cre (x, 0) := by simp [psi]
    fin_cases s
    · rw [Fin.sum_univ_two]
      change psi true x 0 * W = S.entry 0 0 • (W * psi true x 0) + S.entry 0 1 • (W * psi true x 1)
      rw [h0, h1, h.cre_rotate, Fin.sum_univ_two, op_mul_neg, smul_neg]
      simp only [Frame.matrix, Matrix.of_apply, Frame.entry, ↓reduceIte,
        show (1 : Spin) ≠ 0 by decide, star_neg, star_star]
      module
    · rw [Fin.sum_univ_two]
      change psi true x 1 * W = S.entry 1 0 • (W * psi true x 0) + S.entry 1 1 • (W * psi true x 1)
      rw [h0, h1, op_neg_mul, h.cre_rotate, Fin.sum_univ_two, op_mul_neg, smul_neg]
      simp only [Frame.matrix, Matrix.of_apply, Frame.entry, ↓reduceIte,
        show (1 : Spin) ≠ 0 by decide]
      module

lemma spinor_unit {o x y : Site G} (hx : Near r o x) (hy : Near r o y)
    (e f : Bool) (s t : Spin) : LocalUnit o r (psi e x s * psi f y t) :=
  ⟨(psi_odd (mem_ball.mpr hx) _ _).join (psi_odd (mem_ball.mpr hy) _ _),
   unit ((psi_contract _ _ _).mul (psi_contract _ _ _))⟩

lemma local_line {i : Site G} {F : Site G → Op G}
    (hf : ∀ j, LocalUnit j r (F j)) (hm : 0 < m) :
    LocalUnit i (3 * m + r) (lineOp F m i) := by
  refine ⟨(EvenAt.sum (f := fun a : Fin m => F (lineSite i a)) ?_).scale _, line_bound hf hm i⟩
  intro a
  apply (hf _).loc.mono
  intro j hj
  exact mem_ball.mpr (((lineSite_reach i a).mono (Nat.mul_le_mul_left 3 a.isLt.le)).trans
    (mem_ball.mp hj))

lemma local_zero (o : Site G) (r : ℕ) : LocalUnit o r (0 : Op G) :=
  ⟨EvenAt.zero, by intro x; rw [LinearMap.zero_apply, length_zero, one_mul]; exact length_nonneg _⟩

lemma local_half_add {o : Site G} (ha : LocalUnit o r A) (hb : LocalUnit o r B) :
    LocalUnit o r ((2 : ℂ)⁻¹ • (A + B)) :=
  ⟨(ha.loc.add hb.loc).scale _, half ha.bnd hb.bnd⟩

/-! ### Local site orbitals shared by both reductions -/

def deltaOrb (x : Site G) : Orbital G := fun j => if j = x then 1 else 0

lemma deltaOrb_onBall {o x : Site G} (hx : Near r o x) : OnBall o r (deltaOrb x) where
  norm := by
    have h : ∀ j : Site G, ‖deltaOrb x j‖ ^ 2 = if j = x then (1 : ℝ) else 0 := fun j => by
      by_cases hj : j = x <;> simp [deltaOrb, hj]
    simp [h]
  outside i hi := by
    unfold deltaOrb
    split_ifs with h
    · exact (hi (h ▸ hx)).elim
    · rfl

lemma packet_deltaOrb (x : Site G) (s : Spin) : packet (deltaOrb x) s = ann (x, s) := by
  simp [packet, deltaOrb]

#print axioms psi_cov
end Hubbard.GraphPair.Reflect.Extended.Triplet
