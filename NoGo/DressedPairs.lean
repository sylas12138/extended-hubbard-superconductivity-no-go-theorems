module
public import NoGo.DressedFields
@[expose] public section

/-!
# Singlet pair contractions, hopping commutators, and uniform `Synth` membership

Every spin-singlet bilinear `pairOp e₁ e₂ x y = ∑ s t, eps s t • psi e₁ x s * psi e₂ y t`
belongs uniformly to `Bundle.Synth D r (pairWeight e₁ e₂)` at the *same* radius `r`,
without auxiliary sites or any minimum-volume hypothesis. In particular, the spin-summed
hopping/density operator `E_{yx}` is recovered directly from `[b_x, B†_{xy}]`.
-/

noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound Rotation
variable {Δ r : ℕ} {G : Graph Δ}

def onsitePair (x : Site G) : Op G := channel (deltaOrb x) (deltaOrb x)

lemma onsitePair_eq (x : Site G) : onsitePair x = ann (x, 1) * ann (x, 0) := by
  simp [onsitePair, channel, packet_deltaOrb]

lemma dag_onsitePair_eq (x : Site G) : dag (onsitePair x) = cre (x, 0) * cre (x, 1) := by
  rw [onsitePair_eq, dag_mul, dag_ann, dag_ann]

def invSqrt2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

lemma invSqrt2_mul_self : invSqrt2 * invSqrt2 = (2 : ℂ)⁻¹ := by
  unfold invSqrt2
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma norm_invSqrt2_sq : ‖invSqrt2‖ ^ 2 = (2 : ℝ)⁻¹ := by
  unfold invSqrt2
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
    inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

lemma star_invSqrt2 : star invSqrt2 = invSqrt2 := by
  simp [invSqrt2]

def plusOrb (x y : Site G) : Orbital G :=
  fun j => if j = x then invSqrt2 else if j = y then invSqrt2 else 0

def minusOrb (x y : Site G) : Orbital G :=
  fun j => if j = x then invSqrt2 else if j = y then -invSqrt2 else 0

lemma plusOrb_onBall {o x y : Site G} (hx : Near r o x) (hy : Near r o y) (hne : x ≠ y) :
    OnBall o r (plusOrb x y) where
  norm := by
    have hsum : (∑ j : Site G, ‖plusOrb x y j‖ ^ 2) =
        ∑ j : Site G, ((if j = x then (2 : ℝ)⁻¹ else 0) + (if j = y then (2 : ℝ)⁻¹ else 0)) := by
      refine sum_congr rfl fun j _ => ?_
      by_cases hjx : j = x
      · subst hjx; simp [plusOrb, hne, norm_invSqrt2_sq]
      · by_cases hjy : j = y
        · subst hjy; simp [plusOrb, hjx, norm_invSqrt2_sq]
        · simp [plusOrb, hjx, hjy]
    rw [hsum, sum_add_distrib]
    simp only [sum_ite_eq', mem_univ, ite_true]
    norm_num
  outside i hi := by
    unfold plusOrb
    split_ifs with h1 h2
    · exact (hi (h1 ▸ hx)).elim
    · exact (hi (h2 ▸ hy)).elim
    · rfl

lemma minusOrb_onBall {o x y : Site G} (hx : Near r o x) (hy : Near r o y) (hne : x ≠ y) :
    OnBall o r (minusOrb x y) where
  norm := by
    have hsum : (∑ j : Site G, ‖minusOrb x y j‖ ^ 2) =
        ∑ j : Site G, ((if j = x then (2 : ℝ)⁻¹ else 0) + (if j = y then (2 : ℝ)⁻¹ else 0)) := by
      refine sum_congr rfl fun j _ => ?_
      by_cases hjx : j = x
      · subst hjx; simp [minusOrb, hne, norm_invSqrt2_sq]
      · by_cases hjy : j = y
        · subst hjy; simp [minusOrb, hjx, norm_invSqrt2_sq]
        · simp [minusOrb, hjx, hjy]
    rw [hsum, sum_add_distrib]
    simp only [sum_ite_eq', mem_univ, ite_true]
    norm_num
  outside i hi := by
    unfold minusOrb
    split_ifs with h1 h2
    · exact (hi (h1 ▸ hx)).elim
    · exact (hi (h2 ▸ hy)).elim
    · rfl

lemma packet_plusOrb {x y : Site G} (hne : x ≠ y) (s : Spin) :
    packet (plusOrb x y) s = invSqrt2 • (ann (x, s) + ann (y, s)) := by
  have hsum : (∑ j : Site G, plusOrb x y j • ann (j, s)) =
      ∑ j : Site G, ((if j = x then invSqrt2 • ann (j, s) else 0) +
        (if j = y then invSqrt2 • ann (j, s) else 0)) := by
    refine sum_congr rfl fun j _ => ?_
    by_cases hjx : j = x
    · subst hjx; simp [plusOrb, hne]
    · by_cases hjy : j = y
      · subst hjy; simp [plusOrb, hjx]
      · simp [plusOrb, hjx, hjy]
  rw [packet, hsum, sum_add_distrib]
  simp only [sum_ite_eq', mem_univ, ite_true, smul_add]

lemma packet_minusOrb {x y : Site G} (hne : x ≠ y) (s : Spin) :
    packet (minusOrb x y) s = invSqrt2 • (ann (x, s) - ann (y, s)) := by
  have hsum : (∑ j : Site G, minusOrb x y j • ann (j, s)) =
      ∑ j : Site G, ((if j = x then invSqrt2 • ann (j, s) else 0) +
        (if j = y then (-invSqrt2) • ann (j, s) else 0)) := by
    refine sum_congr rfl fun j _ => ?_
    by_cases hjx : j = x
    · subst hjx; simp [minusOrb, hne]
    · by_cases hjy : j = y
      · subst hjy; simp [minusOrb, hjx]
      · simp [minusOrb, hjx, hjy]
  rw [packet, hsum, sum_add_distrib]
  simp only [sum_ite_eq', mem_univ, ite_true]
  module

/-- Spin-singlet bilinear built from two `psi` doublets. -/
def pairOp (e₁ e₂ : Bool) (x y : Site G) : Op G :=
  ∑ s : Spin, ∑ t : Spin, eps s t • (psi e₁ x s * psi e₂ y t)

def pairWeight (e₁ e₂ : Bool) : ℤ := if e₁ = e₂ then weight e₁ else 0

lemma two_mul_pairWeight (e₁ e₂ : Bool) : 2 * pairWeight e₁ e₂ = weight e₁ + weight e₂ := by
  cases e₁ <;> cases e₂ <;> decide

def hopOp (x y : Site G) : Op G := cre (x, 0) * ann (y, 0) + cre (x, 1) * ann (y, 1)

lemma pairOp_expand (e₁ e₂ : Bool) (x y : Site G) :
    pairOp e₁ e₂ x y = psi e₁ x 0 * psi e₂ y 1 - psi e₁ x 1 * psi e₂ y 0 := by
  simp only [pairOp, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, eps, one_ne_zero, ite_true,
    ite_false, zero_smul, one_smul, zero_add, add_zero]
  module

lemma pairOp_ff_eq (x : Site G) :
    pairOp false false x x = (-2 : ℂ) • onsitePair x := by
  rw [pairOp_expand, onsitePair_eq]
  simp only [psi, Bool.false_eq_true, ite_false]
  rw [swap_ann_ann (x, 0) (x, 1)]
  module

lemma pairOp_ff_ne {x y : Site G} (hne : x ≠ y) :
    pairOp false false x y =
      channel (minusOrb x y) (minusOrb x y) - channel (plusOrb x y) (plusOrb x y) := by
  rw [pairOp_expand, channel, channel, packet_minusOrb hne, packet_minusOrb hne,
    packet_plusOrb hne, packet_plusOrb hne]
  simp only [psi, Bool.false_eq_true, ite_false]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    invSqrt2_mul_self]
  simp only [sub_mul, mul_sub, add_mul, mul_add]
  have h1 : ann (y, 1) * ann (x, 0) = -(ann (x, 0) * ann (y, 1)) := swap_ann_ann _ _
  rw [h1]
  module

lemma dag_pairOp_ff (x y : Site G) : dag (pairOp false false x y) = -pairOp true true x y := by
  rw [pairOp_expand, pairOp_expand]
  simp only [psi, Bool.false_eq_true, ite_false, ite_true, Fin.zero_eta, Fin.mk_one, one_ne_zero,
    op_mul_neg, op_neg_mul, dag_sub, dag_mul, dag_ann]
  have h1 : cre (y, 1) * cre (x, 0) = -(cre (x, 0) * cre (y, 1)) :=
    cre_cre (y, 1) (x, 0) (by simp)
  have h2 : cre (y, 0) * cre (x, 1) = -(cre (x, 1) * cre (y, 0)) :=
    cre_cre (y, 0) (x, 1) (by simp)
  rw [h1, h2]
  module

lemma pairOp_tt_eq (x : Site G) :
    pairOp true true x x = (2 : ℂ) • dag (onsitePair x) := by
  have h := congrArg (fun X => -X) (dag_pairOp_ff x x)
  rw [neg_neg, pairOp_ff_eq, dag_smul] at h
  rw [← h]
  simp only [star_neg, star_ofNat]
  module

lemma pairOp_tt_ne {x y : Site G} (hne : x ≠ y) :
    pairOp true true x y =
      dag (channel (plusOrb x y) (plusOrb x y)) - dag (channel (minusOrb x y) (minusOrb x y)) := by
  have h := congrArg (fun X => -X) (dag_pairOp_ff x y)
  rw [neg_neg, pairOp_ff_ne hne, dag_sub] at h
  rw [← h]
  module

lemma pairOp_tf (x y : Site G) : pairOp true false x y = hopOp x y := by
  rw [pairOp_expand, hopOp]
  simp only [psi, ite_true, Bool.false_eq_true, ite_false, Fin.zero_eta, Fin.mk_one, one_ne_zero,
    op_neg_mul, sub_neg_eq_add, add_comm]

lemma pairOp_ft (x y : Site G) :
    pairOp false true x y = hopOp y x - (if x = y then (2 : ℂ) else 0) • (1 : Op G) := by
  rw [pairOp_expand, hopOp]
  simp only [psi, ite_true, Bool.false_eq_true, ite_false, Fin.zero_eta, Fin.mk_one, one_ne_zero,
    op_mul_neg]
  have h0 : ann (x, 0) * cre (y, 0) = (if x = y then 1 else 0) - cre (y, 0) * ann (x, 0) := by
    have := swap_ann_cre (x, 0) (y, 0)
    have heq : ((x, (0 : Spin)) = (y, 0)) ↔ x = y := by simp
    simp only [heq] at this
    exact eq_sub_of_add_eq this
  have h1 : ann (x, 1) * cre (y, 1) = (if x = y then 1 else 0) - cre (y, 1) * ann (x, 1) := by
    have := swap_ann_cre (x, 1) (y, 1)
    have heq : ((x, (1 : Spin)) = (y, 1)) ↔ x = y := by simp
    simp only [heq] at this
    exact eq_sub_of_add_eq this
  rw [h0, h1]
  by_cases hxy : x = y <;> simp only [hxy, ite_true, ite_false] <;> module

/-- Onsite commutator `[b_x, b_x†] = 1 - E_{xx}`. -/
lemma bracket_onsite_self (x : Site G) :
    bracket (onsitePair x) (dag (onsitePair x)) = (1 : Op G) - hopOp x x := by
  rw [bracket, dag_onsitePair_eq, onsitePair_eq, hopOp]
  have h0 : ann (x, 0) * cre (x, 0) = 1 - number (x, 0) :=
    eq_sub_of_add_eq (car_same (x, 0))
  have h1 : ann (x, 1) * cre (x, 1) = 1 - number (x, 1) :=
    eq_sub_of_add_eq (car_same (x, 1))
  have hcomm1 : Commute (ann (x, 1)) (number (x, 0)) :=
    ann_number_comm (x, 1) (x, 0) (by simp)
  have hcomm2 : Commute (cre (x, 0)) (number (x, 1)) :=
    cre_number_comm (x, 0) (x, 1) (by simp)
  have hterm1 : ann (x, 1) * ann (x, 0) * (cre (x, 0) * cre (x, 1)) =
      (1 - number (x, 1)) * (1 - number (x, 0)) := by
    calc ann (x, 1) * ann (x, 0) * (cre (x, 0) * cre (x, 1))
        = ann (x, 1) * (ann (x, 0) * cre (x, 0)) * cre (x, 1) := by simp only [mul_assoc]
      _ = ann (x, 1) * (1 - number (x, 0)) * cre (x, 1) := by rw [h0]
      _ = (ann (x, 1) - ann (x, 1) * number (x, 0)) * cre (x, 1) := by rw [mul_sub, mul_one]
      _ = (ann (x, 1) - number (x, 0) * ann (x, 1)) * cre (x, 1) := by rw [hcomm1.eq]
      _ = (1 - number (x, 0)) * (ann (x, 1) * cre (x, 1)) := by
            rw [sub_mul, sub_mul, one_mul, mul_assoc]
      _ = (1 - number (x, 0)) * (1 - number (x, 1)) := by rw [h1]
      _ = (1 - number (x, 1)) * (1 - number (x, 0)) := by
            simp only [sub_mul, mul_sub, one_mul, mul_one]
            rw [(number_comm (x, 0) (x, 1)).eq]
            module
  have hterm2 : cre (x, 0) * cre (x, 1) * (ann (x, 1) * ann (x, 0)) =
      number (x, 1) * number (x, 0) := by
    calc cre (x, 0) * cre (x, 1) * (ann (x, 1) * ann (x, 0))
        = cre (x, 0) * (cre (x, 1) * ann (x, 1)) * ann (x, 0) := by simp only [mul_assoc]
      _ = (cre (x, 0) * number (x, 1)) * ann (x, 0) := rfl
      _ = (number (x, 1) * cre (x, 0)) * ann (x, 0) := by rw [hcomm2.eq]
      _ = number (x, 1) * number (x, 0) := by rw [mul_assoc]; rfl
  rw [hterm1, hterm2, sub_mul, mul_sub, mul_sub, one_mul, mul_one]
  change 1 - number (x, 0) - (number (x, 1) - number (x, 1) * number (x, 0)) -
      number (x, 1) * number (x, 0) = 1 - (number (x, 0) + number (x, 1))
  module

/-- Offsite commutator `[b_x, B†_{xy}] = -E_{yx}` for `x ≠ y`. -/
lemma bracket_onsite_pairOp_tt_ne {x y : Site G} (hne : x ≠ y) :
    bracket (onsitePair x) (pairOp true true x y) = -hopOp y x := by
  rw [bracket, onsitePair_eq, pairOp_expand, hopOp]
  simp only [psi, ite_true, Fin.zero_eta, Fin.mk_one, one_ne_zero, ite_false,
    op_mul_neg, op_neg_mul]
  have h01 : (x, (0 : Spin)) ≠ (x, 1) := by simp
  have h10 : (x, (1 : Spin)) ≠ (x, 0) := by simp
  have hxy00 : (x, (0 : Spin)) ≠ (y, 0) := fun h => hne (congrArg Prod.fst h)
  have hxy01 : (x, (0 : Spin)) ≠ (y, 1) := fun h => hne (congrArg Prod.fst h)
  have hxy10 : (x, (1 : Spin)) ≠ (y, 0) := fun h => hne (congrArg Prod.fst h)
  have hxy11 : (x, (1 : Spin)) ≠ (y, 1) := fun h => hne (congrArg Prod.fst h)
  have hcomm_y1 : Commute (ann (x, 1) * ann (x, 0)) (cre (y, 1)) := by
    change ann (x, 1) * ann (x, 0) * cre (y, 1) = cre (y, 1) * (ann (x, 1) * ann (x, 0))
    rw [mul_assoc, ann_cre _ _ hxy01, op_mul_neg, ← mul_assoc, ann_cre _ _ hxy11,
      op_neg_mul, neg_neg, mul_assoc]
  have hcomm_y0 : Commute (ann (x, 1) * ann (x, 0)) (cre (y, 0)) := by
    change ann (x, 1) * ann (x, 0) * cre (y, 0) = cre (y, 0) * (ann (x, 1) * ann (x, 0))
    rw [mul_assoc, ann_cre _ _ hxy00, op_mul_neg, ← mul_assoc, ann_cre _ _ hxy10,
      op_neg_mul, neg_neg, mul_assoc]
  have hbr0 : bracket (ann (x, 1) * ann (x, 0)) (cre (x, 0)) = ann (x, 1) := by
    rw [bracket, mul_assoc, eq_sub_of_add_eq (car_same (x, 0)), mul_sub, mul_one,
      ← mul_assoc (ann (x, 1)), ann_cre _ _ h10, op_neg_mul, mul_assoc, sub_neg_eq_add]
    have hc : cre (x, 0) * (ann (x, 1) * ann (x, 0)) =
        cre (x, 0) * ann (x, 1) * ann (x, 0) := (mul_assoc _ _ _).symm
    rw [hc]; module
  have hbr1 : bracket (ann (x, 1) * ann (x, 0)) (cre (x, 1)) = -ann (x, 0) := by
    rw [bracket, mul_assoc, ann_cre _ _ h01, op_mul_neg, ← mul_assoc,
      eq_sub_of_add_eq (car_same (x, 1)), sub_mul, one_mul, mul_assoc]
    have hc : cre (x, 1) * (ann (x, 1) * ann (x, 0)) =
        cre (x, 1) * ann (x, 1) * ann (x, 0) := (mul_assoc _ _ _).symm
    rw [hc]; module
  have ht1 : bracket (ann (x, 1) * ann (x, 0)) (cre (x, 0) * cre (y, 1)) =
      -(cre (y, 1) * ann (x, 1)) := by
    rw [bracket_deriv, hbr0, show bracket (ann (x, 1) * ann (x, 0)) (cre (y, 1)) = 0 from
      sub_eq_zero.mpr hcomm_y1.eq, mul_zero, add_zero, ann_cre _ _ hxy11]
  have ht2 : bracket (ann (x, 1) * ann (x, 0)) (cre (x, 1) * cre (y, 0)) =
      cre (y, 0) * ann (x, 0) := by
    rw [bracket_deriv, hbr1, show bracket (ann (x, 1) * ann (x, 0)) (cre (y, 0)) = 0 from
      sub_eq_zero.mpr hcomm_y0.eq, mul_zero, add_zero, op_neg_mul, ann_cre _ _ hxy00, neg_neg]
  have hrhs : -(cre (x, 1) * cre (y, 0)) - -(cre (x, 0) * cre (y, 1)) =
      cre (x, 0) * cre (y, 1) - cre (x, 1) * cre (y, 0) := by module
  rw [hrhs]
  have hsub : ann (x, 1) * ann (x, 0) * (cre (x, 0) * cre (y, 1) - cre (x, 1) * cre (y, 0)) -
      (cre (x, 0) * cre (y, 1) - cre (x, 1) * cre (y, 0)) * (ann (x, 1) * ann (x, 0)) =
      bracket (ann (x, 1) * ann (x, 0)) (cre (x, 0) * cre (y, 1)) -
      bracket (ann (x, 1) * ann (x, 0)) (cre (x, 1) * cre (y, 0)) := by
    simp only [bracket, mul_sub, sub_mul]; module
  rw [hsub, ht1, ht2]
  module

section BundleSynth
variable {D : Bundle Δ}

def locOrb (x : D.Loc r) : D.Orb r :=
  fun i => ⟨deltaOrb (x i).val, deltaOrb_onBall (x i).property⟩

theorem synth_onsite (x : D.Loc r) (s : Bool) :
    D.Synth r (weight s) (fun i => adj s (onsitePair (x i).val)) :=
  Bundle.Synth.atom s (locOrb x)

theorem synth_pairOp_ff (x y : D.Loc r) :
    D.Synth r 1 (fun i => pairOp false false (x i).val (y i).val) := by
  classical
  let f₁ : D.Orb r := fun i =>
    if h : (x i).val = (y i).val then
      ⟨deltaOrb (x i).val, deltaOrb_onBall (x i).property⟩
    else
      ⟨minusOrb (x i).val (y i).val, minusOrb_onBall (x i).property (y i).property h⟩
  let f₂ : D.Orb r := fun i =>
    if h : (x i).val = (y i).val then
      ⟨deltaOrb (x i).val, deltaOrb_onBall (x i).property⟩
    else
      ⟨plusOrb (x i).val (y i).val, plusOrb_onBall (x i).property (y i).property h⟩
  let c₁ : D.Scalars := fun i => if (x i).val = (y i).val then (-2 : ℂ) else 1
  let c₂ : D.Scalars := fun i => if (x i).val = (y i).val then 0 else -1
  have hc₁ : D.Bounded c₁ := ⟨2, fun i => by unfold c₁; split_ifs <;> norm_num⟩
  have hc₂ : D.Bounded c₂ := ⟨1, fun i => by unfold c₂; split_ifs <;> norm_num⟩
  have h1 : D.Synth r 1 (Bundle.scale c₁ (fun i => adj false (channel (f₁ i).val (f₁ i).val))) :=
    (Bundle.Synth.atom false f₁).smul hc₁
  have h2 : D.Synth r 1 (Bundle.scale c₂ (fun i => adj false (channel (f₂ i).val (f₂ i).val))) :=
    (Bundle.Synth.atom false f₂).smul hc₂
  convert h1.add h2 using 1
  funext i
  simp only [Pi.add_apply, Bundle.scale, adj, Bool.false_eq_true, ite_false]
  by_cases hxy : (x i).val = (y i).val
  · simp only [c₁, c₂, f₁, f₂, hxy, dite_true, ite_true, zero_smul, add_zero]
    exact pairOp_ff_eq (y i).val
  · simp only [c₁, c₂, f₁, f₂, hxy, dite_false, ite_false]
    rw [pairOp_ff_ne hxy]
    module

theorem synth_pairOp_tt (x y : D.Loc r) :
    D.Synth r (-1) (fun i => pairOp true true (x i).val (y i).val) := by
  classical
  let f₁ : D.Orb r := fun i =>
    if h : (x i).val = (y i).val then
      ⟨deltaOrb (x i).val, deltaOrb_onBall (x i).property⟩
    else
      ⟨plusOrb (x i).val (y i).val, plusOrb_onBall (x i).property (y i).property h⟩
  let f₂ : D.Orb r := fun i =>
    if h : (x i).val = (y i).val then
      ⟨deltaOrb (x i).val, deltaOrb_onBall (x i).property⟩
    else
      ⟨minusOrb (x i).val (y i).val, minusOrb_onBall (x i).property (y i).property h⟩
  let c₁ : D.Scalars := fun i => if (x i).val = (y i).val then (2 : ℂ) else 1
  let c₂ : D.Scalars := fun i => if (x i).val = (y i).val then 0 else -1
  have hc₁ : D.Bounded c₁ := ⟨2, fun i => by unfold c₁; split_ifs <;> norm_num⟩
  have hc₂ : D.Bounded c₂ := ⟨1, fun i => by unfold c₂; split_ifs <;> norm_num⟩
  have h1 : D.Synth r (-1) (Bundle.scale c₁ (fun i => adj true (channel (f₁ i).val (f₁ i).val))) :=
    (Bundle.Synth.atom true f₁).smul hc₁
  have h2 : D.Synth r (-1) (Bundle.scale c₂ (fun i => adj true (channel (f₂ i).val (f₂ i).val))) :=
    (Bundle.Synth.atom true f₂).smul hc₂
  convert h1.add h2 using 1
  funext i
  simp only [Pi.add_apply, Bundle.scale, adj, ite_true]
  by_cases hxy : (x i).val = (y i).val
  · simp only [c₁, c₂, f₁, f₂, hxy, dite_true, ite_true, zero_smul, add_zero]
    exact pairOp_tt_eq (y i).val
  · simp only [c₁, c₂, f₁, f₂, hxy, dite_false, ite_false]
    rw [pairOp_tt_ne hxy]
    module

theorem synth_hopOp (x y : D.Loc r) :
    D.Synth r 0 (fun i => hopOp (x i).val (y i).val) := by
  classical
  let B : D.Ops := fun i => onsitePair (y i).val
  let P : D.Ops := fun i => pairOp true true (y i).val (x i).val
  have hB : D.Synth r 1 B := by
    simpa [B, adj, weight] using synth_onsite y false
  have hP : D.Synth r (-1) P := synth_pairOp_tt y x
  have hbr : D.Synth r 0 (B * P - P * B) := by
    have h1 : D.Synth r (1 + (-1)) (B * P) := hB.mul hP
    have h2 : D.Synth r ((-1) + 1) (P * B) := hP.mul hB
    exact (by simpa using h1 : D.Synth r 0 (B * P)).sub (by simpa using h2 : D.Synth r 0 (P * B))
  let c₁ : D.Scalars := fun i => if (x i).val = (y i).val then 1 else 0
  let c₂ : D.Scalars := fun i => if (x i).val = (y i).val then -(2 : ℂ)⁻¹ else -1
  have hc₁ : D.Bounded c₁ := ⟨1, fun i => by unfold c₁; split_ifs <;> norm_num⟩
  have hc₂ : D.Bounded c₂ := ⟨1, fun i => by unfold c₂; split_ifs <;> norm_num⟩
  have htot := (Bundle.Synth.one.smul hc₁).add (hbr.smul hc₂)
  convert htot using 1
  funext i
  simp only [Pi.add_apply, Bundle.scale, Pi.one_apply, Pi.sub_apply, Pi.mul_apply, B, P]
  change hopOp (x i).val (y i).val =
    c₁ i • (1 : Op (D.graph i)) + c₂ i • bracket (onsitePair (y i).val) (pairOp true true (y i).val (x i).val)
  by_cases hxy : (x i).val = (y i).val
  · simp only [c₁, c₂, hxy, ite_true]
    rw [pairOp_tt_eq, show bracket (onsitePair (y i).val) ((2 : ℂ) • dag (onsitePair (y i).val)) =
        (2 : ℂ) • bracket (onsitePair (y i).val) (dag (onsitePair (y i).val)) by
        simp only [bracket, mul_smul_comm, smul_mul_assoc, smul_sub],
      bracket_onsite_self]
    module
  · simp only [c₁, c₂, hxy, ite_false, zero_smul, zero_add]
    rw [bracket_onsite_pairOp_tt_ne (Ne.symm hxy)]
    module

theorem synth_pairOp (e₁ e₂ : Bool) (x y : D.Loc r) :
    D.Synth r (pairWeight e₁ e₂) (fun i => pairOp e₁ e₂ (x i).val (y i).val) := by
  classical
  cases e₁ <;> cases e₂
  · simpa [pairWeight, weight] using synth_pairOp_ff x y
  · let c : D.Scalars := fun i => if (x i).val = (y i).val then (2 : ℂ) else 0
    have hc : D.Bounded c := ⟨2, fun i => by unfold c; split_ifs <;> norm_num⟩
    have h := (synth_hopOp y x).sub (Bundle.Synth.one.smul hc)
    simpa [pairWeight] using (by
      convert h using 1
      funext i
      exact pairOp_ft (x i).val (y i).val : D.Synth r 0 _)
  · simpa [pairWeight] using (by
      convert synth_hopOp x y using 1
      funext i
      exact pairOp_tf (x i).val (y i).val : D.Synth r 0 _)
  · simpa [pairWeight, weight] using synth_pairOp_tt x y

end BundleSynth

#print axioms synth_pairOp
end Hubbard.GraphPair.Reflect.Extended.Triplet
