/-
Adapted from Benedikt Fauseweh, FullDensity.lean, 2026, Zenodo
https://doi.org/10.5281/zenodo.25394137 (CC BY 4.0)
https://creativecommons.org/licenses/by/4.0/
Changes by manybody-lab: split modules, expose intermediate lemmas and
port to Lean/mathlib 4.37.1 for reuse. See PROVENANCE.md.
-/
module

public import NoGo.Original.Spin

@[expose] public section

variable {Δ : ℕ}
noncomputable section

/-! ## Pair packets meeting the measured vertices

The commutator with one spin density picks out a single coefficient of the
orbital. Summing over the distinct measured sites gives another annihilation
operator with coefficient norm at most one before division by m. -/
namespace Hubbard.GraphPair.Cost
open Reflect Reflect.SpinBound Finset
variable {L : Graph Δ} {m : ℕ} {f : Family L}

lemma packet_flip (g : Site L → ℂ) (t r s : Spin) (j : Site L) :
    left (packet g t) (SpinBound.flip r s j) =
      (if t = r then g j * (checker j : ℂ) else 0) • ann (j,s) := by
  rw [SpinBound.flip, map_smul]
  change (checker j : ℂ) • right (cre (j,r) * ann (j,s)) (packet g t) = _
  rw [packet, map_sum]
  have he (k : Site L) : right (cre (j,r) * ann (j,s)) (ann (k,t)) =
      if (k,t) = (j,r) then ann (j,s) else 0 := ann_bilinear _ _ _
  simp only [map_smul,he,Prod.mk.injEq]
  by_cases h : t = r <;> simp [h,smul_smul,mul_comm]

/-- For either choice of phases, the particle and hole terms have orthogonal
ranges.  This is the norm-one Pauli matrix bound on the local Fock space. -/
lemma pauli_contract (a b : Mode L) {r s : ℂ} (hr : ‖r‖ = 1) (hs : ‖s‖ = 1) :
    OpBound (r • (cre a * ann b) + s • (ann a * cre b)) 1 := by
  apply unit
  intro x
  have hd {c : ℂ} (hc : ‖c‖ = 1) (z : State L) : dotR (c • z) (c • z) = dotR z z := by
    simp only [dotR_eq_sum, Pi.smul_apply, norm_smul, hc, one_mul]
  have ho : dotR (r • cre a (ann b x)) (s • ann a (cre b x)) = 0 := by
    rw [dotR, ov_smul_left, ov_smul, adj_cre, ← mul_apply_eq_comp, ann_nil]
    simp [overlap]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp]
  rw [dr_add_left, dotR_add, dotR_add, hd hr, hd hs, dotR_comm (s • _), ho, zero_add, add_zero]
  exact (add_le_add (cre_contract a (ann b x)) (ann_contract a (cre b x))).trans_eq
    (congrArg Complex.re (ann_cre_norm b x))

def localJ (b : Option Bool) (i : Site L) : Op L :=
  (2:ℂ)⁻¹ • (match b with
    | none => SpinBound.flip 0 0 i - SpinBound.flip 1 1 i
    | some false => SpinBound.flip 1 0 i + SpinBound.flip 0 1 i
    | some true => (-Complex.I) • SpinBound.flip 1 0 i + Complex.I • SpinBound.flip 0 1 i)

lemma localJ_bound (b : Option Bool) (i : Site L) : OpBound (localJ b i) (1/2) := by
  unfold localJ
  refine (OpBound.smul (a:=1) ?_ _).mono (by norm_num)
  let a : Mode L := (i,1)
  let d : Mode L := (i,0)
  have he : d ≠ a := by simp [a,d]
  have h (r s : ℂ) (hr : ‖r‖ = 1) (hs : ‖s‖ = 1) :
      OpBound (r • SpinBound.flip 1 0 i + s • SpinBound.flip 0 1 i) 1 := by
    change OpBound (r • ((checker i:ℂ) • (cre a * ann d)) +
      s • ((checker i:ℂ) • (cre d * ann a))) 1
    rw [cre_ann _ _ he, smul_neg, smul_neg, smul_smul, smul_smul, ← neg_smul]
    exact pauli_contract _ _ (by rw [norm_mul, hr, checker_norm, one_mul])
      (by rw [norm_neg, norm_mul, hs, checker_norm, one_mul])
  match b with
  | none =>
    have hv (k : Mode L) : OpBound (cre k * ann k - ann k * cre k) 1 := by
      have h₀ :=
        pauli_contract k k (r:=1) (s:=-1) (by simp) (by simp)
      rw [neg_one_smul ℂ (ann k * cre k), one_smul, ← sub_eq_add_neg] at h₀
      exact h₀
    have hu := half (hv d) (minus (hv a))
    have ht : (2:ℂ)⁻¹ • ((cre d * ann d - ann d * cre d) + -(cre a * ann a - ann a * cre a)) =
        cre d * ann d - cre a * ann a := by
      rw [eq_sub_of_add_eq (car_same d), eq_sub_of_add_eq (car_same a),
        show cre d * ann d - (1 - cre d * ann d) + -(cre a * ann a - (1 - cre a * ann a)) =
          (2:ℂ) • (cre d * ann d - cre a * ann a) by rw [two_smul]; abel,
        inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
    rw [ht] at hu
    change OpBound (SpinBound.flip 0 0 i - SpinBound.flip 1 1 i) 1
    rw [SpinBound.flip, SpinBound.flip]
    erw [← smul_sub]
    exact scale hu _ (checker_norm _)
  | some false => simpa only [one_smul] using h 1 1 (by simp) (by simp)
  | some true => exact h _ _ (by simp) (by simp)

lemma component_line (b : Option Bool) (m : ℕ) (i : Site L) :
    component b m i = lineOp (localJ b) m i := by
  match b with
  | none | some false | some true =>
    simp only [component, longitudinal, axis, lineB, lineBt, lineOp, localJ, SpinBound.flip,
      magOp, magT, Bool.false_eq_true, ite_false, ite_true, sum_add_distrib, sum_sub_distrib,
      smul_sum, smul_add, smul_sub, smul_smul, mul_left_comm]

lemma component_half (b : Option Bool) (hm : 0 < m) (i : Site L) :
    OpBound (component b m i) (1/2) := by
  rw [component_line]
  exact line (F := LinearMap.id) hm i (localJ_bound b)

/-- For each input spin there is exactly one surviving Pauli entry. -/
lemma packet_local (g : Site L → ℂ) (t : Spin) (b : Option Bool) :
    ∃ (s : Spin) (r : ℂ), ‖r‖ = 1 ∧ ∀ j,
      left (packet g t) (localJ b j) =
        (2:ℂ)⁻¹ • (r • ((g j * (checker j : ℂ)) • ann (j,s))) := by
  have ht : t = 0 ∨ t = 1 := by revert t; decide
  match b with
  | none =>
    rcases ht with rfl | rfl
    · exact ⟨0, 1, by simp, by intro j; simp [localJ, packet_flip]⟩
    · refine ⟨1, -1, by simp, ?_⟩
      intro j
      simp [localJ, packet_flip]
      rw [neg_one_smul ℂ ((g j * (checker j : ℂ)) • ann (j,1)), smul_neg]
  | some false =>
    rcases ht with rfl | rfl
    · exact ⟨1, 1, by simp, by intro j; simp [localJ, packet_flip]⟩
    · exact ⟨0, 1, by simp, by intro j; simp [localJ, packet_flip]⟩
  | some true =>
    rcases ht with rfl | rfl
    · exact ⟨1, Complex.I, by simp, by intro j; simp [localJ, packet_flip]⟩
    · exact ⟨0, -Complex.I, by simp, by intro j; simp [localJ, packet_flip]⟩

lemma packet_estimate (g : Site L → ℂ) (hmL : m ≤ L.n)
    (b : Option Bool) (i : Site L) (t : Spin) :
    OpBound (bracket (packet g t) (component b m i)) (Real.sqrt (∑ j, ‖g j‖^2) / (2*m)) := by
  obtain ⟨s,r,hr,h⟩ := packet_local g t b
  change OpBound (left (packet g t) (component b m i)) _
  rw [component_line, lineOp, map_smul, map_sum]
  let p (k : Fin m) := lineSite i k
  let e (k : Fin m) : Mode L := (p k,s)
  let a (k : Fin m) := g (p k) * (checker (p k) : ℂ)
  have hp : Function.Injective p := lineSite_inj hmL i
  have he : Function.Injective e := fun _ _ h => hp (congrArg Prod.fst h)
  have ha : ∑ k, ‖a k‖ ^ 2 ≤ ∑ j, ‖g j‖^2 := by
    simp only [a,norm_mul,checker_norm,mul_one]
    calc
      _ = ∑ j ∈ univ.image p, ‖g j‖^2 := (sum_image hp.injOn).symm
      _ ≤ ∑ j, ‖g j‖^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun _ _ _ => sq_nonneg _)
  have hb : OpBound (lower e a) (Real.sqrt (∑ j, ‖g j‖^2)) := by
    intro x
    unfold stateLength
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt ((le_add_of_nonneg_right (dot_nonneg _)).trans
      ((lower_norm he a x).le.trans (mul_le_mul_of_nonneg_right ha (dot_nonneg x))))
  simp only [h, ← smul_sum]
  refine (((hb.smul r).smul (2:ℂ)⁻¹).smul (m:ℂ)⁻¹).mono ?_
  rw [norm_inv, Complex.norm_natCast, norm_inv, Complex.norm_ofNat, hr, one_mul, div_eq_mul_inv,
    mul_inv_rev]
  exact le_of_eq (by ring)

lemma packet_first {g : Site L → ℂ} (hg : ∑ j, ‖g j‖^2 ≤ 1) (hmL : m ≤ L.n)
    (b : Option Bool) (i : Site L) (t : Spin) :
    OpBound (bracket (packet g t) (component b m i)) (1 / (2*m)) := by
  refine (packet_estimate g hmL b i t).mono ?_
  exact div_le_div_of_nonneg_right ((Real.sqrt_le_sqrt hg).trans_eq Real.sqrt_one) (by positivity)

lemma ann_first (hmL : m ≤ L.n) (b : Option Bool) (i j : Site L) (s : Spin) :
    OpBound (bracket (ann (j,s)) (component b m i)) (1 / (2*m)) := by
  let g (l : Site L) : ℂ := if l = j then 1 else 0
  have hg : ∑ l, ‖g l‖^2 ≤ 1 := by
    rw [sum_eq_single j]
    · simp [g]
    · intro k _ h; simp [g,h]
    · simp
  have he : packet g s = ann (j,s) := by simp [packet,g]
  exact he ▸ packet_first hg hmL b i s

lemma product_first {A B J : Op L} (ha : Contract A) (hb : Contract B)
    (h : OpBound (bracket A J) (1 / (2*m))) (k : OpBound (bracket B J) (1 / (2*m))) :
    OpBound (bracket (A*B) J) (1/m) := by
  have he : bracket (A*B) J = A * bracket B J + bracket A J * B := by
    simp only [bracket, mul_sub, sub_mul, mul_assoc]
    abel
  rw [he]
  refine (((unit ha).mul k zero_le_one).add (h.mul (unit hb) (by positivity))).mono ?_
  simp only [div_eq_mul_inv, mul_inv_rev]
  exact le_of_eq (by ring)

lemma pair_first (hmL : m ≤ L.n) (b : Option Bool) (i j : Site L) (s t : Spin)
    (hf : ∑ k, ‖f j k‖^2 ≤ 1) :
    OpBound (bracket (pairOp f s t j) (component b m i)) (1 / m) :=
  product_first (packet_contract hf t) (ann_contract _) (packet_first hf hmL b i t)
    (ann_first hmL b i j s)

lemma first (hm : 0 < m) (hmL : m ≤ L.n) (b : Option Bool) (i : Site L) (s t : Spin)
    (hf : ∀ j : Fin m, ∑ k, ‖f (lineSite i j) k‖^2 ≤ 1) :
    OpBound (bracket (signalOp f s t m i) (component b m i)) (1 / m) :=
  line_on (F := right (component b m i)) (T := pairOp f s t) hm i
    (fun j => pair_first hmL b i _ s t (hf j))

end Hubbard.GraphPair.Cost

/-! ## Disturbance of energy and local averages under measurement -/
namespace Hubbard.GraphPair
open Reflect Reflect.SpinBound Finset

namespace Cost
variable {L : Graph Δ} {m M : ℕ} {f : Family L}

def Adj (A B : Op L) : Prop :=
  ∀ x y, dotR x (A y) = dotR y (B x)

lemma adj_comm {A B C D : Op L} (ha : Adj A B) (hc : Adj C D) :
    Adj (bracket A C) (bracket D B) := by
  intro x y
  simp only [bracket, LinearMap.sub_apply, mul_apply_eq_comp, dr_sub]
  rw [ha x (C y), dotR_comm (C y), hc (B x) y,
    hc x (A y), dotR_comm (A y), ha (D x) y]

lemma adj_bound {A B : Op L} {a : ℝ} (h : Adj A B)
    (ha : 0 ≤ a) (hb : OpBound A a) : OpBound B a := by
  intro x
  rcases (length_nonneg (B x)).eq_or_lt with hz | hp
  · rw [← hz]
    exact mul_nonneg ha (length_nonneg _)
  apply le_of_mul_le_mul_right _ hp
  rw [← sq, length_sq, ← h]
  refine (dot_le_length _ _).trans ((mul_le_mul_of_nonneg_left (hb _) (length_nonneg _)).trans_eq ?_)
  ring

/-- The two commutators with adjoint packets have equal norms. -/
lemma packet_adj_bounds (g : Site L → ℂ) (b : Option Bool) (m : ℕ) (i : Site L) (s : Spin)
    {r : ℝ} (hr : 0 ≤ r) :
    OpBound (bracket (packet g s) (component b m i)) r ↔
    OpBound (bracket (upper (fun k => (k,s)) g) (component b m i)) r := by
  have ha : Adj (packet g s) (upper (fun k => (k,s)) g) := by
    intro x y
    rw [dotR_comm x]
    exact congrArg Complex.re (lower_adj _ _ _ _)
  have hc := adj_comm ha (component_symm b m i)
  exact ⟨fun h => reverse (adj_bound hc hr h), fun h =>
    adj_bound (fun x y => (hc y x).symm) hr (reverse h)⟩

lemma cre_first (hmL : m ≤ L.n) (b : Option Bool) (i j : Site L) (s : Spin) :
    OpBound (bracket (cre (j,s)) (component b m i)) (1 / (2*m)) := by
  have h : OpBound (bracket (ann (j,s)) (component b m i)) (1 / (2*m)) ↔
      OpBound (bracket (cre (j,s)) (component b m i)) (1 / (2*m)) := by
    simpa [packet, upper] using packet_adj_bounds (fun l => if l = j then 1 else 0) b m i s
      (r := 1 / (2*m)) (by positivity)
  exact h.mp (ann_first hmL b i j s)

lemma double {T : Op L} {b : Option Bool} {i : Site L} (hm : 0 < m)
    (h : OpBound (bracket T (component b m i)) (1/m)) :
    OpBound (bracket (component b m i) (bracket (component b m i) T)) (1/m) := by
  refine (comm (component_half b hm i) (reverse h) (by norm_num) (by positivity)).mono ?_
  exact le_of_eq (by ring)

/-- Lemma H2, disturbance of each spin component. -/
lemma component_double (b c : Option Bool) (hm : 0 < m) (hmL : m ≤ L.n) (i : Site L) :
    OpBound (bracket (component b m i) (bracket (component b m i) (component c m i))) (1 / m) := by
  apply double hm
  refine component_map (F := right (component b m i)) c i ?_
  intro s t
  refine line (F := right (component b m i)) (T := SpinBound.flip s t) hm i fun l => ?_
  rw [SpinBound.flip, map_smul]
  exact scale (product_first (cre_contract _) (ann_contract _)
    (cre_first hmL b i l s) (ann_first hmL b i l t)) _ (checker_norm _)

/-- Commutation with the local matrix units implies commutation with every axis. -/
lemma commute_local {T : Op L} {j : Site L} (b : Option Bool)
    (h : ∀ s t, Commute T (SpinBound.flip s t j)) : Commute T (localJ b j) := by
  match b with
  | none => exact ((h 0 0).sub_right (h 1 1)).smul_right _
  | some false => exact ((h 1 0).add_right (h 0 1)).smul_right _
  | some true => exact (((h 1 0).smul_right _).add_right ((h 0 1).smul_right _)).smul_right _

lemma local_disjoint {j k : Site L} (h : j ≠ k) (b : Option Bool) :
    Commute (localJ b j) (localJ b k) := by
  apply commute_local
  intro s t
  apply Commute.symm
  apply commute_local
  intro r w
  exact ((fields h.symm s r w).2.mul_left (fields h.symm t r w).1).smul_left _

lemma commute_sum {J : Op L} {T : Site L → Op L} {I : Finset (Site L)}
    (h : ∀ j ∈ I, Commute J (T j)) : Commute J (∑ j ∈ I, T j) := by
  change J * _ = _ * J
  rw [mul_sum, sum_mul]
  exact sum_congr rfl fun j hj => (h j hj).eq

lemma restrict_comm {T : Op L} (b : Option Bool) (m : ℕ) (I S : Finset (Site L))
    (h : ∀ j ∉ S, Commute T (localJ b j)) :
    bracket ((m:ℂ)⁻¹ • ∑ j ∈ I, localJ b j) T =
    bracket ((m:ℂ)⁻¹ • ∑ j ∈ I ∩ S, localJ b j) T := by
  change right T _ = right T _
  rw [map_smul, map_smul, map_sum, map_sum]
  congr 1
  symm
  apply sum_subset inter_subset_left
  intro j hj hn
  exact sub_eq_zero.mpr (h j (fun h => hn (mem_inter.mpr ⟨hj,h⟩))).symm.eq

lemma endpoint_double (b : Option Bool) (m : ℕ) (I : Finset (Site L))
    (j k : Site L) (s : Spin) :
    let J := (m:ℂ)⁻¹ • ∑ p ∈ I, localJ b p
    let T := cre (j,s) * ann (k,s)
    OpBound (bracket J (bracket J T)) (4 / (m:ℝ)^2) ∧
    (j ∉ I → k ∉ I → bracket J (bracket J T) = 0) := by
  intro J T
  let S : Finset (Site L) := {j,k}
  let J' := (m:ℂ)⁻¹ • ∑ p ∈ I ∩ S, localJ b p
  have ht (p : Site L) (h : p ∉ S) : Commute T (localJ b p) := by
    simp only [S, mem_insert, mem_singleton, not_or] at h
    exact commute_local b fun r w =>
      (fields (Ne.symm h.1) s r w).2.mul_left (fields (Ne.symm h.2) s r w).1
  have hu : bracket J T = bracket J' T := restrict_comm b m I S ht
  have hv : bracket J (bracket J' T) = bracket J' (bracket J' T) := by
    refine restrict_comm b m I S ?_
    intro p hp
    have hc : Commute J' (localJ b p) := by
      apply Commute.symm
      apply Commute.smul_right
      exact commute_sum (T:=localJ b) (I:=I ∩ S) fun q hq => local_disjoint (j:=p) (k:=q)
        (fun h => hp (h.symm ▸ (mem_inter.mp hq).2)) b
    exact (hc.mul_left (ht p hp)).sub_left ((ht p hp).mul_left hc)
  constructor
  · rw [hu,hv]
    have hn : OpBound J' (1/m) := by
      have hcard : (I ∩ S).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
      refine ((OpBound.sum (s:=I ∩ S) (D:=fun _ => 1/2)
        (fun p _ => localJ_bound b p)).smul (m:ℂ)⁻¹).mono ?_
      rw [norm_inv, Complex.norm_natCast, sum_const, nsmul_eq_mul, div_eq_inv_mul (1:ℝ) (m:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith [show ((I ∩ S).card:ℝ) ≤ 2 by exact_mod_cast hcard])
        (by positivity)
    have hT : OpBound T 1 := unit ((cre_contract _).mul (ann_contract _))
    refine (comm hn (comm hn hT (by positivity) zero_le_one) (by positivity) (by positivity)).mono ?_
    exact le_of_eq (by ring)
  · intro hj hk
    have he : I ∩ S = ∅ := by
      ext p
      simp only [S, mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨hp,rfl | rfl⟩
      · exact hj hp
      · exact hk hp
    rw [hu]
    simp [J',he,bracket]

lemma commutes_density (g : Site L → ℝ) (b : Option Bool)
    (m : ℕ) (I : Finset (Site L)) :
    Commute (density g) ((m:ℂ)⁻¹ • ∑ p ∈ I, localJ b p) := by
  apply Commute.smul_right
  apply commute_sum
  intro j _
  apply commute_local
  intro r s
  apply Commute.smul_right
  apply sub_eq_zero.mp
  change bracket (density g) (cre (j,r) * ann (j,s)) = 0
  rw [density_bilinear, sub_self, Complex.ofReal_zero, zero_smul]

lemma commutes_interaction (b : Option Bool) (m : ℕ) (I : Finset (Site L))
    (j : Site L) :
    Commute (hTerm (.inl j)) ((m:ℂ)⁻¹ • ∑ p ∈ I, localJ b p) := by
  let N := number (j,0) + number (j,1)
  have he : density (fun p => if p = j then 1 else 0) = N := by
    simp [density, Fintype.sum_prod_type, Spin, Fin.sum_univ_two, N, apply_ite Complex.ofReal, ite_smul]
  have hn := commutes_density (fun p => if p = j then 1 else 0) b m I
  rw [he] at hn
  have hp (a : Mode L) : number a * number a = number a := by
    rw [number, mul_assoc, ← mul_assoc (ann a), eq_sub_of_add_eq (car_same a),
      sub_mul, one_mul, mul_assoc, ann_nil, mul_zero, sub_zero]
  have hi : hTerm (.inl j) = (2:ℂ)⁻¹ • (N*N-N) := by
    rw [hTerm_number]
    symm
    apply (inv_smul_eq_iff₀ (by norm_num : (2:ℂ) ≠ 0)).mpr
    unfold N
    rw [add_mul, mul_add, mul_add, hp, hp, (number_comm (j,1) (j,0)).eq, two_smul]
    abel
  rw [hi]
  exact ((hn.mul_left hn).sub_left hn).smul_left _

def touch (I : Finset (Site L)) (j k : Site L) : ℝ :=
  if j ∈ I then |hopping j k| else 0

/-- Count both endpoints and the two spin labels. -/
lemma count_touch (I : Finset (Site L)) :
    (∑ p : HopIdx L, (touch I p.1 p.2.1 + touch I p.2.1 p.1)) ≤ 4 * (Δ:ℝ) * I.card := by
  have hr : (∑ j, ∑ k, touch I j k) ≤ (I.card:ℝ) * Δ := by
    have hh (j : Site L) : (∑ k, touch I j k) = if j ∈ I then ∑ k, |hopping j k| else 0 := by
      by_cases hj : j ∈ I <;> simp [touch, hj]
    simp only [hh]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    simpa [nsmul_eq_mul] using (sum_le_sum (s:=I) fun j _ => hop_row j)
  simp only [Fintype.sum_prod_type, sum_const, card_univ, show Fintype.card Spin = 2 by simp [Spin],
    nsmul_eq_mul, ← mul_sum, sum_add_distrib]
  rw [sum_comm (f := fun i j => touch I j i)]
  push_cast
  linarith

/-- Lemma H2, energy.  The local density and interaction commute with J.
Only the hopping terms incident to the segment contribute. -/
lemma grand_double (b : Option Bool) (hm : 0 < m) (hmL : m ≤ L.n)
    (i : Site L) (U : ℝ) :
    OpBound (bracket (component b m i) (bracket (component b m i) (grand U)))
      (16 * (Δ:ℝ) / m) := by
  let p (k : Fin m) := lineSite i k
  let I := univ.image p
  let J := (m:ℂ)⁻¹ • ∑ j ∈ I, localJ b j
  have hp : Function.Injective p := lineSite_inj hmL i
  have hc : I.card = m := (card_image_of_injective _ hp).trans (by simp)
  have he : component b m i = J := by
    unfold J I
    rw [component_line, lineOp, sum_image hp.injOn]
  let B := (left J).comp (left J)
  have hz {T : Op L} (ht : Commute T J) : B T = 0 := by
    change left J (bracket J T) = 0
    rw [bracket, ht.symm.eq, sub_self, map_zero]
  have hN : B (totalN L) = 0 := hz (by
    simpa [density,totalN] using commutes_density (fun _ : Site L => 1) b m I)
  have hd (j : Site L) : B (hTerm (.inl j)) = 0 := hz (commutes_interaction b m I j)
  rw [he]
  change OpBound (B (grand U)) _
  rw [grand, map_sub, map_smul, hN, smul_zero, sub_zero, ham, map_sum, Fintype.sum_sum_type]
  simp only [map_smul, hd, smul_zero, sum_const_zero, zero_add]
  refine (OpBound.sum (D := fun q : HopIdx L =>
      (touch I q.1 q.2.1 + touch I q.2.1 q.1) * (4 / (m:ℝ)^2)) ?_).mono ?_
  · rintro ⟨j,k,s⟩ _
    obtain ⟨ht,hv⟩ := endpoint_double b m I j k s
    change OpBound ((↑(-hopping j k) : ℂ) • bracket J (bracket J (cre (j,s) * ann (k,s)))) _
    by_cases hj : j ∈ I
    · refine (ht.smul _).mono ?_
      rw [Complex.norm_real,Real.norm_eq_abs,abs_neg]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [touch, ite_eq_left hj]
      exact le_add_of_nonneg_right (by unfold touch; split <;> positivity)
    by_cases hk : k ∈ I
    · refine (ht.smul _).mono ?_
      simp [touch,hj,hk,hopping_symm k j]
    · rw [hv hj hk, smul_zero]
      simp [touch,hj,hk,OpBound,length_zero]
  · rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right (count_touch I) (by positivity)).trans_eq ?_
    rw [hc]
    field_simp
    ring

def backOp (f : Family L) (s t : Spin) (m : ℕ) (i : Site L) : Op L :=
  lineOp (fun j => cre (j,s) * upper (fun k => (k,t)) (f j)) m i

lemma signal_adj (f : Family L) (s t : Spin) (m : ℕ) (i : Site L) :
    Adj (signalOp f s t m i) (backOp f s t m i) := by
  intro x y
  have ha (j : Site L) :
      overlap (pairOp f s t j y) x = overlap y ((cre (j,s) * upper (fun k => (k,t)) (f j)) x) := by
    rw [pairOp, mul_apply_eq_comp, mul_apply_eq_comp, ← adj_ann]
    exact lower_adj _ _ _ _
  rw [dotR_comm x]
  simp only [signalOp, backOp, lineOp, LinearMap.smul_apply, LinearMap.sum_apply, dotR, ov_smul,
    ov_smul_left, ov_sum, ov_sum_left, ha]
  simp

def realOp (f : Family L) (s t : Spin) (m : ℕ) (i : Site L) : Op L :=
  (2:ℂ)⁻¹ • (signalOp f s t m i + backOp f s t m i)

lemma realOp_symm (f : Family L) (s t : Spin) (m : ℕ) (i : Site L) (x y : State L) :
    dotR x (realOp f s t m i y) = dotR y (realOp f s t m i x) := by
  simp only [realOp, LinearMap.smul_apply, LinearMap.add_apply,
    show (2:ℂ)⁻¹ = ((2:ℝ)⁻¹:ℝ) by norm_num, dotR_rmul, dotR_add, signal_adj f s t m i x y,
    signal_adj f s t m i y x]
  rw [add_comm]

lemma realOp_mean (f : Family L) (s t : Spin) (m : ℕ) (i : Site L) (x : State L) :
    dotR x (realOp f s t m i x) = signal f s t m i x := by
  simp only [realOp, signal, LinearMap.smul_apply, LinearMap.add_apply,
    show (2:ℂ)⁻¹ = ((2:ℝ)⁻¹:ℝ) by norm_num, dotR_rmul, dotR_add, signal_adj f s t m i x x]
  ring

/-- Lemma H2, disturbance of the Hermitian pair observable. -/
lemma realOp_double (hm : 0 < m) (hmL : m ≤ L.n) (b : Option Bool) (i : Site L) (s t : Spin)
    (hf : ∀ j : Fin m, ∑ k, ‖f (lineSite i j) k‖^2 ≤ 1) :
    OpBound (bracket (component b m i) (bracket (component b m i) (realOp f s t m i))) (1/m) := by
  have h := first hm hmL b i s t hf
  have h' := adj_bound (adj_comm (signal_adj f s t m i) (component_symm b m i)) (by positivity) h
  apply double hm
  change OpBound (right (component b m i) (realOp f s t m i)) _
  rw [realOp, map_smul, map_add]
  exact half h (reverse h')

lemma signal_le (hm : 0 < m) (i : Site L) (s t : Spin)
    (hf : ∀ j : Fin m, ∑ k, ‖f (lineSite i j) k‖^2 ≤ 1)
    {z : State L} (hz : overlap z z = 1) : signal f s t m i z ≤ 1 := by
  have hb : OpBound (signalOp f s t m i) 1 :=
    line_on (F := LinearMap.id) (T := pairOp f s t) hm i fun j =>
      unit ((packet_contract (hf j) t).mul (ann_contract _))
  refine (dot_le_length _ _).trans ?_
  rw [length_one hz, one_mul]
  exact (hb z).trans_eq (by rw [length_one hz, mul_one])

end Cost
end Hubbard.GraphPair

/-! ## One measurement and comparison of two segment lengths -/
namespace Hubbard.GraphPair.Reflect.Measurement
open Finset
variable {L : Graph Δ} {m r q : ℕ} {a b U : ℝ} {x z : State L} {J : Type} [Fintype J]

lemma piece_expect (T : Site L → Op L) (_hr : 0 < r) (hq : 0 < q)
    (i : Site L) (z : State L) :
    (q:ℂ) * overlap z (lineOp T (q*r) i z) =
      ∑ k : Fin q, overlap z (lineOp T r (lineSite i (r*k.val)) z) := by
  simp only [lineOp, LinearMap.smul_apply, LinearMap.sum_apply, ov_smul, ov_sum]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, ← mul_sum,
    Nat.cast_mul, mul_inv, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq.ne'), one_mul]
  have he (k : Fin q) (t : Fin r) :
      lineSite i (finProdFinEquiv (k,t)).val = lineSite (lineSite i (r*k.val)) t :=
    lineSite_add i (r*k.val) t.val
  simp only [he]

/-- The mean on a long segment is the average over its subsegments. -/
def Averages (D : ℕ → Site L → Op L) : Prop :=
  ∀ {r q : ℕ}, 0 < r → 0 < q → ∀ i z, (q:ℝ) * dotR z (D (q*r) i z) =
    ∑ k : Fin q, dotR z (D r (lineSite i (r*k.val)) z)

lemma line_averages (T : Site L → Op L) :
    Averages (fun m => lineOp T m) := by
  intro r q hr hq i z
  simpa [dotR, Complex.re_sum, Complex.mul_re] using
    congrArg Complex.re (piece_expect T hr hq i z)

lemma transverse_averages (c : Bool) :
    Averages (L:=L) (fun m => axis c m) := by
  intro r q hr hq i z
  have h := piece_expect magOp hr hq i z
  cases c
  · simpa [axis_mean, lineB, Complex.re_sum, Complex.mul_re] using congrArg Complex.re h
  · simpa [axis_mean, lineB, Complex.im_sum, Complex.mul_im] using congrArg Complex.im h

def score (a : ℝ) (D : Op L) (A : J → Op L) (z : State L) : ℝ :=
  dotR z (D z) + a * ∑ c, dotR z (A c z)^2

lemma split_score {D : ℕ → Site L → Op L} {A : J → ℕ → Site L → Op L}
    (hd : Averages D) (hs : ∀ c, Averages (A c)) (ha : 0 ≤ a)
    (hr : 0 < r) (hq : 0 < q) (i : Site L) (z : State L) :
    ∃ k : Fin q, score a (D (q*r) i) (fun c => A c (q*r) i) z ≤
      score a (D r (lineSite i (r*k.val))) (fun c => A c r (lineSite i (r*k.val))) z := by
  let I (k : Fin q) := lineSite i (r*k.val)
  have h : (∑ _ : Fin q, score a (D (q*r) i) (fun c => A c (q*r) i) z) ≤
      ∑ k : Fin q, score a (D r (I k)) (fun c => A c r (I k)) z := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [score, sum_add_distrib, ← mul_sum, mul_add, hd hr hq]
    rw [mul_left_comm (q:ℝ) a, mul_sum, sum_comm (s:=univ) (t:=univ)
      (f:=fun k c => dotR z (A c r (I k) z)^2)]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum ?_) ha)
    intro c _
    have ht := sq_sum_le_card_mul_sum_sq (s:=univ)
      (f:=fun k : Fin q => dotR z (A c r (lineSite i (r*k.val)) z))
    rw [← hs c hr hq, mul_pow, sq (q:ℝ), mul_assoc,
      card_univ, Fintype.card_fin] at ht
    exact le_of_mul_le_mul_left ht (Nat.cast_pos.mpr hq)
  obtain ⟨k,_,hk⟩ := exists_le_of_sum_le ⟨⟨0,hq⟩,mem_univ _⟩ h
  exact ⟨k,hk⟩

lemma mean_bound {X : Op L} (h : Contract X) (hz : overlap z z = 1) :
    |dotR z (X z)| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (ov_unit_bound (normalized_dot hz).le
    ((h z).trans (normalized_dot hz).le))

lemma score_bound {A : J → Op L} (hn : Fintype.card J ≤ 3) (ha : 0 ≤ a)
    (D : Op L) (hz : overlap z z = 1) (hc : ∀ c, Contract (A c)) :
    score a D A z ≤ dotR z (D z) + a * 3 := by
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ ha)
  have hh (c : J) : dotR z (A c z)^2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (mean_bound (hc c) hz)
  exact (sum_le_sum (s:=univ) (fun c _ => hh c)).trans (by simpa using
    (show (Fintype.card J : ℝ) ≤ 3 by exact_mod_cast hn))

/-- Put Mₘ = sup (scores m) and M* = inf {Mₘ | m > 0}. Choose k with Mₖ < M* + γ/2.
At any length m, increasing a score above Mₘ - γ/2 by γ then exceeds Mₖ.
Neither extremum needs to be attained. -/
lemma near_extrema (scores : ℕ → Set ℝ) {lo γ : ℝ} (hγ : 0 < γ)
    (hne : ∀ m, 0 < m → (scores m).Nonempty)
    (hbdd : ∀ m, 0 < m → BddAbove (scores m))
    (hlo : ∀ m, 0 < m → ∀ s ∈ scores m, lo ≤ s) :
    ∃ k, 0 < k ∧ ∀ m, 0 < m → ∃ s ∈ scores m, sSup (scores k) < s + γ := by
  let bounds : Set ℝ := {y | ∃ m, 0 < m ∧ sSup (scores m) = y}
  have hnonempty : bounds.Nonempty := ⟨_, 1, by decide, rfl⟩
  have hbelow : BddBelow bounds := by
    refine ⟨lo, ?_⟩
    rintro _ ⟨m, hm, rfl⟩
    obtain ⟨s, hs⟩ := hne m hm
    exact (hlo m hm s hs).trans (le_csSup (hbdd m hm) hs)
  obtain ⟨_, ⟨k, hk, rfl⟩, hnear⟩ :=
    exists_lt_of_csInf_lt hnonempty (lt_add_of_pos_right _ (half_pos hγ))
  refine ⟨k, hk, ?_⟩
  intro m hm
  have hmin : sInf bounds ≤ sSup (scores m) := csInf_le hbelow ⟨m, hm, rfl⟩
  obtain ⟨s, hs, hclose⟩ := exists_lt_of_lt_csSup (hne m hm) (sub_lt_self _ (half_pos hγ))
  exact ⟨s, hs, by linarith only [hnear, hmin, hclose]⟩

open Cost

lemma component_averages (c : Option Bool) :
    Averages (L:=L) (component c) := by
  cases c with
  | some j => exact transverse_averages j
  | none =>
    intro r q hr hq i z
    simp only [component, longitudinal, LinearMap.smul_apply, LinearMap.sub_apply,
      show (2:ℂ)⁻¹ = ((2:ℝ)⁻¹:ℝ) by norm_num, dotR_rmul, dr_sub, ← mul_sum, sum_sub_distrib]
    rw [mul_left_comm, mul_sub, line_averages _ hr hq, line_averages _ hr hq]

lemma pair_averages (f : Family L) (s t : Spin) :
    Averages (realOp f s t) := by
  intro r q hr hq i z
  simp only [realOp_mean]
  exact line_averages (pairOp f s t) hr hq i z

/-- The score on the segment with starting point i and length m. -/
def segmentScore (a : ℝ) (f : Family L) (s t : Spin) (m : ℕ) (i : Site L) : State L → ℝ :=
  score a (realOp f s t m i) (fun c => component c m i)

lemma segment_bound (ha : 0 ≤ a) (hm : 0 < m) (f : Family L) (s t : Spin)
    (i : Site L) (hz : overlap z z = 1) :
    segmentScore a f s t m i z ≤ signal f s t m i z + a*3 := by
  rw [← realOp_mean]
  exact score_bound (A:=fun c => component c m i) (by simp) ha _ hz
    (fun c => component_contract c hm i)

/-- Appendix I, including Lemma 3 as the named subproof `exclude.gain`.
The score after a single measurement on a long segment would exceed
the supremum at a shorter length, even with its own energy threshold. -/
theorem exclude (hu : 0 < U) (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b)
    (hforce : ∀ m : ℕ, 0 < m → ∃ ε : ℝ, 0 < ε ∧
      ∀ {L : Graph Δ} (x z : State L) (i : Site L) (f : Family L) (s t : Spin),
        m ≤ L.n → L.Bipartite → GroundState U x → overlap z z = 1 →
        excess U x z ≤ ε → (∀ j : Fin m, ∑ k, ‖f (lineSite i j) k‖^2 ≤ 1) →
        a ≤ signal f s t m i z → ∃ c, b ≤ axisVar (component c m i) z)
    (hstart : ∀ m : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε →
      ∃ (L : Graph Δ) (x z : State L) (i : Site L) (f : Family L) (s t : Spin),
        m ≤ L.n ∧ L.Bipartite ∧ GroundState U x ∧ overlap z z = 1 ∧
        excess U x z ≤ ε ∧ (∀ j : Fin m, ∑ k, ‖f (lineSite i j) k‖^2 ≤ 1) ∧
        4*a ≤ signal f s t m i z) : False := by
  let γ := a*b^2/8
  have hγ : 0 < γ := by unfold γ; positivity
  choose! tol htol hK using hforce
  let ε (m : ℕ) := min (tol m) (1 / (m:ℝ))
  have hε (m : ℕ) (hm : 0 < m) : 0 < ε m := lt_min (htol m hm) (by positivity)
  let scores (m : ℕ) : Set ℝ := {y |
    ∃ (L : Graph Δ) (x z : State L) (i : Site L) (f : Family L) (s t : Spin),
      m ≤ L.n ∧ L.Bipartite ∧ GroundState U x ∧ overlap z z = 1 ∧
      excess U x z ≤ ε m ∧ (∀ j : Fin m, ∑ k, ‖f (lineSite i j) k‖^2 ≤ 1) ∧
      4*a ≤ y ∧ segmentScore a f s t m i z = y}
  have hne (m : ℕ) (hm : 0 < m) : (scores m).Nonempty := by
    obtain ⟨L,x,z,i,f,s,t,hL,he,hg,hz,hx,hf,hD⟩ := hstart m hm (ε m) (hε m hm)
    refine ⟨_,L,x,z,i,f,s,t,hL,he,hg,hz,hx,hf,?_,rfl⟩
    rw [segmentScore,score,realOp_mean]
    exact hD.trans (le_add_of_nonneg_right
      (mul_nonneg ha.le (sum_nonneg fun _ _ => sq_nonneg _)))
  have hbdd (m : ℕ) (hm : 0 < m) : BddAbove (scores m) := by
    refine ⟨1 + a*3, ?_⟩
    rintro _ ⟨L,x,z,i,f,s,t,_,_,_,hz,_,hf,_,rfl⟩
    exact (segment_bound ha.le hm f s t i hz).trans (add_le_add_left (signal_le hm i s t hf hz) _)
  have hlo (m : ℕ) (_ : 0 < m) : ∀ y ∈ scores m, 4*a ≤ y := by
    rintro _ ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hy,_⟩
    exact hy
  obtain ⟨k,hk,hnear⟩ := near_extrema scores hγ hne hbdd hlo
  -- First fix the shorter length k. Then take a multiple m large enough
  -- for both the energy and score errors to be small.
  let δ := min (ε k / 8) (γ/7)
  have hd' : 0 < δ := lt_min (div_pos (hε k hk) (by norm_num)) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt ((8 + 8*(Δ:ℝ))/δ)
  let q := N + 1
  let m := q*k
  have hq : 0 < q := Nat.succ_pos _
  have hm : 0 < m := Nat.mul_pos hq hk
  have hqm : N + 1 ≤ m := Nat.le_mul_of_pos_right q hk
  have hδ : (8 + 8*(Δ:ℝ))/m ≤ δ := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hm),mul_comm δ]
    exact ((div_lt_iff₀ hd').mp (hN.trans_le (Nat.cast_le.mpr (by omega : N ≤ m)))).le
  obtain ⟨_,⟨L,x,z,i,f,s,t,hL,he,hg,hz,hx,hf,hscore,rfl⟩,hclose⟩ := hnear m hm
  have hD : a ≤ signal f s t m i z := by
    linarith only [hscore.trans (segment_bound ha.le hm f s t i hz)]
  obtain ⟨c,hc⟩ := hK m hm x z i f s t hL he hg hz (hx.trans (min_le_left _ _)) hf hD
  obtain ⟨w,_,hw,hw',hgrowth⟩ := gain hu ha ha' hb hm hL he hg hz f s t i hf hc
  have henergy : excess U x w ≤ ε k := by
    have hh : δ ≤ ε k / 8 := min_le_left _ _
    have hl : excess U x z ≤ (8 + 8*(Δ:ℝ))/m :=
      (hx.trans (min_le_right _ _)).trans (div_le_div_of_nonneg_right
        (by linarith [Nat.cast_nonneg (α:=ℝ) Δ]) (by positivity))
    linarith only [hw',hl,hδ,hh]
  -- Use the same state on a k-site subsegment. The orbital bounds
  -- restrict to that subsegment without assumptions outside the original one.
  obtain ⟨l,hj⟩ := split_score (pair_averages f s t) component_averages ha.le hk hq i w
  let j := lineSite i (k*l.val)
  have hsub (u : Fin k) : ∑ v, ‖f (lineSite j u) v‖^2 ≤ 1 := by
    have hpos : lineSite i (finProdFinEquiv (l,u)).val = lineSite j u :=
      lineSite_add i (k*l.val) u.val
    rw [← hpos]
    exact hf _
  have hstep : segmentScore a f s t m i z + γ ≤ segmentScore a f s t k j w := by
    apply le_trans _ hj
    have hh : δ ≤ γ/7 := min_le_right _ _
    change _ ≤ segmentScore a f s t m i w
    linarith only [hgrowth,hδ,hh,show γ = a*b^2/8 from rfl]
  have hmem : segmentScore a f s t k j w ∈ scores k :=
    ⟨L,x,w,j,f,s,t,(Nat.le_mul_of_pos_left k hq).trans hL,he,hg,hw,henergy,hsub,
      hscore.trans ((le_add_of_nonneg_right hγ.le).trans hstep),rfl⟩
  exact (hclose.trans_le hstep).not_ge (le_csSup (hbdd k hk) hmem)
where
  /-- Lemma 3. One of the two conditional states gains at least
  ab²/4 − 7eₘ in score and has excess energy at most 4(Γ + eₘ). -/
  gain {L : Graph Δ} {m : ℕ} {a b U : ℝ} {x z : State L} {c : Option Bool}
      (hu : 0 < U) (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b)
      (hm : 0 < m) (hmL : m ≤ L.n) (he : L.Bipartite) (hg : GroundState U x)
      (hz : overlap z z = 1) (f : Family L) (s t : Spin) (i : Site L)
      (hf : ∀ j : Fin m, ∑ k, ‖f (lineSite i j) k‖^2 ≤ 1)
      (hv : b ≤ axisVar (component c m i) z) :
      ∃ w : State L, (Conditional (component c m i) z w ∨ Conditional (-(component c m i)) z w) ∧
        overlap w w = 1 ∧ excess U x w ≤ 4 * (excess U x z + (8 + 8*(Δ:ℝ)) / m) ∧
        segmentScore a f s t m i z + a*b^2/4 - 7*((8 + 8*(Δ:ℝ))/m) ≤
          segmentScore a f s t m i w := by
    let A (j : Option Bool) := component j m i
    let D := realOp f s t m i
    have hd := realOp_symm f s t m i
    have hs (j : Option Bool) := component_symm j m i
    have hc (j : Option Bool) := component_contract j hm i
    obtain ⟨p,q,u,v,hp,hq,hpq,hu',hv',huK,hvK,hplus,hminus,h⟩ :=
      outcomes (hs c) (hc c) hz (mean_bound (hc c) hz)
    have hp0 : 0 < p := by linarith only [hp]
    have hq0 : 0 < q := by linarith only [hq]
    let δ (j : Option Bool) := p*(dotR u (A j u) - dotR z (A j z))^2 +
        q*(dotR v (A j v) - dotR z (A j z))^2
    have hδ : (axisVar (A c) z)^2 / 4 ≤ ∑ j, δ j :=
      (weighted_variance hp0 hq0 hpq hplus hminus).2.trans
        (single_le_sum (f:=δ) (fun j _ => by unfold δ; positivity) (mem_univ c))
    let e := (8 + 8*(Δ:ℝ))/m
    have he0 : 0 ≤ e := by unfold e; positivity
    have hG : (16 * (Δ:ℝ) / m)/16 ≤ e := by
      unfold e
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) Δ]) (by positivity)
    have hJ : (1 / (m:ℝ))/16 ≤ e := by
      unfold e
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) Δ]) (by positivity)
    have hD := (abs_le.mp ((h _ _ (by positivity) hd (realOp_double hm hmL c i s t hf)).trans hJ)).1
    have hspin := sum_le_sum (s:=univ) (fun j _ => gain_square hpq
      (mean_bound (hc j) hz) ((h _ _ (by positivity) (hs j) (component_double c j hm hmL i)).trans hJ))
    rw [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      sum_add_distrib (f:=fun j => p * dotR u (A j u)^2),
      ← mul_sum (a:=p), ← mul_sum (a:=q)] at hspin
    have he' : (Fintype.card (Option Bool) : ℝ) * (2 * e) ≤ 3 * (2 * e) :=
      mul_le_mul_of_nonneg_right (by simp) (by positivity)
    let S := score a D A
    change b ≤ axisVar (A c) z at hv
    have hgain : S z + a*b^2/4 - 7*e ≤ p*S u + q*S v := by
      dsimp only [S, score]
      dsimp only [δ] at hδ
      linarith only [hD, mul_le_mul_of_nonneg_left hspin ha.le,
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hv 2) ha.le,
        mul_le_mul_of_nonneg_left hδ ha.le, mul_le_mul_of_nonneg_left he' ha.le,
        mul_le_mul_of_nonneg_right ha' he0]
    obtain ⟨h₁,h₂⟩ := gain_energy hu he hg hu' hv' hp hq hpq
      ((h _ _ (by positivity) (grand_symm U) (grand_double c hm hmL i U)).trans hG)
    rcases le_total (S u) (S v) with hh | hh
    · refine ⟨v,Or.inr hvK,hv',h₂,hgain.trans ?_⟩
      change _ ≤ S v
      linarith only [mul_le_mul_of_nonneg_left hh hp0.le,congrArg (fun r : ℝ => r*S v) hpq]
    · refine ⟨u,Or.inl huK,hu',h₁,hgain.trans ?_⟩
      change _ ≤ S u
      linarith only [mul_le_mul_of_nonneg_left hh hq0.le,congrArg (fun r : ℝ => r*S u) hpq]

/-- Public name of the Lemma 3 subproof of `exclude`. -/
alias gain := exclude.gain

end Hubbard.GraphPair.Reflect.Measurement

namespace Hubbard.GraphPair
open Reflect Reflect.Measurement Finset Cost

theorem no_persistent (Δ : ℕ) {U : ℝ} (hu : 0 < U) : ¬ persistent Δ U := by
  rintro ⟨c,hc,h⟩
  let a := min (c/4) 1
  have ha : 0 < a := lt_min (by positivity) zero_lt_one
  obtain ⟨b,hb,hforce⟩ := forces_variance Δ hu a ha
  refine Measurement.exclude hu ha (min_le_right _ _) hb hforce ?_
  intro m hm ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  obtain ⟨L,x,z,i,f,s,t,hL,_,he,hg,hz,hx,hf,hD⟩ := h m (N+m) hm
  refine ⟨L,x,z,i,f,s,t,by omega,he,hg,hz,hx.trans ?_,fun j => hf _,?_⟩
  · rw [div_le_iff₀ (by positivity), mul_comm]
    exact ((div_lt_iff₀ hε).mp (hN.trans_le (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) m]))).le
  · exact (show 4*a ≤ c by linarith only [show a ≤ c/4 from min_le_left _ _]).trans hD

end Hubbard.GraphPair

/-! ## Selecting a spin channel from the full transition weight

Use the conjugate of the entire array of transition amplitudes as the family
of orbitals. The row and column estimates ensure that the trial-state bound
applies without any restriction on the distance between the paired vertices.
-/

namespace Hubbard.GraphPair
open Finset Reflect
variable {L : Graph Δ} {x v : State L} {U ε : ℝ}

def amplitude (x v : State L) (s t : Spin) (i j : Site L) : ℂ :=
  overlap v (ann (j,t) (ann (i,s) x))

/-- The CAR estimate of Appendix A for any injective list of modes.
The cases of one spin and of all modes use the same inequality. -/
lemma annihilation_weight {ι : Type} [Fintype ι] {e : ι → Mode L} (he : Function.Injective e)
    (v y : State L) : ∑ j, ‖overlap v (ann (e j) y)‖^2 ≤ dotR v v * dotR y y := by
  let f (j : ι) := star (overlap v (ann (e j) y))
  let n := ∑ j, ‖overlap v (ann (e j) y)‖^2
  have hn : 0 ≤ n := by unfold n; positivity
  have hs : ∑ j, ‖f j‖^2 = n := by simp [f,n]
  have heq : dotR v (lower e f y) = n := by
    rw [lower,LinearMap.sum_apply,dotR_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [LinearMap.smul_apply,dotR,ov_smul]
    simp only [f,Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have h := lower_norm he f y
  rw [hs] at h
  have hb := dot_le_length v (lower e f y)
  rw [heq] at hb
  have hh := pow_le_pow_left₀ hn hb 2
  rw [mul_pow,length_sq,length_sq] at hh
  rcases hn.eq_or_lt with hz | hp
  · exact hz.symm.trans_le (mul_nonneg (dot_nonneg _) (dot_nonneg _))
  apply le_of_mul_le_mul_left _ hp
  rw [← sq,mul_left_comm n]
  exact hh.trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (dot_nonneg _)).trans_eq h) (dot_nonneg _))

/-- The all-mode consequence of Appendix A holds in every particle sector. -/
theorem largestFullEigenvalue_le_number (x : State L) :
    largestFullEigenvalue x ≤ dotR x (totalN L x) := by
  obtain ⟨v,hv,he⟩ := (fullPairGram_dual x).1
  rw [← he,transitionWeight,Fintype.sum_prod_type,totalN,LinearMap.sum_apply,dotR_sum]
  refine sum_le_sum fun i _ => ?_
  have h := annihilation_weight (Function.injective_id (α:=Mode L)) v (ann i x)
  rw [normalized_dot hv,one_mul,dotR,adj_ann] at h
  exact h

/-- Lemma A2, row estimate for states of norm at most one. -/
lemma row (hx : dotR x x ≤ 1) (hv : dotR v v ≤ 1) (s t : Spin) (i : Site L) :
    ∑ j, ‖amplitude x v s t i j‖^2 ≤ 1 := by
  let e (j : Site L) := (j,t)
  have he : Function.Injective e := fun _ _ h => congrArg Prod.fst h
  exact (annihilation_weight he v (ann (i,s) x)).trans
    ((mul_le_of_le_one_left (dot_nonneg _) hv).trans ((ann_bound _ _).trans hx))

lemma column (hx : dotR x x ≤ 1) (hv : dotR v v ≤ 1) (s t : Spin) (j : Site L) :
    ∑ i, ‖amplitude x v s t i j‖^2 ≤ 1 := by
  refine le_trans (sum_le_sum ?_) (row hx hv t s j)
  intro i _
  by_cases h : (j,t) = (i,s)
  · simp [amplitude,h]
  · have hn (w : State L) : overlap v (-w) = -overlap v w := by simp [overlap]
    simp only [amplitude, ← mul_apply_eq_comp, ann_ann _ _ h, LinearMap.neg_apply, hn, norm_neg, le_refl]

def coefficients (x v : State L) (s t : Spin) : Family L :=
  fun i j => star (amplitude x v s t i j)

lemma coefficients_balanced (hx : dotR x x ≤ 1) (hv : dotR v v ≤ 1) (s t : Spin) :
    Balanced (coefficients x v s t) := by
  simp only [Balanced, coefficients, norm_star]
  exact ⟨row hx hv s t, column hx hv s t⟩

lemma transition_sum (x v : State L) (s t : Spin) :
    (∑ i, dotR v (pairOp (coefficients x v s t) s t i x)) =
      ∑ i, ∑ j, ‖amplitude x v s t i j‖^2 := by
  refine sum_congr rfl fun i _ => ?_
  rw [pairOp, mul_apply_eq_comp, packet, LinearMap.sum_apply, dotR_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, dotR, ov_smul]
  change (star (amplitude x v s t i j) * amplitude x v s t i j).re = _
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma reorder (x v : State L) :
    (∑ p, ‖overlap v (removePair x p)‖^2) =
      ∑ s, ∑ t, ∑ i, ∑ j, ‖amplitude x v s t i j‖^2 := by
  rw [Fintype.sum_prod_type (α₁:=Mode L) (α₂:=Mode L)]
  simp only [Fintype.sum_prod_type (α₁:=Site L) (α₂:=Spin)]
  rw [sum_comm]
  apply Fintype.sum_congr
  intro s
  rw [sum_comm (f:=fun t i => ∑ j, ‖amplitude x v s t i j‖^2)]
  apply Fintype.sum_congr
  intro i
  exact sum_comm

/-- For the same maximizing final state in all four terms of Eq. (7),
choose one spin channel carrying at least one quarter of the total. -/
theorem select_channel (x : State L) :
    ∃ v : State L, overlap v v = 1 ∧ transitionWeight x v = largestFullEigenvalue x ∧
      ∃ s t : Spin, largestFullEigenvalue x / 4 ≤
        ∑ i, ∑ j, ‖amplitude x v s t i j‖^2 := by
  obtain ⟨v,hv,hmax⟩ := (fullPairGram_dual x).1
  refine ⟨v,hv,hmax,?_⟩
  let W (p : Spin × Spin) := ∑ i, ∑ j, ‖amplitude x v p.1 p.2 i j‖^2
  have hsum : (∑ _p : Spin × Spin, largestFullEigenvalue x / 4) ≤ ∑ p, W p := by
    rw [Fintype.sum_prod_type (f:=W), ← hmax, transitionWeight, reorder]
    rw [sum_const,card_univ,nsmul_eq_mul,show Fintype.card (Spin × Spin) = 4 by decide]
    unfold W
    push_cast
    exact le_of_eq (by ring)
  obtain ⟨⟨s,t⟩,_,hst⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨s,t,hst⟩

/-- Lemma C2 and the segment average. The input is the extensive eigenvalue
of Eq. (6), and the lower bound is exactly ρ²/32 as in Eq. (9). -/
theorem extensive_segment (hu : 0 < U) (hl : 4 ≤ L.n) (he : L.Bipartite)
    {x : State L} (hg : GroundState U x) {ρ : ℝ} (hρ : 0 < ρ)
    (hbig : ρ * L.n ≤ largestFullEigenvalue x)
    {m M : ℕ} (hm : 0 < m) (hk : Cost.costConst Δ U * ((M:ℝ)+1) < Real.sqrt L.n) :
    ∃ (z : State L) (i : Site L) (f : Family L) (s t : Spin),
      overlap z z = 1 ∧ Reflect.excess U x z ≤ 1 / ((M:ℝ)+1) ∧ Balanced f ∧
      ρ^2/32 ≤ signal f s t m i z := by
  obtain ⟨v,hv,_,s,t,hst⟩ := select_channel x
  have hb := coefficients_balanced (normalized_dot hg.1.1).le (normalized_dot hv).le s t
  have ha : ρ/4 ≤ dotR v (average (coefficients x v s t) s t x) := by
    rw [average_dot, transition_sum, le_inv_mul_iff₀ (Nat.cast_pos.mpr L.pos)]
    exact le_trans (by linarith only [hbig]) hst
  obtain ⟨z,i,hz,hx,hs⟩ := segment_trial hu hl he hg hb hm hk
    (by positivity : 0 < ρ/4) (normalized_dot hv).le ha
  exact ⟨z,i,_,s,t,hz,hx,hb,by rwa [show ρ^2/32 = (ρ/4)^2/2 by ring]⟩

/-- The large channel in Eq. (7) would give a persistent signal if
Eq. (6) held on arbitrarily large graphs. The maximizing state, spin
channel and orbitals may depend on the graph. -/
theorem channel_bound (Δ : ℕ) (hu : 0 < U) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ M : ℕ, ∃ G : Graph Δ, M ≤ G.n ∧ G.Bipartite ∧
      ∃ x : State G, GroundState U x ∧ ρ * G.n ≤ largestFullEigenvalue x) :
    persistent Δ U := by
  refine ⟨ρ^2/32, by positivity, ?_⟩
  intro m M hm
  obtain ⟨K,hK⟩ := exists_nat_gt ((Cost.costConst Δ U * ((M:ℝ)+1))^2)
  obtain ⟨G,hG,he,x,hg,hbig⟩ := h (M+K+m+4)
  have hk : Cost.costConst Δ U * ((M:ℝ)+1) < Real.sqrt G.n :=
    Real.lt_sqrt_of_sq_lt (hK.trans_le (Nat.cast_le.mpr (by omega)))
  obtain ⟨z,i,f,s,t,hz,hx,hb,hs⟩ := extensive_segment hu (by omega) he hg hρ hbig hm hk
  exact ⟨G,x,z,i,f,s,t,by omega,by omega,he,hg,hz,hx,hb.1,hs⟩

/-- The subextensive bound holds uniformly over graphs with a common degree
bound and all their normalized half-filled ground vectors. -/
theorem full_eigenvalue_limit_eps (Δ : ℕ) (hu : 0 < U) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ G : Graph Δ, N ≤ G.n → G.Bipartite →
    ∀ x : State G, GroundState U x → largestFullEigenvalue x < ε * (G.n:ℝ) := by
  intro ρ hρ
  by_contra! h
  exact no_persistent Δ hu (channel_bound Δ hu hρ h)

theorem full_eigenvalue_bound (Δ : ℕ) (hu : 0 < U) (he : 0 < ε) :
    ∃ M : ℕ, ∀ L : Graph Δ, M ≤ L.n → L.Bipartite → ∀ x : State L, GroundState U x →
      0 ≤ largestFullEigenvalue x ∧ largestFullEigenvalue x ≤ ε * (L.n:ℝ) := by
  obtain ⟨M,hM⟩ := full_eigenvalue_limit_eps Δ hu ε he
  exact ⟨M,fun L hL he x hx => ⟨largestFullEigenvalue_nonneg x,(hM L hL he x hx).le⟩⟩

/-- A bound for arbitrary complex coefficients on pairs, including
coefficients that depend on the ground state and both site indices. -/
theorem full_rayleigh (Δ : ℕ) (hu : 0 < U) (he : 0 < ε) :
    ∃ M : ℕ, ∀ L : Graph Δ, M ≤ L.n → L.Bipartite → ∀ x : State L, GroundState U x →
      ∀ a : PairIndex L → ℂ, dotR (combination x a) (combination x a)
        ≤ ε * (L.n:ℝ) * ∑ p, ‖a p‖^2 := by
  obtain ⟨M,hM⟩ := full_eigenvalue_limit_eps Δ hu ε he
  refine ⟨M,?_⟩
  intro L hl he x hx a
  exact (fullPairGram_rayleigh x a).trans
    (mul_le_mul_of_nonneg_right (hM L hl he x hx).le (by positivity))

/-- The single-channel upper bound is a corollary of the full bound. -/
theorem single_channel_bound (Δ : ℕ) (hu : 0 < U) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {L : Graph Δ}, N ≤ L.n → L.Bipartite → ∀ {x v : State L}, GroundState U x →
      dotR v v ≤ 1 → ∀ s t : Spin,
      (∑ i, ∑ j, ‖amplitude x v s t i j‖^2) ≤ ε * (L.n:ℝ) := by
  obtain ⟨M,hM⟩ := full_eigenvalue_limit_eps Δ hu ε hε
  refine ⟨M,?_⟩
  intro L hl he x v hx hv s t
  refine le_trans ?_ ((transitionWeight_le x v hv).trans (hM L hl he x hx).le)
  rw [transitionWeight,reorder]
  exact (single_le_sum (f:=fun t => ∑ i, ∑ j, ‖amplitude x v s t i j‖^2)
    (fun _ _ => by positivity) (mem_univ t)).trans
    (single_le_sum (f:=fun s => ∑ t, ∑ i, ∑ j, ‖amplitude x v s t i j‖^2)
      (fun _ _ => by positivity) (mem_univ s))

open Filter
open scoped Topology

lemma normalized_sup_bound {S : Set ℝ} {v : ℝ}
    (hv : 0 < v) (hε : 0 < ε) (hs : S.Nonempty)
    (h : ∀ y ∈ S, 0 ≤ y ∧ y ≤ ε/2 * v) : dist (sSup S / v) 0 < ε := by
  have hb : ∀ y ∈ S, y ≤ ε/2 * v := fun y hy => (h y hy).2
  obtain ⟨y,hy⟩ := hs
  have hn := (h y hy).1.trans (le_csSup ⟨_,hb⟩ hy)
  have hu : sSup S / v ≤ ε/2 := (div_le_iff₀ hv).mpr (csSup_le ⟨y,hy⟩ hb)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hn hv.le)]
  exact hu.trans_lt (half_lt_self hε)

/-- The largest eigenvalue divided by the number of vertices tends to zero
along every sequence of connected bipartite graphs of bounded degree with
order tending to infinity. The supremum ranges over all ground states. -/
theorem full_eigenvalue_limit (hu : 0 < U) (G : ℕ → Graph Δ)
    (hb : ∀ n, (G n).Bipartite) (hG : Tendsto (fun n => (G n).n) atTop atTop) :
    Tendsto (fun n =>
      sSup {y : ℝ | ∃ x : State (G n), GroundState U x ∧ y = largestFullEigenvalue x}
        / ((G n).n:ℝ)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨M,hM⟩ := full_eigenvalue_bound Δ hu (half_pos hε)
  filter_upwards [hG.eventually (eventually_ge_atTop M)] with n hn
  obtain ⟨x,hx⟩ := exists_ground U (G n)
  refine normalized_sup_bound (Nat.cast_pos.mpr (G n).pos) hε ⟨_,x,hx,rfl⟩ ?_
  rintro y ⟨z,hz,rfl⟩
  exact hM (G n) hn (hb n) z hz

/-- A fixed positive pair occupation per vertex on arbitrarily large graphs. -/
def HasFullODLRO (Δ : ℕ) (U : ℝ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ M : ℕ, ∃ G : Graph Δ, M ≤ G.n ∧ G.Bipartite ∧
    ∃ x : State G, GroundState U x ∧ ρ * (G.n:ℝ) ≤ largestFullEigenvalue x

theorem no_full_ODLRO (Δ : ℕ) (hu : 0 < U) : ¬ HasFullODLRO Δ U := by
  rintro ⟨ρ,hρ,witness⟩
  obtain ⟨M,hM⟩ := full_eigenvalue_limit_eps Δ hu ρ hρ
  obtain ⟨G,hG,he,x,hx,hbig⟩ := witness M
  exact (hM G hG he x hx).not_ge hbig

end Hubbard.GraphPair
