/-
Adapted from Benedikt Fauseweh, FullDensity.lean, 2026, Zenodo
https://doi.org/10.5281/zenodo.25394137 (CC BY 4.0)
https://creativecommons.org/licenses/by/4.0/
Changes by manybody-lab: split modules, expose intermediate lemmas and
port to Lean/mathlib 4.37.1 for reuse. See PROVENANCE.md.
-/
module

public import NoGo.Original.Window

@[expose] public section

variable {Δ : ℕ}
noncomputable section

/-! ## Energy estimate independent of the pair separation

Rows and columns have Euclidean norm at most one. A first commutator with
a single field is therefore bounded by two. A second commutator costs at
most 2√V per row or column, hence at most 4√V for the two together.
-/

namespace Hubbard.GraphPair
open Finset Reflect Reflect.SpinBound
variable {L : Graph Δ}

def Balanced (f : Family L) : Prop :=
  (∀ i, ∑ j, ‖f i j‖^2 ≤ 1) ∧ (∀ j, ∑ i, ‖f i j‖^2 ≤ 1)

def pairSum (f : Family L) (s t : Spin) : Op L := ∑ i, pairOp f s t i

def dualSum (f : Family L) (s t : Spin) : Op L :=
  ∑ i, ∑ j, star (f i j) • (cre (i,s) * cre (j,t))

lemma pairSum_eq (f : Family L) (s t : Spin) :
    pairSum f s t = ∑ i, ∑ j, f i j • (ann (j,t) * ann (i,s)) := by
  simp only [pairSum, pairOp, packet, sum_mul, smul_mul_assoc]

lemma pairSum_adj (f : Family L) (s t : Spin) (x y : State L) :
    overlap (pairSum f s t x) y = overlap x (dualSum f s t y) := by
  simp only [pairSum_eq, dualSum, LinearMap.sum_apply, LinearMap.smul_apply, ov_sum_left,
    ov_sum, ov_smul_left, ov_smul, mul_apply_eq_comp, adj_ann]

namespace Cost
variable {f : Family L} {s t : Spin}

lemma shift {A B C X Y : Op L} (h : A*B+B*A = X) (k : A*C+C*A = Y) :
    right (B*C) A = X*C-B*Y := by
  change A*(B*C)-(B*C)*A = _
  rw [← h, ← k, add_mul, mul_add, mul_assoc, mul_assoc, mul_assoc]; abel

lemma car (a b : Mode L) :
    ann a * cre b + cre b * ann a = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst b; simp [car_same]
  · rw [ann_cre a b h, neg_add_cancel, ite_eq_right h]

lemma shift_cre (a b c : Mode L) :
    left (cre a) (ann b * ann c) =
    (if b = a then ann c else 0) - (if c = a then ann b else 0) := by
  have hb := (add_comm _ _).trans (car b a)
  have hc := (add_comm _ _).trans (car c a)
  change right _ _ = _
  rw [shift hb hc]; split_ifs <;> simp_all only [ite_true, one_mul, mul_one, mul_zero, zero_mul,
    ite_false]

lemma shift_ann (a b c : Mode L) :
    left (ann a) (cre b * cre c) =
    (if b = a then cre c else 0) - (if c = a then cre b else 0) := by
  change right _ _ = _
  rw [shift (car a b) (car a c)]
  by_cases hb : a = b <;> by_cases hc : a = c <;> simp [hb, hc, eq_comm]

lemma either {A : Op L} {p : Prop} [Decidable p] {r : ℝ} (hr : 0 ≤ r)
    (h : OpBound A r) : OpBound (if p then A else 0) r := by
  split
  · exact h
  · intro x
    rw [LinearMap.zero_apply, length_zero]
    exact mul_nonneg hr (length_nonneg _)

lemma lower_eq (f : Family L) (s t : Spin) (a : Mode L) :
    left (cre a) (pairSum f s t) =
       (if t = a.2 then packet (fun i => f i a.1) s else 0)
     - (if s = a.2 then packet (f a.1) t else 0) := by
  rw [pairSum_eq]
  rcases a with ⟨i,r⟩
  simp only [map_sum, map_smul, shift_cre, smul_sub, sum_sub_distrib, Prod.mk.injEq]
  by_cases ht : t = r <;> by_cases hs : s = r <;>
    simp [hs, ht, packet, smul_ite]

lemma upper_eq (f : Family L) (s t : Spin) (a : Mode L) :
    left (ann a) (dualSum f s t) =
       (if s = a.2 then upper (fun j => (j,t)) (f a.1) else 0)
     - (if t = a.2 then upper (fun i => (i,s)) (fun i => f i a.1) else 0) := by
  rw [dualSum]
  rcases a with ⟨i,r⟩
  simp only [map_sum, map_smul, shift_ann, smul_sub, sum_sub_distrib, Prod.mk.injEq]
  by_cases ht : t = r <;> by_cases hs : s = r <;>
    simp [hs, ht, upper, smul_ite]

lemma first_cre (hf : Balanced f) (s t : Spin) (a : Mode L) :
    OpBound (left (cre a) (pairSum f s t)) 2 := by
  rw [lower_eq]
  exact ((either zero_le_one (p:=t=a.2) (unit (packet_contract (hf.2 a.1) s))).sub
    (either zero_le_one (p:=s=a.2) (unit (packet_contract (hf.1 a.1) t)))).mono (by norm_num)

lemma first_ann (hf : Balanced f) (s t : Spin) (a : Mode L) :
    OpBound (left (ann a) (dualSum f s t)) 2 := by
  have h (r : Spin) : Function.Injective (fun i : Site L => (i,r)) :=
    fun _ _ e => congrArg Prod.fst e
  rw [upper_eq]
  exact ((either zero_le_one (p:=s=a.2) (unit (upper_contract (h t) (hf.1 a.1)))).sub
    (either zero_le_one (p:=t=a.2) (unit (upper_contract (h s) (hf.2 a.1))))).mono (by norm_num)

lemma change_dir {A B : Op L} {r : ℝ} (h : OpBound (right B A) r) :
    OpBound (left B A) r := by
  have he : left B A = (-1 : ℂ) • right B A := by
    change B * A - A * B = (-1 : ℂ) • (A * B - B * A)
    ext x; simp [sub_eq_add_neg, add_comm]
  rw [he]
  exact ((h.smul _)).mono (by simp)

lemma ct {A B C : Op L} (h : A*B + B*A = 0) (k : A*C + C*A = 0) :
    left A (B*C) = 0 := by
  exact (shift h k).trans (by simp)

lemma ann_same (a b : Mode L) : ann a * ann b + ann b * ann a = 0 := by
  by_cases h : a = b
  · subst b; rw [ann_nil, add_zero]
  · rw [ann_ann _ _ h, neg_add_cancel]

lemma cre_same (a b : Mode L) : cre a * cre b + cre b * cre a = 0 := by
  by_cases h : a = b
  · subst b; rw [cre_nil, add_zero]
  · rw [cre_cre _ _ h, neg_add_cancel]

lemma same_ann (f : Family L) (s t : Spin) (a : Mode L) :
    right (pairSum f s t) (ann a) = 0 := by
  change left (ann a) (pairSum f s t) = 0
  simp only [pairSum_eq, map_sum, map_smul, ct (ann_same _ _) (ann_same _ _), smul_zero, sum_const_zero]

lemma same_cre (f : Family L) (s t : Spin) (a : Mode L) :
    left (dualSum f s t) (cre a) = 0 := by
  change right (cre a) (dualSum f s t) = 0
  have h (u v : Mode L) : right (cre a) (cre u * cre v) = 0 := by
    change cre u * cre v * cre a - cre a * (cre u * cre v) = 0
    exact sub_eq_zero.mpr (sub_eq_zero.mp (ct (cre_same a u) (cre_same a v))).symm
  simp only [dualSum, map_sum, map_smul, h, smul_zero, sum_const_zero]

lemma zb {r : ℝ} (hr : 0 ≤ r) : OpBound (0 : Op L) r := by
  intro x; rw [LinearMap.zero_apply, length_zero]
  exact mul_nonneg hr (length_nonneg _)

lemma l1 {u : Site L → ℂ} (hu : ∑ i, ‖u i‖^2 ≤ 1) : ∑ i, ‖u i‖ ≤ Real.sqrt L.n := by
  apply Real.le_sqrt_of_sq_le
  have hc : (univ : Finset (Site L)).card = L.n := by simp [Site]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Site L => (1:ℝ)) (fun i => ‖u i‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, hc, mul_one] at h
  exact h.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hu)

lemma second_aux (hf : Balanced f) (s t : Spin) {g : Site L → ℂ}
    (hg : ∑ i, ‖g i‖^2 ≤ 1) (r : Spin) :
    OpBound (left (dualSum f s t) (packet g r)) (2*Real.sqrt L.n) := by
  rw [packet, map_sum]
  simp only [map_smul]
  refine (OpBound.sum (fun i _ =>
    (change_dir (A:=ann (i,r)) (B:=dualSum f s t) (first_ann hf s t _)).smul (g i))).mono ?_
  rw [← sum_mul, mul_comm 2]
  exact mul_le_mul_of_nonneg_right (l1 hg) (by norm_num)

lemma second (hf : Balanced f) (s t : Spin) (a : Mode L) :
    OpBound (left (dualSum f s t) (right (pairSum f s t) (cre a))) (4*Real.sqrt L.n) := by
  change OpBound (left _ (left (cre a) (pairSum f s t))) _
  rw [lower_eq, map_sub, apply_ite (left _), apply_ite (left _), map_zero]
  exact ((either (by positivity) (p:=t=a.2) (second_aux hf s t (hf.2 a.1) s)).sub
    (either (by positivity) (p:=s=a.2) (second_aux hf s t (hf.1 a.1) t))).mono (by linarith)

lemma deriv (T A B : Op L) :
    left T (A*B) = left T A * B + A * left T B := by
  change T*(A*B)-A*B*T = (T*A-A*T)*B+A*(T*B-B*T)
  rw [sub_mul, mul_sub]; simp only [mul_assoc]; abel

lemma derivR (T A B : Op L) :
    right T (A*B) = right T A * B + A * right T B := by
  change (A*B)*T-T*(A*B) = (A*T-T*A)*B+A*(B*T-T*B)
  rw [sub_mul, mul_sub]; simp only [mul_assoc]; abel

structure Good (C D A : Op L) (n : ℝ) : Prop where
  bound : OpBound A 1
  first : OpBound (right C A) n
  other : OpBound (left D A) n
  both : OpBound (left D (right C A)) (n^2*Real.sqrt L.n)

lemma Good.mul {C D A B : Op L} {n : ℝ} (hA : Good C D A n) (hB : Good C D B n)
    (hn : 0 ≤ n) (hl : 1 ≤ L.n) : Good C D (A*B) (n+n) := by
  refine ⟨(hA.bound.mul hB.bound zero_le_one).mono (by norm_num), ?_, ?_, ?_⟩
  · rw [derivR]
    exact ((hA.first.mul hB.bound hn).add (hA.bound.mul hB.first zero_le_one)).mono (by simp)
  · rw [deriv]
    exact ((hA.other.mul hB.bound hn).add (hA.bound.mul hB.other zero_le_one)).mono (by simp)
  · rw [derivR, map_add, deriv, deriv]
    refine (((hA.both.mul hB.bound (by positivity)).add (hA.first.mul hB.other hn)).add
      ((hA.other.mul hB.first hn).add (hA.bound.mul hB.both zero_le_one))).mono ?_
    have h : (1:ℝ) ≤ Real.sqrt L.n := by
      rw [← Real.sqrt_one]
      apply Real.sqrt_le_sqrt
      exact_mod_cast hl
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg n)]

lemma good_cre (hf : Balanced f) (s t : Spin) (a : Mode L) :
    Good (pairSum f s t) (dualSum f s t) (cre a) 2 := by
  refine ⟨unit (cre_contract _), first_cre hf s t _, ?_, (second hf s t _).mono (by norm_num)⟩
  rw [same_cre]; exact zb (by norm_num)

lemma good_ann (hf : Balanced f) (s t : Spin) (a : Mode L) :
    Good (pairSum f s t) (dualSum f s t) (ann a) 2 := by
  refine ⟨unit (ann_contract _), ?_, change_dir (first_ann hf s t _), ?_⟩
  · rw [same_ann]; exact zb (by norm_num)
  · rw [same_ann, map_zero]; exact zb (by positivity)

lemma hopping_weight :
    ∑ p : HopIdx L, |hopping p.1 p.2.1| ≤ (L.n:ℝ) * (2 * Δ) := by
  rw [Fintype.sum_prod_type (α₁:=Site L) (α₂:=Site L × Spin)]
  calc
    _ ≤ ∑ _i : Site L, 2 * (Δ:ℝ) := by
      refine sum_le_sum fun i _ => ?_
      rw [Fintype.sum_prod_type (α₁:=Site L) (α₂:=Spin)]
      simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
      rw [show Fintype.card Spin = 2 by simp [Spin]]
      push_cast
      exact mul_le_mul_of_nonneg_left (hop_row i) (by norm_num)
    _ = _ := by simp [Site, nsmul_eq_mul]

/-- The on-site interaction contributes 64|U|, the hopping 32Δ, and the number term 16|U|. -/
def costConst (Δ : ℕ) (U : ℝ) := 80 * |U| + 32 * (Δ:ℝ)

theorem cost_bound (U : ℝ) (hl : 1 ≤ L.n) (hf : Balanced f) (s t : Spin) :
    OpBound (bracket (dualSum f s t) (bracket (grand U) (pairSum f s t)))
      (costConst Δ U * (L.n:ℝ) * Real.sqrt L.n) := by
  let F := (left (dualSum f s t)).comp (right (pairSum f s t))
  have hbil (a b : Mode L) : OpBound (F (cre a * ann b)) (16*Real.sqrt L.n) :=
    (((good_cre hf s t a).mul (good_ann hf s t b) (by norm_num) hl).both).mono (by norm_num)
  have hsite (i : Site L) : OpBound (F (hTerm (.inl i))) (64*Real.sqrt L.n) := by
    have h := ((good_cre hf s t (i,0)).mul (good_cre hf s t (i,1)) (by norm_num) hl).mul
      ((good_ann hf s t (i,1)).mul (good_ann hf s t (i,0)) (by norm_num) hl) (by norm_num) hl
    exact h.both.mono (by norm_num)
  have hhop (p : HopIdx L) : OpBound (F (hTerm (.inr p))) (16*Real.sqrt L.n) :=
    hbil (p.1, p.2.2) (p.2.1, p.2.2)
  change OpBound (F (grand U)) _
  rw [grand, ham, Fintype.sum_sum_type]
  simp only [totalN, map_sub, map_add, map_sum, map_smul]
  refine (((OpBound.sum (fun i _ => (hsite i).smul (hWeight U (.inl i)))).add
    (OpBound.sum (fun p _ => (hhop p).smul (hWeight U (.inr p))))).sub
    ((OpBound.sum (T:=fun a => F (number a)) (fun a _ => hbil a a)).smul _)).mono ?_
  simp only [hWeight, Complex.norm_real, Real.norm_eq_abs, abs_neg, sum_const, card_univ,
    nsmul_eq_mul, show Fintype.card (Site L) = L.n by simp [Site],
    show Fintype.card (Mode L) = L.n*2 by simp [Mode,Site], costConst]
  rw [← sum_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right (hopping_weight (L:=L))
    (show (0:ℝ) ≤ 16*Real.sqrt L.n by positivity)]

end Cost
end Hubbard.GraphPair

/-! ## A low-energy trial state for arbitrary pairs -/

namespace Hubbard.GraphPair
open Finset Reflect Cost
variable {L : Graph Δ} {m M : ℕ} {U c : ℝ} {x : State L} {f : Family L} {s t : Spin}

lemma double_identity (f : Family L) (s t : Spin) (B : Op L)
    (hs : ∀ u v, dotR u (B v) = dotR v (B u)) (hx : B x = 0) :
    dotR x (bracket (dualSum f s t) (bracket B (pairSum f s t)) x) =
      dotR (pairSum f s t x) (B (pairSum f s t x)) +
      dotR (dualSum f s t x) (B (dualSum f s t x)) := by
  have ha (v : State L) : dotR x (dualSum f s t v) = dotR (pairSum f s t x) v :=
    congrArg Complex.re (pairSum_adj f s t x v).symm
  have hb (v : State L) : dotR x (pairSum f s t v) = dotR (dualSum f s t x) v := by
    rw [dotR_comm x, dotR, pairSum_adj, ← dotR, dotR_comm]
  have hz (v : State L) : dotR x (B v) = 0 := by
    rw [hs, hx]
    simp [dotR, overlap]
  simp only [bracket, LinearMap.sub_apply, mul_apply_eq_comp, hx, map_zero, sub_zero, dr_sub,
    ha, hb, hz, zero_sub, sub_neg_eq_add]

lemma raw (hu : 0 < U) (hl : 1 ≤ L.n) (he : L.Bipartite) (hg : GroundState U x)
    (hf : Balanced f) (s t : Spin) :
    dotR (pairSum f s t x) (shifted (grand U) (dotR x (grand U x)) (pairSum f s t x))
      ≤ costConst Δ U * (L.n:ℝ) * Real.sqrt L.n := by
  let B : Op L := shifted (grand U) (dotR x (grand U x))
  have hs (u v : State L) : dotR u (B v) = dotR v (B u) := by
    simp only [B, shifted_apply, dr_sub, dotR_rmul, grand_symm U u v, dotR_comm u v]
  have hz : B x = 0 := by
    rw [show B = _ from rfl, shifted_apply, grand_energy U (half_sector hg.1),
      normalized_dot hg.1.1, mul_one]
    apply sub_eq_zero.mpr
    rw [grand, LinearMap.sub_apply, LinearMap.smul_apply, ground_eigen hg,
      totalN_sector (half_sector hg.1), smul_smul, ← sub_smul]
    push_cast
    rfl
  have hp (v : State L) : 0 ≤ dotR v (B v) := by
    rw [show B = _ from rfl, shifted_apply, dr_sub, dotR_rmul, sub_nonneg]
    exact grand_bound hu he hg v
  have hb : dotR x (bracket (dualSum f s t) (bracket B (pairSum f s t)) x)
      ≤ costConst Δ U * (L.n:ℝ) * Real.sqrt L.n := by
    unfold B
    rw [shifted_bracket_eq]
    refine (dot_le_length _ _).trans ?_
    have h := cost_bound U hl hf s t x
    rw [length_one hg.1.1, mul_one] at h
    rw [length_one hg.1.1, one_mul]
    exact h
  rw [double_identity f s t B hs hz] at hb
  exact (le_add_of_nonneg_right (hp _)).trans hb

def average (f : Family L) (s t : Spin) : Op L :=
  (↑(L.n:ℝ)⁻¹ : ℂ) • pairSum f s t

lemma average_dot (f : Family L) (s t : Spin) (x v : State L) :
    dotR v (average f s t x) = (L.n:ℝ)⁻¹ * ∑ i, dotR v (pairOp f s t i x) := by
  rw [average, LinearMap.smul_apply, dotR_rmul, pairSum,
    LinearMap.sum_apply, dotR_sum]

lemma average_sector {N : ℕ} (f : Family L) (s t : Spin) (hx : Sector N x) :
    Sector (N-2) (average f s t x) := by
  simp only [average, LinearMap.smul_apply, pairSum_eq, LinearMap.sum_apply, mul_apply_eq_comp]
  exact sector_smul (sector_sum _ fun _ => sector_sum _ fun _ =>
    sector_smul (ann_sector _ (ann_sector _ hx)) _) _

lemma average_unit (hl : 1 ≤ L.n) (hx : overlap x x = 1) (hf : Balanced f) (s t : Spin) :
    dotR (average f s t x) (average f s t x) ≤ 1 := by
  have h (i : Site L) : OpBound (pairOp f s t i) 1 :=
    SpinBound.unit ((packet_contract (hf.1 i) t).mul (ann_contract _))
  have h' := (OpBound.sum (s:=univ) (fun i _ => h i)).smul (↑(L.n:ℝ)⁻¹ : ℂ) x
  have hn : (0:ℝ) < L.n := Nat.cast_pos.mpr hl
  rw [length_one hx, mul_one, Complex.norm_real, norm_inv, Real.norm_eq_abs, abs_of_nonneg
    hn.le, sum_const, nsmul_eq_mul, mul_one, card_univ,
    show Fintype.card (Site L) = L.n by simp [Site], inv_mul_cancel₀ (by positivity)] at h'
  rw [← length_sq]
  exact (pow_le_pow_left₀ (length_nonneg _) h' 2).trans_eq (one_pow _)

lemma cost (hu : 0 < U) (hl : 4 ≤ L.n) (he : L.Bipartite) (hg : GroundState U x)
    (hf : Balanced f) (s t : Spin) :
    let w := x + average f s t x
    1 ≤ dotR w w ∧ dotR w w ≤ 2 ∧
      (dotR w (grand U w) - dotR x (grand U x) * dotR w w) * Real.sqrt L.n ≤ costConst Δ U := by
  intro w
  let v := average f s t x
  have hn : 2 ≤ L.n := by omega
  have hsec := half_sector hg.1
  have hv := average_sector f s t hsec
  have hnorm : dotR w w = 1 + dotR v v := by
    change dotR (x+v) (x+v) = _
    rw [dr_add_left, dotR_add, dotR_add, normalized_dot hg.1.1, dotR_comm v x,
      sector_orthogonal hsec hv (by omega), add_zero, zero_add]
  have hgrand : dotR w (grand U w) = dotR x (grand U x) + dotR v (grand U v) := by
    change dotR (x+v) (grand U (x+v)) = _
    rw [map_add, dr_add_left, dotR_add, dotR_add,
      sector_orthogonal hsec (grand_sector U hv) (by omega),
      sector_orthogonal hv (grand_sector U hsec) (by omega), add_zero, zero_add]
  have hcost : dotR v (shifted (grand U) (dotR x (grand U x)) v) * Real.sqrt L.n ≤ costConst Δ U := by
    have hp : (0:ℝ) < L.n := Nat.cast_pos.mpr (by omega)
    simp only [v, average, LinearMap.smul_apply, map_smul, dr_left, dotR_rmul]
    have hr := mul_le_mul_of_nonneg_right (raw hu (by omega) he hg hf s t)
      (Real.sqrt_nonneg (L.n:ℝ))
    rw [mul_assoc (costConst Δ U * _), ← sq, Real.sq_sqrt hp.le] at hr
    field_simp
    linarith only [hr]
  rw [hnorm,hgrand]
  refine ⟨le_add_of_nonneg_right (dot_nonneg _), ?_, ?_⟩
  · rw [show (2:ℝ) = 1+1 by norm_num]
    exact add_le_add le_rfl (average_unit (by omega) hg.1.1 hf s t)
  · rw [shifted_apply, dr_sub, dotR_rmul] at hcost
    linarith only [hcost]

lemma trial_excess {w : State L} {M : ℕ} {D k : ℝ}
    (hw : 1 ≤ dotR w w)
    (hc : (dotR w (grand U w)-dotR x (grand U x)*dotR w w)*k ≤ D)
    (hk : D*((M:ℝ)+1) < k) (hp : 0 < k) :
    excess U x (unitState w) ≤ 1 / (M+1:ℝ) := by
  have hwp := zero_lt_one.trans_le hw
  have h : dotR w (grand U w) - dotR x (grand U x)*dotR w w ≤ 1 / (M+1:ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hp
    linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (M:ℝ)+1),hk]
  rw [excess,unit_scale _ hwp,sub_le_iff_le_add,div_le_iff₀ hwp]
  linarith only [h,mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 1/((M:ℝ)+1))]

lemma sum_signal (hm : 0 < m) (f : Family L) (s t : Spin) (z : State L) :
    (∑ i, signal f s t m i z) = ∑ j, dotR z (pairOp f s t j z) := by
  let g (j : Site L) := dotR z (pairOp f s t j z)
  have shift (k : Fin m) : (∑ i, g (lineSite i k)) = ∑ i, g i := by
    let e := Equiv.ofBijective (fun i : Site L => lineSite i k)
      (lineSite_perm _)
    exact Equiv.sum_comp e g
  simp only [signal, signalOp, lineOp_dot, ← mul_sum]
  rw [sum_comm]
  change (m:ℝ)⁻¹ * ∑ k : Fin m, ∑ i, g (lineSite i k) = _
  simp only [shift, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (by positivity : (m:ℝ) ≠ 0)]

lemma segment (hl : 1 ≤ L.n) (hm : 0 < m) (z : State L)
    (h : c ≤ dotR z (average f s t z)) : ∃ i, c ≤ signal f s t m i z := by
  by_contra! h'
  have hp : (0:ℝ) < L.n := Nat.cast_pos.mpr hl
  have hn : (univ : Finset (Site L)).Nonempty :=
    ⟨⟨0,hl⟩,mem_univ _⟩
  have hsum := sum_lt_sum_of_nonempty hn (fun i _ => h' i)
  rw [sum_signal hm, sum_const, nsmul_eq_mul, card_univ,
    show Fintype.card (Site L) = L.n by simp [Site]] at hsum
  rw [average_dot, le_inv_mul_iff₀ (by positivity)] at h
  exact hsum.not_ge h

lemma sector_cross (hg : GroundState U x) (hl : 4 ≤ L.n) (f : Family L) (s t : Spin) :
    let A := average f s t
    dotR (x + A x) (A (x + A x)) = dotR (A x) (A x) := by
  intro A
  have hn : 4 ≤ L.n := by omega
  have hs := half_sector hg.1
  have hv := average_sector f s t hs
  have hw := average_sector f s t hv
  rw [map_add, dr_add_left, dotR_add, dotR_add, sector_orthogonal hs hv (by omega),
    sector_orthogonal hs hw (by omega), sector_orthogonal hv hw (by omega)]
  ring

/-- A nonzero mean transition amplitude yields a comparable expectation on any
fixed segment length, with error controlled in total energy. -/
theorem segment_trial (hu : 0 < U) (hl : 4 ≤ L.n) (he : L.Bipartite) (hg : GroundState U x)
    (hf : Balanced f) (hm : 0 < m) (hk : costConst Δ U * ((M:ℝ)+1) < Real.sqrt L.n)
    (hc : 0 < c) {v : State L} (hv : dotR v v ≤ 1) (h : c ≤ dotR v (average f s t x)) :
    ∃ (z : State L) (i : Site L), overlap z z = 1 ∧ excess U x z ≤ 1 / ((M:ℝ)+1) ∧
      c^2/2 ≤ signal f s t m i z := by
  let w := x + average f s t x
  obtain ⟨hw,hw2,hk'⟩ := cost hu hl he hg hf s t
  have hp : 0 < dotR w w := zero_lt_one.trans_le hw
  have hv1 : stateLength v ≤ 1 := (Real.sqrt_le_sqrt hv).trans_eq Real.sqrt_one
  have hnorm := (h.trans (dot_le_length _ _)).trans (mul_le_of_le_one_left (length_nonneg _) hv1)
  have hs : c^2/2 ≤ dotR (unitState w) (average f s t (unitState w)) := by
    rw [unit_scale _ hp, sector_cross hg hl f s t]
    rw [div_le_div_iff₀ (by norm_num) hp]
    have hn := pow_le_pow_left₀ hc.le hnorm 2
    rw [length_sq] at hn
    linarith only [hn, mul_le_mul_of_nonneg_left hw2 (sq_nonneg c)]
  obtain ⟨i,hi⟩ := segment (by omega) hm _ hs
  exact ⟨unitState w,i,unit_overlap hp,trial_excess hw hk' hk
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr L.pos)),hi⟩

end Hubbard.GraphPair

/-! ## Uniform local overlaps and second moments on arbitrary vertex sets -/
namespace Hubbard.GraphPair.Reflect
open Matrix SpinBasis Filter Finset
open scoped Topology ComplexOrder
variable {L : Graph Δ} {U : ℝ}

/-- Lemma E1. The energy threshold is uniform in the graph and in both vertices. -/
theorem polar_link_uniform (Δ : ℕ) (hu : 0 < U) (r : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {L : Graph Δ} (x z : State L) (P Q : Mat (SpinSet L)) (i j : Site L),
      L.Bipartite → GroundState U x → overlap z z = 1 → excess U x z ≤ ε →
      SpinPolar U x z P Q → Near r i j →
      tau (blockPlus z P Q) (blockMinus z P Q) (dblLink i j) (dblLink i j) ≤ δ := by
  by_contra! h
  choose L x z P Q i j he hg hz hx hp hr hh using
    fun n : ℕ => h (1 / ((n:ℝ)+1)) (by positivity)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hd' : Tendsto (fun n => excess U (x n) (z n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop ht)
      (fun n => excess_nonneg hu (he n) (hg n) (hz n)) hx
  have ha := polar_link hu he hg hp hd' i j hr
  unfold Null at ha
  obtain ⟨n,hn⟩ := (ha.eventually (gt_mem_nhds hd)).exists
  exact hn.not_ge (hh n).le

lemma magAt_inner (i j : Site L) (C : Mat (SpinSet L)) :
    ip (magAt i C) (magAt j C) = tau C C (link i j) (link i j) := by
  have hh := ip_sandwich (oneAnn i)ᴴ C (magAt j C)
  rw [conjTranspose_conjTranspose, sandwich_apply, sandwich_apply] at hh
  change ip (oneAnn i * C * (oneAnn i)ᴴ) (magAt j C) = _
  rw [← hh]
  simp only [magAt, tau, link, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma magAt_tau (i j : Site L) (z : State L) (P Q : Mat (SpinSet L)) :
    tau (blockPlus z P Q) (blockMinus z P Q) (dblLink i j) (dblLink i j) =
       ip (magAt i P) (magAt j P) + ip (magAt i Q) (magAt j Q) -
         2 * ip (magAt i (adjusted z)) (magAt j (adjusted z)) := by
  rw [blockPlus,blockMinus,dblLink,tau_dup,magAt_inner,magAt_inner,magAt_inner]
  rfl

/-- The staggered lowering operator averaged over I. -/
def setB (I : Finset (Site L)) : Op L :=
  (I.card:ℂ)⁻¹ • ∑ i ∈ I, magOp i

/-- Matrix representative of the same average, acting on an arbitrary matrix. -/
def setMag (I : Finset (Site L)) (C : Mat (SpinSet L)) :=
  (I.card:ℂ)⁻¹ • ∑ i ∈ I, magAt i C

lemma adjusted_setB (I : Finset (Site L)) (z : State L) :
    adjusted (setB I z) = setMag I (adjusted z) := by
  rw [setB, setMag, ← sum_coe_sort I magOp, ← sum_coe_sort I (fun i => magAt i (adjusted z))]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, adjusted_smul, adjusted_sum,
    adjusted_mag, magAt]

lemma setMag_ip (I : Finset (Site L)) (A C : Mat (SpinSet L)) :
    ip A (setMag I C) = (I.card:ℝ)⁻¹ * ∑ i ∈ I, ip A (magAt i C) := by
  rw [setMag, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ip_smul,
    ← sum_coe_sort I (fun i => magAt i C), ip_sum, ← sum_coe_sort I (fun i => ip A (magAt i C))]

lemma setMag_sq (I : Finset (Site L)) (A : Mat (SpinSet L)) :
    ip (setMag I A) (setMag I A) =
      (I.card:ℝ)⁻¹ * ((I.card:ℝ)⁻¹ * ∑ i ∈ I, ∑ j ∈ I, ip (magAt i A) (magAt j A)) := by
  rw [setMag_ip]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [ip_comm, setMag_ip]

/-- Lemma F1, first assertion. This exact identity requires no distance or energy bound. -/
theorem spin_moment (I : Finset (Site L)) (z : State L) (P Q : Mat (SpinSet L)) :
    ip (setMag I P) (setMag I P) + ip (setMag I Q) (setMag I Q) -
      2 * dotR (setB I z) (setB I z) =
    1 / (I.card:ℝ)^2 * ∑ i ∈ I, ∑ j ∈ I,
      tau (blockPlus z P Q) (blockMinus z P Q) (dblLink i j) (dblLink i j) := by
  rw [← adjusted_ip, adjusted_setB]
  simp only [setMag_sq, magAt_tau, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  ring

/-- Lemma F1, second assertion. The set need not be a segment and the
graph need not exceed any additional size threshold. -/
theorem spin_moment_uniform (Δ : ℕ) (hu : 0 < U) (m : ℕ) (hm : 0 < m)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {L : Graph Δ} (x z : State L) (I : Finset (Site L))
      (P Q : Mat (SpinSet L)), I.card = m →
      (∀ i ∈ I, ∀ j ∈ I, Near (3*(m-1)) i j) →
      L.Bipartite → GroundState U x → overlap z z = 1 → excess U x z ≤ ε →
      SpinPolar U x z P Q →
      (ip (setMag I P) (setMag I P) + ip (setMag I Q) (setMag I Q))/2 ≤
        dotR (setB I z) (setB I z) + δ := by
  obtain ⟨ε,hε,hlink⟩ := polar_link_uniform Δ hu (3*(m-1)) (δ:=2*δ) (by positivity)
  refine ⟨ε,hε,?_⟩
  intro L x z I P Q hI hr he hg hz hx hp
  have hs : (∑ i ∈ I, ∑ j ∈ I,
      tau (blockPlus z P Q) (blockMinus z P Q) (dblLink i j) (dblLink i j)) ≤
      ∑ _ ∈ I, ∑ _ ∈ I, 2*δ :=
    sum_le_sum fun i hi => sum_le_sum fun j hj => hlink x z P Q i j he hg hz hx hp (hr i hi j hj)
  have h := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (1:ℝ)/(I.card:ℝ)^2)
  rw [← spin_moment] at h
  simp only [sum_const, nsmul_eq_mul, hI] at h
  have hc : (m:ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  rw [show 1 / (m:ℝ)^2 * ((m:ℝ) * ((m:ℝ) * (2*δ))) = 2*δ by field_simp] at h
  linarith only [h]

end Hubbard.GraphPair.Reflect

/-! ## A one-sided spin estimate for arbitrary orbitals

The right orbital may be spread over the entire graph. Only the left
endpoint enters the spin average used by the local reflection theorem.
-/

namespace Hubbard.GraphPair
open Reflect Matrix Finset SpinBasis
open scoped ComplexOrder
variable {L : Graph Δ} {m : ℕ} {U : ℝ} {x z : State L} {P Q : Mat (SpinSet L)}

lemma matrix_field {g : Site L → ℂ} (hg : ∑ j, ‖g j‖^2 ≤ 1) :
    MatContract (∑ j, g j • oneAnn j) := by
  intro W
  obtain ⟨y,rfl⟩ := (transform L).surjective W
  have he : Function.Injective (fun j : Site L => (j,(0:Spin))) :=
    fun _ _ h => congrArg Prod.fst h
  have h₁ := lower_contract he hg y
  have h₂ := upper_contract he hg y
  rw [← transform_ip, ← transform_ip y] at h₁ h₂
  simp only [lower, upper, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    map_smul, up_ann, up_cre] at h₁ h₂
  simp only [conjTranspose_sum, conjTranspose_smul, Finset.sum_mul, smul_mul_assoc]
  exact ⟨h₁,h₂⟩

section OneSided
variable {ι : Type} [Fintype ι]
open scoped Matrix.Norms.L2Operator

lemma ip_adj_self (M : Mat ι) : ip Mᴴ Mᴴ = ip M M := by
  rw [ip, conjTranspose_conjTranspose, trace_mul_comm]; rfl

/-- Hilbert–Schmidt Cauchy–Schwarz for the complex trace. -/
lemma trace_cauchy (A D : Mat ι) :
    ‖(A*D).trace‖^2 ≤ ip A A * ip D D := by
  obtain ⟨a,ha,ha'⟩ := magnetic_phase (A*D).trace
  have he : ip Aᴴ (star a • D) = ‖(A*D).trace‖ := by
    rw [ip, conjTranspose_conjTranspose, Matrix.mul_smul, trace_smul]
    exact ha'
  have hg : ip (star a • D) (star a • D) = ip D D := by
    simp only [ip_self, frobSq_eq_sum, Matrix.smul_apply, norm_smul, norm_star, ha, one_mul]
  simpa only [he, hg, ip_adj_self] using ip_cauchy Aᴴ (star a • D)

/-- Cyclically permute the trace using C = L R†. -/
lemma trace_factors (L R A D : Mat ι) :
    ((L*Rᴴ)ᴴ * A * (L*Rᴴ) * D).trace = ((Lᴴ*A*L) * (Rᴴ*D*R)).trace := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm R]
  simp only [Matrix.mul_assoc]

variable [DecidableEq ι]

lemma frob_mul_bound (D S : Mat ι) : ip (D*S) (D*S) ≤ ‖D‖^2 * ip S S := by
  rw [ip_self, ip_self, frobSq_eq_sum, frobSq_eq_sum, sum_comm,
    sum_comm (f := fun i j => ‖S i j‖^2), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  let v := (EuclideanSpace.equiv ι ℂ).symm (fun i => S i j)
  have h := pow_le_pow_left₀ (norm_nonneg _) (D.l2_opNorm_mulVec v) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
  exact h

lemma matrix_contraction_norm {D : Mat ι} (h : MatContract D) : ‖D‖ ≤ 1 := by
  cases isEmpty_or_nonempty ι with
  | inl he =>
    have hd : D = 0 := by ext i; exact isEmptyElim i
    simp [hd]
  | inr he =>
    let j := Classical.choice he
    let W (v : EuclideanSpace ℂ ι) : Mat ι := Matrix.of fun i k => if k = j then v i else 0
    have hw (v : EuclideanSpace ℂ ι) : ip (W v) (W v) = ‖v‖^2 := by
      rw [ip_self, frobSq_eq_sum, EuclideanSpace.norm_sq_eq]
      apply Finset.sum_congr rfl
      intro i _
      rw [sum_eq_single j]
      · simp [W]
      · intro k _ hkj
        simp [W,hkj]
      · simp
    rw [Matrix.l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    change ‖D.toEuclideanLin v‖ ≤ ‖v‖
    have hm : D * W v = W (D.toEuclideanLin v) := by
      ext i k
      by_cases hk : k = j
      · simp only [W,Matrix.mul_apply,Matrix.of_apply,hk,ite_true]
        rfl
      · simp [W,hk,Matrix.mul_apply]
    have hb := (h (W v)).1
    rw [hm, hw, hw] at hb
    exact le_of_sq_le_sq hb (norm_nonneg _)

/-- Lemma F2 for an arbitrary matrix D. With L = U₁√Σ and R = U₂√Σ,
the two matrices used in Cauchy–Schwarz are L† A L and R† D R.
Here ‖D‖ is the operator norm on Euclidean space. -/
theorem reflect_bound {P Q C : Mat ι}
    (hf : ∃ L R : Mat ι, C = L * Rᴴ ∧ P = L * Lᴴ ∧ Q = R * Rᴴ)
    (hu : ip Q Q = 1) (A D : Mat ι) :
    ‖(Cᴴ * A * C * D).trace‖ ^ 2 ≤ ‖D‖^2 * ip P (A*P*Aᴴ) := by
  obtain ⟨L,R,hc,hp,hq⟩ := hf
  let A' := Lᴴ * A * L
  let D' := Rᴴ * D * R
  have ht : (Cᴴ*A*C*D).trace = (A'*D').trace := by
    rw [hc, trace_factors]
  have ha : ip A' A' = ip P (A*P*Aᴴ) := by
    rw [← ip_adj_self, ip, conjTranspose_conjTranspose, ip, hp,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_factors]
    simp only [A', conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hd : ip D' D' = ip (D*Q) (Q*D) := by
    rw [ip, ip, conjTranspose_mul D Q, hq, ← Matrix.mul_assoc (_ * Dᴴ) (_ * _) D, trace_factors]
    simp only [D', conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h₁ : ip (D*Q) (D*Q) ≤ ‖D‖^2 := by simpa only [hu, mul_one] using frob_mul_bound D Q
  have h₂ : ip (Q*D) (Q*D) ≤ ‖D‖^2 := by
    rw [← ip_adj_self, conjTranspose_mul]
    simpa only [ip_adj_self, hu, mul_one, l2_opNorm_conjTranspose] using frob_mul_bound Dᴴ Qᴴ
  have hb : ip D' D' ≤ ‖D‖^2 := by
    rw [hd]
    apply le_of_sq_le_sq _ (sq_nonneg _)
    rw [sq (‖D‖^2)]
    exact (ip_cauchy _ _).trans (mul_le_mul h₁ h₂ (ip_nonneg _) (sq_nonneg _))
  rw [ht, ← ha, mul_comm]
  exact (trace_cauchy A' D').trans (mul_le_mul_of_nonneg_left hb (ip_nonneg _))

lemma reflect_contract {P Q C : Mat ι}
    (hf : ∃ L R : Mat ι, C = L * Rᴴ ∧ P = L * Lᴴ ∧ Q = R * Rᴴ)
    (hu : ip Q Q = 1) (A D : Mat ι) (hd : MatContract D) :
    ‖(Cᴴ * (A * C * D)).trace‖ ^ 2 ≤ ip P (A*P*Aᴴ) := by
  have hn := pow_le_pow_left₀ (norm_nonneg _) (matrix_contraction_norm hd) 2
  rw [one_pow] at hn
  obtain ⟨L,R,hc,hp,hq⟩ := hf
  have hP : P.PosSemidef := hp.symm ▸ posSemidef_self_mul_conjTranspose L
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact (reflect_bound ⟨L,R,hc,hp,hq⟩ hu A D).trans
    (mul_le_of_le_one_left (tau_nonneg hP hP A) hn)

end OneSided

lemma polar_single (hp : SpinPolar U x z P Q)
    (i : Site L) (f : Family L) (hf : ∑ j, ‖f i j‖^2 ≤ 1) :
    ‖overlap z (pairOp f 0 1 i z)‖^2 ≤ ip P (magAt i P) := by
  let g (j : Site L) := f i j * (checker j:ℂ)
  have hg : ∑ j, ‖g j‖^2 ≤ 1 := by
    simpa only [g, norm_mul, SpinBound.checker_norm, mul_one] using hf
  have he : adjusted (pairOp f 0 1 i z) =
      oneAnn i * adjusted z * (∑ j, g j • oneAnn j) := by
    simp only [pairOp, packet, mul_apply_eq_comp, LinearMap.sum_apply, LinearMap.smul_apply,
      adjusted_smul, adjusted_sum, adjusted_pair, Finset.mul_sum, mul_smul_comm, smul_smul, g]
  rw [← adjusted_overlap, he]
  exact reflect_contract hp.factors hp.hq1 _ _ (matrix_field hg)

def amp (f : Family L) (s t : Spin) (m : ℕ) (i : Site L) (z : State L) : ℂ :=
  overlap z (signalOp f s t m i z)

/-- A down-spin hole carrying the bipartite sign. -/
def hole (i : Site L) : Op L := (checker i:ℂ) • cre (i,1)

def holePair (f : Family L) (i : Site L) : Op L :=
  ∑ j, f i j • (hole j * ann (i,0))

def holeAmp (f : Family L) (m : ℕ) (i : Site L) (z : State L) : ℂ :=
  (m:ℂ)⁻¹ * ∑ k : Fin m, overlap z (holePair f (lineSite i k) z)

lemma adjusted_hole (i j : Site L) (y : State L) :
    adjusted (hole j (ann (i,0) y)) = oneAnn i * adjusted y * (oneAnn j)ᴴ := by
  ext a b
  rw [hole, LinearMap.smul_apply, adjusted_smul, Matrix.smul_apply, adjusted_ann_mul,
    adjusted_eq, rowPhase, diagonal_mul, down_cre, downSign, smul_eq_mul]
  have hs : (checker j:ℂ)^2 = 1 := by exact_mod_cast checker_sq j
  calc
    _ = (checker j:ℂ)^2 * (rowSign a.card * (-1:ℂ)^a.card *
      (transform L (ann (i,0) y) * (oneAnn j)ᴴ) a b) := by ring
    _ = _ := by rw [hs,one_mul]

lemma polar_hole (hp : SpinPolar U x z P Q)
    (i : Site L) (f : Family L) (hf : ∑ j, ‖f i j‖^2 ≤ 1) :
    ‖overlap z (holePair f i z)‖^2 ≤ ip P (magAt i P) := by
  let g (j : Site L) := star (f i j)
  have hg : ∑ j, ‖g j‖^2 ≤ 1 := by
    simpa only [g, norm_star] using hf
  let A := ∑ j, g j • oneAnn j
  have hc : MatContract Aᴴ := by
    intro W
    rw [conjTranspose_conjTranspose]
    exact ⟨(matrix_field hg W).2,(matrix_field hg W).1⟩
  have he : adjusted (holePair f i z) = oneAnn i * adjusted z * Aᴴ := by
    simp only [holePair, LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      adjusted_smul, adjusted_sum, adjusted_hole, A, conjTranspose_sum, conjTranspose_smul,
      g, star_star, Finset.mul_sum, mul_smul_comm]
  rw [← adjusted_overlap, he]
  exact reflect_contract hp.factors hp.hq1 _ _ hc

lemma amp_sum (f : Family L) (s t : Spin) (m : ℕ) (i : Site L) (z : State L) :
    amp f s t m i z = (m:ℂ)⁻¹ * ∑ k : Fin m, overlap z (pairOp f s t (lineSite i k) z) := by
  simp only [amp, signalOp, lineOp, LinearMap.smul_apply, LinearMap.sum_apply, ov_smul, ov_sum]

lemma polar_mean (hp : SpinPolar U x z P Q) (I : Finset (Site L)) (hm : 0 < I.card)
    (a : Site L → ℂ) (ha : ∀ j ∈ I, ‖a j‖^2 ≤ ip P (magAt j P)) :
    ‖(I.card:ℂ)⁻¹ * ∑ j ∈ I, a j‖^4 ≤ ip (setMag I P) (setMag I P) := by
  have hh : ‖(I.card:ℂ)⁻¹ * ∑ j ∈ I, a j‖^2 ≤ ip P (setMag I P) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, setMag_ip]
    refine (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (norm_sum_le I _) (by positivity)) 2).trans ?_
    have hsum := sq_sum_le_card_mul_sum_sq (s:=I) (f:=fun i => ‖a i‖)
    have hc : (I.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans ?_
    rw [sq, mul_assoc, ← mul_assoc (I.card:ℝ)⁻¹ (I.card:ℝ), inv_mul_cancel₀ hc, one_mul]
    exact mul_le_mul_of_nonneg_left (sum_le_sum ha) (by positivity)
  rw [show 4 = 2*2 from rfl, pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) hh 2).trans
    ((ip_cauchy _ _).trans_eq (by rw [hp.hp1, one_mul]))

/-- Appendix F. The orbitals need only satisfy the row bounds at vertices in I. -/
theorem one_sided (Δ : ℕ) (hu : 0 < U) (hm : 0 < m) {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {L : Graph Δ} (x z : State L) (I : Finset (Site L)) (f : Family L),
      I.card = m → (∀ i ∈ I, ∀ j ∈ I, Near (3*(m-1)) i j) →
      L.Bipartite → GroundState U x → overlap z z = 1 → excess U x z ≤ ε →
      (∀ j ∈ I, ∑ k, ‖f j k‖^2 ≤ 1) →
      ‖(I.card:ℂ)⁻¹ * ∑ j ∈ I, overlap z (pairOp f 0 1 j z)‖^4 ≤
        2 * (dotR (setB I z) (setB I z) + δ) ∧
      ‖(I.card:ℂ)⁻¹ * ∑ j ∈ I, overlap z (holePair f j z)‖^4 ≤
        2 * (dotR (setB I z) (setB I z) + δ) := by
  obtain ⟨ε,hε,hM⟩ := spin_moment_uniform Δ hu m hm hd
  refine ⟨ε,hε,?_⟩
  intro L x z I f hI hr he hg hz hx hf
  obtain ⟨P,Q,hp⟩ := spin_polar hu he x hz
  have h := hM x z I P Q hI hr he hg hz hx hp
  have h' : ip (setMag I P) (setMag I P) ≤ 2 * (dotR (setB I z) (setB I z) + δ) := by
    linarith only [h, ip_nonneg (setMag I Q)]
  have hc : 0 < I.card := hI.symm ▸ hm
  exact ⟨(polar_mean hp I hc _ (fun j hj => polar_single hp j f (hf j hj))).trans h',
    (polar_mean hp I hc _ (fun j hj => polar_hole hp j f (hf j hj))).trans h'⟩

/-- The segment needed in Lemma 2 is one of the sets covered by Appendix F. -/
theorem one_sided_uniform (Δ : ℕ) (hu : 0 < U) (hm : 0 < m) {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {L : Graph Δ} (x z : State L) (i : Site L) (f : Family L),
      m ≤ L.n → L.Bipartite → GroundState U x → overlap z z = 1 →
      excess U x z ≤ ε → (∀ j : Fin m, ∑ k, ‖f (lineSite i j) k‖^2 ≤ 1) →
      ‖amp f 0 1 m i z‖^4 ≤ 2 * (dotR (lineB m i z) (lineB m i z) + δ) ∧
      ‖holeAmp f m i z‖^4 ≤ 2 * (dotR (lineB m i z) (lineB m i z) + δ) := by
  obtain ⟨ε,hε,hI⟩ := one_sided Δ hu hm hd
  refine ⟨ε,hε,?_⟩
  intro L x z i f hl he hg hz hx hf
  let g : Fin m → Site L := fun k => lineSite i k
  let I := univ.image g
  have hinj : Function.Injective g := lineSite_inj hl i
  have hcard : I.card = m := (card_image_of_injective univ hinj).trans (by simp)
  have hr : ∀ u ∈ I, ∀ v ∈ I, Near (3*(m-1)) u v := by
    intro u hu v hv
    obtain ⟨k,_,rfl⟩ := mem_image.mp hu
    obtain ⟨l,_,rfl⟩ := mem_image.mp hv
    exact lineSite_close i k l
  have hfI : ∀ j ∈ I, ∑ k, ‖f j k‖^2 ≤ 1 := by
    intro j hj
    obtain ⟨k,_,rfl⟩ := mem_image.mp hj
    exact hf k
  have h := hI x z I f hcard hr he hg hz hx hfI
  rw [amp_sum]
  simp only [setB, hcard, I, sum_image hinj.injOn] at h
  exact h

end Hubbard.GraphPair

namespace Hubbard.GraphPair.Reflect
variable {L : Graph Δ} {m : ℕ}

lemma axis_square (m : ℕ) (i : Site L) (z : State L) :
    ‖overlap z (lineB m i z)‖^2 =
      (dotR z (axis false m i z))^2 + (dotR z (axis true m i z))^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [axis_mean, pow_two]

lemma axis_parallelogram (m : ℕ) (i : Site L) (z : State L) :
    2 * dotR (axis false m i z) (axis false m i z) +
    2 * dotR (axis true m i z) (axis true m i z) =
      dotR (lineB m i z) (lineB m i z) +
      dotR (lineBt m i z) (lineBt m i z) := by
  simp only [axis, ite_true, Bool.false_eq_true, ite_false, LinearMap.smul_apply,
    LinearMap.add_apply, show (2:ℂ)⁻¹ = ((2:ℝ)⁻¹ : ℝ) by norm_num,
    dr_left, dotR_rmul, dr_add_left, dotR_add]
  simp only [dotR, ov_smul, ov_smul_left]
  simp [Complex.mul_re, Complex.mul_im]
  ring

lemma variance_split (m : ℕ) (i : Site L) (z : State L)
    (hz : overlap z z = 1) :
    dotR (lineB m i z) (lineB m i z) - ‖overlap z (lineB m i z)‖^2 ≤
      2 * axisVar (axis false m i) z + 2 * axisVar (axis true m i) z := by
  have h := overlap_bound_pair (length_nonneg z) (length_nonneg (lineBt m i z))
    (length_sq z).symm.le (length_sq _).symm.le
  rw [length_one hz, one_mul, ← lineB_adj, ← ov_flip, norm_star] at h
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [length_sq] at hs
  unfold axisVar
  linarith only [hs, axis_square m i z, axis_parallelogram m i z]

end Hubbard.GraphPair.Reflect
/-! ## Spin fluctuations and changes of frame

We use the total variance of the three spin components. The orthogonal
changes of coordinates preserve the sum of the three squared means and,
by summation over a real orthonormal basis, the sum of second moments.
-/

namespace Hubbard.GraphPair
open Reflect Finset SpinTurn Pseudospin
variable {L : Graph Δ} {m : ℕ} {i : Site L} {x z : State L} {b : ℝ} {R : Op L}

def sx (m : ℕ) (i : Site L) := axis false m i
def sy (m : ℕ) (i : Site L) := axis true m i
def sz (m : ℕ) (i : Site L) := longitudinal m i

def spinsq (m : ℕ) (i : Site L) (w z : State L) : ℝ :=
  dotR w (sx m i z) ^ 2 + dotR w (sy m i z) ^ 2 + dotR w (sz m i z) ^ 2

def totalVariance (m : ℕ) (i : Site L) (z : State L) : ℝ :=
  axisVar (sx m i) z + axisVar (sy m i) z + axisVar (sz m i) z

def Quiet (m : ℕ) (i : Site L) (b : ℝ) (z : State L) : Prop :=
  totalVariance m i z < 3*b

def Centered (m : ℕ) (i : Site L) (z : State L) : Prop :=
  dotR z (sx m i z) = 0 ∧ dotR z (sy m i z) = 0

def IsUnitary (R : Op L) : Prop := ∀ u v, overlap (R u) (R v) = overlap u v

lemma IsUnitary.dot (h : IsUnitary R) (u v : State L) :
    dotR (R u) (R v) = dotR u v := congrArg Complex.re (h u v)

lemma IsUnitary.onto (h : IsUnitary R) : Function.Surjective R := by
  apply LinearMap.surjective_of_injective
  intro u v huv
  by_contra hn
  have hh := dotR_pos (sub_ne_zero.mpr hn)
  rw [← h.dot, map_sub, huv, sub_self] at hh
  simp [dotR, overlap] at hh

lemma var_nonneg (hz : overlap z z = 1) (A : Op L) : 0 ≤ axisVar A z := by
  let y := A z - ((dotR z (A z) : ℝ):ℂ) • z
  have hy : dotR y y = axisVar A z := by
    simp only [y, dr_sub, dotR_comm (A z - _) _, dr_sub, dotR_rmul, dr_left, normalized_dot hz,
      axisVar, dotR_comm (A z) z]
    ring
  exact hy ▸ dot_nonneg y

lemma quiet_of_small (h : ∀ j, axisVar (component j m i) z < b) : Quiet m i b z := by
  have hx : axisVar (sx m i) z < b := h (some false)
  have hy : axisVar (sy m i) z < b := h (some true)
  have hv : axisVar (sz m i) z < b := h none
  unfold Quiet totalVariance
  linarith only [hx,hy,hv]

lemma Quiet.transverse (hq : Quiet m i b z) (hc : Centered m i z) (hz : overlap z z = 1) :
    dotR (lineB m i z) (lineB m i z) < 12*b := by
  unfold Quiet totalVariance at hq
  have hx : axisVar (sx m i) z < 3*b := by
    linarith only [hq, var_nonneg hz (sy m i), var_nonneg hz (sz m i)]
  have hy : axisVar (sy m i) z < 3*b := by
    linarith only [hq, var_nonneg hz (sx m i), var_nonneg hz (sz m i)]
  have h := variance_split m i z hz
  rw [axis_square] at h
  change _ - (dotR z (sx m i z) ^ 2 + dotR z (sy m i z) ^ 2) ≤
    2 * axisVar (sx m i) z + 2 * axisVar (sy m i) z at h
  rw [hc.1,hc.2] at h
  linarith only [h,hx,hy]

def basisVector (s : Finset (Mode L)) : State L := fun t => if s = t then 1 else 0

lemma parseval (u : State L) :
    dotR u u = ∑ s, (dotR (basisVector s) u ^ 2 +
      dotR (Complex.I • basisVector s) u ^ 2) := by
  rw [dotR_eq_sum]
  apply Fintype.sum_congr
  intro s
  have he : overlap (basisVector s) u = u s := by
    simp [overlap,basisVector,ite_mul]
  simp only [dotR,ov_smul_left,he,Complex.star_def,Complex.conj_I]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re,pow_two]

/-- Orthogonal covariance of matrix elements implies invariance of the sum
of the variances, including for a nonzero mean spin. -/
theorem totalVariance_rotate (hr : IsUnitary R)
    (h : ∀ w, spinsq m i (R w) (R z) = spinsq m i w z) :
    totalVariance m i (R z) = totalVariance m i z := by
  obtain ⟨u,hu⟩ := hr.onto (sx m i (R z))
  obtain ⟨v,hv⟩ := hr.onto (sy m i (R z))
  obtain ⟨w,hw⟩ := hr.onto (sz m i (R z))
  have hs (y : State L) : dotR y u ^ 2 + dotR y v ^ 2 + dotR y w ^ 2 = spinsq m i y z := by
    rw [← h y]
    unfold spinsq
    rw [←hu,←hv,←hw,hr.dot,hr.dot,hr.dot]
  have hsum : dotR u u + dotR v v + dotR w w =
      dotR (sx m i z) (sx m i z) + dotR (sy m i z) (sy m i z) + dotR (sz m i z) (sz m i z) := by
    rw [parseval u, parseval v, parseval w, parseval (sx m i z),
      parseval (sy m i z), parseval (sz m i z)]
    simp only [← sum_add_distrib]
    apply Fintype.sum_congr
    intro s
    have h₁ := hs (basisVector s)
    have h₂ := hs (Complex.I • basisVector s)
    unfold spinsq at h₁ h₂
    linarith only [h₁,h₂]
  have hmean := h z
  unfold spinsq at hmean
  unfold totalVariance axisVar
  rw [←hu,←hv,←hw,hr.dot,hr.dot,hr.dot,hr.dot,hr.dot,hr.dot]
  rw [←hu,←hv,←hw,hr.dot,hr.dot,hr.dot] at hmean
  linarith only [hsum,hmean]

def Phases (R : Op L) (m : ℕ) (i : Site L) (t : ℂ) : Prop :=
  ∀ (k : Fin m) (y : State L),
    ann (lineSite i k,0) (R y) = R (ann (lineSite i k,0) y) ∧
    ann (lineSite i k,1) (R y) = t • R (ann (lineSite i k,1) y)

end Hubbard.GraphPair
