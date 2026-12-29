module
public import NoGo.DressedPairs
public import NoGo.Matching
@[expose] public section

/-!
# Epsilon-pairing contractions and uniform `Synth` synthesis of spin-invariant words

Given any spin-invariant coefficient tensor `c : Spins (2*p) → ℂ`, `Matching.bound_match`
expands it with uniformly bounded coordinates in `matched π`. Using the CAR identity
`psi_anticomm`, swapping two adjacent `psi` factors produces a sign flip plus a
contraction of `matched π` with `eps`, which is again a single `matched π'` of degree
`2*(p-1)` with scalar factor of norm at most `2`. By induction on `p`, every contracted
word and hence every uniformly bounded spin-invariant `psi` word belongs to `Bundle.Synth`.
-/

noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset Equiv
variable {Δ r p : ℕ} {G : Graph Δ}

/-! ## Pair-charge arithmetic -/

def halfExcess {p : ℕ} (e : Fin (2 * p) → Bool) : ℤ :=
  (∑ k : Fin (2 * p), weight (e k)) / 2

lemma fin_one_val {p : ℕ} : (1 : Fin (2 * (p + 1))).val = 1 :=
  Nat.mod_eq_of_lt (show (1 : ℕ) < 2 * (p + 1) by omega)

lemma fin_one_ne_zero {p : ℕ} : (1 : Fin (2 * (p + 1))) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  rw [fin_one_val, Fin.val_zero] at hv
  exact Nat.one_ne_zero hv

lemma sum_fin_two_succ {p : ℕ} {β : Type} [AddCommMonoid β] (f : Fin (2 * (p + 1)) → β) :
    (∑ k : Fin (2 * (p + 1)), f k) = f 0 + f 1 + ∑ k : Fin (2 * p), f k.succ.succ := by
  change (∑ k : Fin (2 * p + 1 + 1), f k) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
  have h1 : (Fin.succ (0 : Fin (2 * p + 1)) : Fin (2 * (p + 1))) = 1 :=
    Fin.ext (by rw [fin_one_val]; rfl)
  rw [h1]

lemma sum_weight_even {p : ℕ} (e : Fin (2 * p) → Bool) :
    ∃ z : ℤ, (∑ k : Fin (2 * p), weight (e k)) = 2 * z := by
  induction p with
  | zero => exact ⟨0, by simp⟩
  | succ p ih =>
    obtain ⟨z, hz⟩ := ih (fun k : Fin (2 * p) => e k.succ.succ)
    refine ⟨pairWeight (e 0) (e 1) + z, ?_⟩
    rw [sum_fin_two_succ, hz, ← two_mul_pairWeight]
    ring

lemma two_mul_halfExcess {p : ℕ} (e : Fin (2 * p) → Bool) :
    2 * halfExcess e = ∑ k : Fin (2 * p), weight (e k) := by
  obtain ⟨z, hz⟩ := sum_weight_even e
  rw [halfExcess, hz, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]

lemma halfExcess_perm {p : ℕ} (e : Fin (2 * p) → Bool) (π : Perm (Fin (2 * p))) :
    halfExcess (e ∘ π) = halfExcess e := by
  unfold halfExcess
  congr 1
  exact Equiv.sum_comp π (fun k => weight (e k))

lemma halfExcess_succ {p : ℕ} (e : Fin (2 * (p + 1)) → Bool) :
    halfExcess e = pairWeight (e 0) (e 1) + halfExcess (fun k : Fin (2 * p) => e k.succ.succ) := by
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  rw [mul_add, two_mul_halfExcess, two_mul_pairWeight, two_mul_halfExcess, sum_fin_two_succ]

/-! ## Deleting and inserting two adjacent positions -/

def dropTwo {p : ℕ} (k : Fin (2 * p + 1)) (j : Fin (2 * p)) : Fin (2 * (p + 1)) :=
  if j.val < k.val then ⟨j.val, by omega⟩ else ⟨j.val + 2, by omega⟩

lemma dropTwo_injective {p : ℕ} (k : Fin (2 * p + 1)) : Function.Injective (dropTwo k) := by
  intro a b h
  unfold dropTwo at h
  split_ifs at h with ha hb hb <;>
    exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

lemma dropTwo_ne_castSucc {p : ℕ} (k : Fin (2 * p + 1)) (j : Fin (2 * p)) :
    dropTwo k j ≠ k.castSucc := by
  intro h
  have hv := congrArg Fin.val h
  unfold dropTwo at hv
  split_ifs at hv <;> simp at hv <;> omega

lemma dropTwo_ne_succ {p : ℕ} (k : Fin (2 * p + 1)) (j : Fin (2 * p)) :
    dropTwo k j ≠ k.succ := by
  intro h
  have hv := congrArg Fin.val h
  unfold dropTwo at hv
  split_ifs at hv <;> simp at hv <;> omega

def moveFrontFun {p : ℕ} (k : Fin (2 * p + 1)) (a : Fin (2 * (p + 1))) : Fin (2 * (p + 1)) :=
  if h0 : a.val = 0 then k.castSucc
  else if h1 : a.val = 1 then k.succ
  else dropTwo k ⟨a.val - 2, by omega⟩

/-- Permutation moving `(0, 1)` to `(k.castSucc, k.succ)` and `j.succ.succ` to `dropTwo k j`. -/
def moveFront {p : ℕ} (k : Fin (2 * p + 1)) : PairPerm (p + 1) :=
  Equiv.ofBijective (moveFrontFun k) (by
    have hinj : Function.Injective (moveFrontFun k) := by
      intro a b h
      unfold moveFrontFun at h
      split_ifs at h with ha0 hb0 hb1 ha1 hb0' hb1' hb0'' hb1''
      · exact Fin.ext (by omega)
      · exact absurd (congrArg Fin.val h) (by simp)
      · exact absurd h.symm (dropTwo_ne_castSucc k _)
      · exact absurd (congrArg Fin.val h) (by simp)
      · exact Fin.ext (by omega)
      · exact absurd h.symm (dropTwo_ne_succ k _)
      · exact absurd h (dropTwo_ne_castSucc k _)
      · exact absurd h (dropTwo_ne_succ k _)
      · have heq := congrArg Fin.val (dropTwo_injective k h)
        dsimp at heq
        exact Fin.ext (by omega)
    exact ⟨hinj, Finite.surjective_of_injective hinj⟩)

lemma moveFront_zero {p : ℕ} (k : Fin (2 * p + 1)) : moveFront k 0 = k.castSucc := by
  change moveFrontFun k 0 = k.castSucc
  simp [moveFrontFun]

lemma moveFront_one {p : ℕ} (k : Fin (2 * p + 1)) : moveFront k 1 = k.succ := by
  change moveFrontFun k 1 = k.succ
  unfold moveFrontFun
  rw [dif_neg (by rw [fin_one_val]; decide), dif_pos fin_one_val]

lemma moveFront_succ_succ {p : ℕ} (k : Fin (2 * p + 1)) (j : Fin (2 * p)) :
    moveFront k j.succ.succ = dropTwo k j := by
  change moveFrontFun k j.succ.succ = dropTwo k j
  simp only [moveFrontFun, Fin.val_succ]
  have h0 : ¬ (j.val + 1 + 1 = 0) := by omega
  have h1 : ¬ (j.val + 1 + 1 = 1) := by omega
  rw [dif_neg h0, dif_neg h1]
  congr 1

def insertTwo {p : ℕ} (k : Fin (2 * p + 1)) (s t : Spin) (j : Spins (2 * p)) :
    Spins (2 * (p + 1)) :=
  frontSpins s t j ∘ (moveFront k).symm

lemma insertTwo_comp_moveFront {p : ℕ} (k : Fin (2 * p + 1)) (s t : Spin) (j : Spins (2 * p)) :
    insertTwo k s t j ∘ moveFront k = frontSpins s t j := by
  funext a; simp [insertTwo]

lemma insertTwo_castSucc {p : ℕ} (k : Fin (2 * p + 1)) (s t : Spin) (j : Spins (2 * p)) :
    insertTwo k s t j k.castSucc = s := by
  have h := congrFun (insertTwo_comp_moveFront k s t j) 0
  simpa [moveFront_zero, frontSpins] using h

lemma insertTwo_succ {p : ℕ} (k : Fin (2 * p + 1)) (s t : Spin) (j : Spins (2 * p)) :
    insertTwo k s t j k.succ = t := by
  have h := congrFun (insertTwo_comp_moveFront k s t j) 1
  simpa [moveFront_one, frontSpins] using h

lemma insertTwo_dropTwo {p : ℕ} (k : Fin (2 * p + 1)) (s t : Spin) (j : Spins (2 * p))
    (m : Fin (2 * p)) : insertTwo k s t j (dropTwo k m) = j m := by
  have h := congrFun (insertTwo_comp_moveFront k s t j) m.succ.succ
  simpa [moveFront_succ_succ, frontSpins] using h

lemma sum_spins_insertTwo {p : ℕ} {β : Type} [AddCommMonoid β] (k : Fin (2 * p + 1))
    (f : Spins (2 * (p + 1)) → β) :
    (∑ i, f i) = ∑ s : Spin, ∑ t : Spin, ∑ j : Spins (2 * p), f (insertTwo k s t j) := by
  rw [← Equiv.sum_comp (permSpin (moveFront k).symm)]
  exact split_spins (n := 2 * p) (fun i => f (i ∘ (moveFront k).symm))

lemma halfExcess_dropTwo {p : ℕ} {e : Fin (2 * (p + 1)) → Bool} {k : Fin (2 * p + 1)}
    (hne : e k.castSucc ≠ e k.succ) :
    halfExcess (e ∘ dropTwo k) = halfExcess e := by
  have h1 : halfExcess (e ∘ moveFront k) = halfExcess e := halfExcess_perm e (moveFront k)
  rw [← h1, halfExcess_succ]
  have hp : pairWeight ((e ∘ moveFront k) 0) ((e ∘ moveFront k) 1) = 0 := by
    simp only [Function.comp_apply, moveFront_zero, moveFront_one, pairWeight]
    rw [ite_eq_right hne]
  rw [hp, zero_add]
  congr 1

/-! ## Combinatorial contraction of `matched π` with `eps` -/

def pair0 {p : ℕ} (m : Fin p) : Fin (2 * p) := ⟨2 * m.val, by omega⟩
def pair1 {p : ℕ} (m : Fin p) : Fin (2 * p) := ⟨2 * m.val + 1, by omega⟩

lemma matched_eq_prod {p : ℕ} (π : PairPerm p) (i : Spins (2 * p)) :
    matched π i = ∏ m : Fin p, eps (i (π (pair0 m))) (i (π (pair1 m))) := by
  induction p with
  | zero => simp [matched, matching]
  | succ p ih =>
    rw [matched, matching, Fin.prod_univ_succ]
    have h0 : pair0 (0 : Fin (p + 1)) = 0 := Fin.ext rfl
    have h1 : pair1 (0 : Fin (p + 1)) = 1 := Fin.ext (by rw [fin_one_val]; rfl)
    rw [h0, h1]
    congr 1
    have hsub : matching p (fun k : Fin (2 * p) => i (π k.succ.succ)) =
        ∏ m : Fin p, eps (i (π (pair0 m).succ.succ)) (i (π (pair1 m).succ.succ)) := by
      simpa [matched] using ih (Equiv.refl (Fin (2 * p))) (fun k : Fin (2 * p) => i (π k.succ.succ))
    change matching p (fun k : Fin (2 * p) => i (π k.succ.succ)) = _
    rw [hsub]
    refine prod_congr rfl fun m _ => ?_
    have hp0 : (pair0 m).succ.succ = pair0 m.succ := Fin.ext (by
      change 2 * m.val + 1 + 1 = 2 * (m.val + 1); omega)
    have hp1 : (pair1 m).succ.succ = pair1 m.succ := Fin.ext (by
      change (2 * m.val + 1) + 1 + 1 = 2 * (m.val + 1) + 1; omega)
    simp only [hp0, hp1]

lemma eps_swap (a b : Spin) : eps b a = -eps a b := by
  fin_cases a <;> fin_cases b <;> norm_num [eps]

lemma sum_eps_mul_eps_left (x t : Spin) :
    (∑ s : Spin, eps s x * eps s t) = if t = x then 1 else 0 := by
  fin_cases x <;> fin_cases t <;> norm_num [Fin.sum_univ_two, eps]

lemma sum_eps_sq : (∑ s : Spin, ∑ t : Spin, eps s t * eps s t) = (2 : ℂ) := by
  norm_num [Fin.sum_univ_two, eps]

def swapPairFun {p : ℕ} (m₀ : Fin (p + 1)) (a : Fin (2 * (p + 1))) : Fin (2 * (p + 1)) :=
  if a.val / 2 = 0 then ⟨2 * m₀.val + a.val % 2, by omega⟩
  else if a.val / 2 = m₀.val then ⟨a.val % 2, by omega⟩
  else a

/-- Reorder the pairs of `π` (and possibly flip one pair) so that `0` sits at position `0`,
changing `matched π` by at most a sign `±1`. -/
lemma matched_put_zero_first {p : ℕ} (π : PairPerm (p + 1)) :
    ∃ (sgn : ℂ) (μ : PairPerm (p + 1)), (sgn = 1 ∨ sgn = -1) ∧ μ 0 = 0 ∧
      ∀ i : Spins (2 * (p + 1)), matched π i = sgn * matched μ i := by
  let u := π.symm 0
  let m₀ : Fin (p + 1) := ⟨u.val / 2, by omega⟩
  have hinv : Function.Involutive (swapPairFun m₀) := by
    intro a
    unfold swapPairFun
    by_cases h1 : a.val / 2 = 0
    · rw [if_pos h1]
      by_cases hm : m₀.val = 0
      · rw [if_pos (by dsimp; omega)]
        exact Fin.ext (by dsimp; omega)
      · rw [if_neg (by dsimp; omega), if_pos (by dsimp; omega)]
        exact Fin.ext (by dsimp; omega)
    · rw [if_neg h1]
      by_cases h2 : a.val / 2 = m₀.val
      · rw [if_pos h2, if_pos (by dsimp; omega)]
        exact Fin.ext (by dsimp; omega)
      · rw [if_neg h2, if_neg h1, if_neg h2]
  let swapPair : PairPerm (p + 1) := Equiv.ofBijective (swapPairFun m₀) hinv.bijective
  let π₁ : PairPerm (p + 1) := π * swapPair
  have hmatch1 (i : Spins (2 * (p + 1))) : matched π i = matched π₁ i := by
    rw [matched_eq_prod, matched_eq_prod]
    symm
    refine Fintype.prod_equiv (Equiv.swap (0 : Fin (p + 1)) m₀) _ _ fun m => ?_
    have h0 : swapPair (pair0 m) = pair0 (Equiv.swap (0 : Fin (p + 1)) m₀ m) := by
      apply Fin.ext
      change (swapPairFun m₀ (pair0 m)).val = 2 * (Equiv.swap (0 : Fin (p + 1)) m₀ m).val
      unfold swapPairFun pair0
      by_cases h1 : m = 0
      · subst h1; simp
      · by_cases h2 : m = m₀
        · subst h2
          have hne : m₀.val ≠ 0 := fun h => h1 (Fin.ext h)
          have hd : (2 * m₀.val) / 2 = m₀.val := by omega
          simp [hd, hne]
        · have hne1 : m.val ≠ 0 := fun h => h1 (Fin.ext h)
          have hne2 : m.val ≠ m₀.val := fun h => h2 (Fin.ext h)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          have hd : (2 * m.val) / 2 = m.val := by omega
          simp [hd, hne1, hne2]
    have h1 : swapPair (pair1 m) = pair1 (Equiv.swap (0 : Fin (p + 1)) m₀ m) := by
      apply Fin.ext
      change (swapPairFun m₀ (pair1 m)).val = 2 * (Equiv.swap (0 : Fin (p + 1)) m₀ m).val + 1
      unfold swapPairFun pair1
      by_cases h1 : m = 0
      · subst h1; simp
      · by_cases h2 : m = m₀
        · subst h2
          have hne : m₀.val ≠ 0 := fun h => h1 (Fin.ext h)
          have hd : (2 * m₀.val + 1) / 2 = m₀.val := by omega
          have hm1 : (1 : ℕ) % (2 * (p + 1)) = 1 := Nat.mod_eq_of_lt (by omega)
          simp [hd, hne, hm1]
        · have hne1 : m.val ≠ 0 := fun h => h1 (Fin.ext h)
          have hne2 : m.val ≠ m₀.val := fun h => h2 (Fin.ext h)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          have hd : (2 * m.val + 1) / 2 = m.val := by omega
          simp [hd, hne1, hne2]
    simp only [π₁, Perm.mul_apply, h0, h1]
  by_cases hpar : u.val % 2 = 0
  · refine ⟨1, π₁, Or.inl rfl, ?_, fun i => by rw [one_mul, hmatch1]⟩
    have hs0 : swapPair 0 = u := Fin.ext (by
      change (swapPairFun m₀ 0).val = u.val
      unfold swapPairFun
      simp only [Fin.val_zero, Nat.zero_div, ite_true, Nat.zero_mod, add_zero]
      change 2 * (u.val / 2) = u.val
      omega)
    simp [π₁, hs0, u]
  · refine ⟨-1, π₁ * Equiv.swap 0 1, Or.inr rfl, ?_, fun i => ?_⟩
    · have hs1 : swapPair 1 = u := Fin.ext (by
        change (swapPairFun m₀ 1).val = u.val
        unfold swapPairFun
        simp only [fin_one_val]
        change (2 * (u.val / 2) + 1) = u.val
        omega)
      simp [π₁, hs1, u]
    · rw [hmatch1, matched, matched, matching, matching]
      simp only [Function.comp_apply, Perm.mul_apply, swap_apply_left, swap_apply_right,
        eps_swap (i (π₁ 1)) (i (π₁ 0))]
      have htail : (fun k : Fin (2 * p) => i (π₁ (Equiv.swap 0 1 k.succ.succ))) =
          (fun k : Fin (2 * p) => i (π₁ k.succ.succ)) := by
        funext k
        have hk0 : k.succ.succ ≠ 0 := Fin.succ_ne_zero _
        have hk1 : k.succ.succ ≠ 1 := by
          intro h; exact Fin.succ_ne_zero k (Fin.succ_injective _ h)
        rw [swap_apply_of_ne_of_ne hk0 hk1]
      rw [htail]
      ring

/-- Contracting the first two spin legs `(0, 1)` of `matched π` against `eps` yields a single
lower-degree pairing `matched π'` with scalar factor of norm at most `2`. -/
lemma matched_contract_front {p : ℕ} (π : PairPerm (p + 1)) :
    ∃ (c : ℂ) (π' : PairPerm p), ‖c‖ ≤ 2 ∧
      ∀ j : Spins (2 * p),
        (∑ s : Spin, ∑ t : Spin, matched π (frontSpins s t j) * eps s t) = c * matched π' j := by
  obtain ⟨sgn, μ, hsgn, hμ0, hmatch⟩ := matched_put_zero_first π
  have hsgn_norm : ‖sgn‖ = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hμ1_ne0 : μ 1 ≠ 0 := fun h => fin_one_ne_zero (μ.injective (h.trans hμ0.symm))
  by_cases hμ1 : μ 1 = 1
  · -- Case A: 0 and 1 are paired together in μ
    have hge2 (m : Fin (2 * p)) : 2 ≤ (μ m.succ.succ).val := by
      have hn0 : μ m.succ.succ ≠ 0 := fun h =>
        Fin.succ_ne_zero _ (μ.injective (h.trans hμ0.symm))
      have hn1 : μ m.succ.succ ≠ 1 := fun h =>
        Fin.succ_ne_zero m (Fin.succ_injective _ (μ.injective (h.trans hμ1.symm)))
      have hv0 : (μ m.succ.succ).val ≠ 0 := fun h => hn0 (Fin.ext h)
      have hv1 : (μ m.succ.succ).val ≠ 1 := fun h =>
        hn1 (Fin.ext (by rw [h, fin_one_val]))
      omega
    let π' : PairPerm p := Equiv.ofBijective
      (fun m : Fin (2 * p) => ⟨(μ m.succ.succ).val - 2, by have := hge2 m; omega⟩)
      (by
        have hinj : Function.Injective
            (fun m : Fin (2 * p) => (⟨(μ m.succ.succ).val - 2, by have := hge2 m; omega⟩ : Fin (2 * p))) := by
          intro a b hab
          have hv := congrArg Fin.val hab; dsimp at hv
          have ha := hge2 a; have hb := hge2 b
          exact Fin.succ_injective _ (Fin.succ_injective _ (μ.injective (Fin.ext (by omega))))
        exact ⟨hinj, Finite.surjective_of_injective hinj⟩)
    refine ⟨sgn * 2, π', ?_, fun j => ?_⟩
    · rw [norm_mul, hsgn_norm, one_mul]; norm_num
    · have hterm (s t : Spin) :
          matched π (frontSpins s t j) * eps s t =
            sgn * (eps s t * eps s t) * matched π' j := by
        rw [hmatch, matched, matching]
        have h0' : frontSpins s t j (μ 0) = s := by simp [hμ0, frontSpins]
        have h1' : frontSpins s t j (μ 1) = t := by simp [hμ1, frontSpins]
        have htail : (fun k : Fin (2 * p) => frontSpins s t j (μ k.succ.succ)) = j ∘ π' := by
          funext k
          have hk := hge2 k
          have heq : μ k.succ.succ = (π' k).succ.succ := Fin.ext (by
            change (μ k.succ.succ).val = ((μ k.succ.succ).val - 2) + 1 + 1; omega)
          rw [heq]; rfl
        simp only [Function.comp_apply, h0', h1']
        rw [htail]
        change sgn * (eps s t * matched π' j) * eps s t = _
        ring
      simp only [hterm, ← Finset.sum_mul, ← Finset.mul_sum, sum_eps_sq]
  · -- Case B: 0 is paired with some u.succ.succ, and 1 sits in the tail
    have hge1 : 2 ≤ (μ 1).val := by
      have hv0 : (μ 1).val ≠ 0 := fun h => hμ1_ne0 (Fin.ext h)
      have hv1 : (μ 1).val ≠ 1 := fun h => hμ1 (Fin.ext (by rw [h, fin_one_val]))
      omega
    let u : Fin (2 * p) := ⟨(μ 1).val - 2, by omega⟩
    have hu : μ 1 = u.succ.succ := Fin.ext (by change (μ 1).val = ((μ 1).val - 2) + 1 + 1; omega)
    have htail_ne0 (m : Fin (2 * p)) : μ m.succ.succ ≠ 0 := fun h =>
      Fin.succ_ne_zero _ (μ.injective (h.trans hμ0.symm))
    let f : Fin (2 * p) → Fin (2 * p) := fun m =>
      if μ m.succ.succ = 1 then u else ⟨(μ m.succ.succ).val - 2, by
        have h0 : (μ m.succ.succ).val ≠ 0 := fun h => htail_ne0 m (Fin.ext h)
        omega⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      unfold f at hab
      split_ifs at hab with ha hb hb
      · exact Fin.succ_injective _ (Fin.succ_injective _ (μ.injective (ha.trans hb.symm)))
      · exfalso
        have hv := congrArg Fin.val hab; dsimp [u] at hv
        have hb0 : (μ b.succ.succ).val ≠ 0 := fun h => htail_ne0 b (Fin.ext h)
        have hb1 : (μ b.succ.succ).val ≠ 1 := fun h => hb (Fin.ext (by rw [h, fin_one_val]))
        have hcontra := μ.injective (Fin.ext (by omega) : μ 1 = μ b.succ.succ)
        exact Fin.succ_ne_zero b (Fin.succ_injective _ hcontra.symm)
      · exfalso
        have hv := congrArg Fin.val hab; dsimp [u] at hv
        have ha0 : (μ a.succ.succ).val ≠ 0 := fun h => htail_ne0 a (Fin.ext h)
        have ha1 : (μ a.succ.succ).val ≠ 1 := fun h => ha (Fin.ext (by rw [h, fin_one_val]))
        have hcontra := μ.injective (Fin.ext (by omega) : μ a.succ.succ = μ 1)
        exact Fin.succ_ne_zero a (Fin.succ_injective _ hcontra)
      · have hv := congrArg Fin.val hab; dsimp at hv
        have ha0 : (μ a.succ.succ).val ≠ 0 := fun h => htail_ne0 a (Fin.ext h)
        have ha1 : (μ a.succ.succ).val ≠ 1 := fun h => ha (Fin.ext (by rw [h, fin_one_val]))
        have hb0 : (μ b.succ.succ).val ≠ 0 := fun h => htail_ne0 b (Fin.ext h)
        have hb1 : (μ b.succ.succ).val ≠ 1 := fun h => hb (Fin.ext (by rw [h, fin_one_val]))
        exact Fin.succ_injective _ (Fin.succ_injective _ (μ.injective (Fin.ext (by omega))))
    let π' : PairPerm p := Equiv.ofBijective f ⟨hf_inj, Finite.surjective_of_injective hf_inj⟩
    refine ⟨sgn, π', by rw [hsgn_norm]; norm_num, fun j => ?_⟩
    have hfront_tail (s t : Spin) (m : Fin (2 * p)) :
        frontSpins s t j (μ m.succ.succ) =
          if μ m.succ.succ = 1 then t else j (π' m) := by
      by_cases hm1 : μ m.succ.succ = 1
      · simp [hm1, frontSpins]
      · have h0 : (μ m.succ.succ).val ≠ 0 := fun h => htail_ne0 m (Fin.ext h)
        have h1 : (μ m.succ.succ).val ≠ 1 := fun h => hm1 (Fin.ext (by rw [h, fin_one_val]))
        have hπ : π' m = ⟨(μ m.succ.succ).val - 2, by omega⟩ := by
          change f m = _; simp [f, hm1]
        have heq : μ m.succ.succ = (π' m).succ.succ := Fin.ext (by
          rw [hπ]; change (μ m.succ.succ).val = ((μ m.succ.succ).val - 2) + 1 + 1; omega)
        rw [ite_eq_right hm1, heq]
        rfl
    let F : Spin → ℂ := fun t => matching p (fun m => if μ m.succ.succ = 1 then t else j (π' m))
    have hFu : F (j u) = matched π' j := by
      unfold F matched
      congr 1
      funext m
      by_cases hm1 : μ m.succ.succ = 1
      · have hπ : π' m = u := by change f m = u; simp [f, hm1]
        simp [hm1, hπ]
      · simp [hm1]
    have hterm (s t : Spin) :
        matched π (frontSpins s t j) * eps s t = sgn * (eps s (j u) * eps s t) * F t := by
      rw [hmatch, matched, matching]
      have h0 : frontSpins s t j (μ 0) = s := by simp [hμ0, frontSpins]
      have h1 : frontSpins s t j (μ 1) = j u := by simp [hu, frontSpins]
      simp only [Function.comp_apply, h0, h1, hfront_tail]
      change sgn * (eps s (j u) * F t) * eps s t = _
      ring
    simp only [hterm]
    rw [sum_comm]
    have hinner (t : Spin) :
        (∑ s : Spin, sgn * (eps s (j u) * eps s t) * F t) =
          sgn * ((if t = j u then (1 : ℂ) else 0) * F t) := by
      calc (∑ s : Spin, sgn * (eps s (j u) * eps s t) * F t)
          = (∑ s : Spin, sgn * (eps s (j u) * eps s t)) * F t := (Finset.sum_mul ..).symm
        _ = (sgn * ∑ s : Spin, eps s (j u) * eps s t) * F t := by rw [Finset.mul_sum]
        _ = sgn * ((if t = j u then (1 : ℂ) else 0) * F t) := by
              rw [sum_eps_mul_eps_left, mul_assoc]
    simp only [hinner, ← Finset.mul_sum, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
      ite_true, hFu]

lemma matched_contract_adj {p : ℕ} (π : PairPerm (p + 1)) (k : Fin (2 * p + 1)) :
    ∃ (c : ℂ) (π' : PairPerm p), ‖c‖ ≤ 2 ∧
      ∀ j : Spins (2 * p),
        (∑ s : Spin, ∑ t : Spin, matched π (insertTwo k s t j) * eps s t) = c * matched π' j := by
  obtain ⟨c, π', hc, h⟩ := matched_contract_front ((moveFront k).symm * π)
  refine ⟨c, π', hc, fun j => ?_⟩
  have heq (s t : Spin) : matched π (insertTwo k s t j) =
      matched ((moveFront k).symm * π) (frontSpins s t j) := rfl
  simp only [heq]
  exact h j

/-! ## `psi` words, adjacent CAR swaps, and `Bundle.Synth` membership -/

def psiWord {n : ℕ} (e : Fin n → Bool) (y : Fin n → Site G) (i : Spins n) : Op G :=
  (List.ofFn (fun k : Fin n => psi (e k) (y k) (i k))).prod

def contracted {p : ℕ} (e : Fin (2 * p) → Bool) (y : Fin (2 * p) → Site G)
    (π : PairPerm p) : Op G :=
  ∑ i : Spins (2 * p), matched π i • psiWord e y i

lemma list_ofFn_split_adj {R : Type} [Monoid R] {n : ℕ} (k : Fin (n + 1))
    (f : Fin (n + 2) → R) :
    (List.ofFn f).prod =
      (List.ofFn (fun a : Fin k.val => f ⟨a.val, by omega⟩)).prod *
      (f k.castSucc * f k.succ) *
      (List.ofFn (fun a : Fin (n - k.val) => f ⟨k.val + 2 + a.val, by omega⟩)).prod := by
  have h1 : List.ofFn f =
      List.ofFn (fun a : Fin k.val => f ⟨a.val, by omega⟩) ++
      [f k.castSucc, f k.succ] ++
      List.ofFn (fun a : Fin (n - k.val) => f ⟨k.val + 2 + a.val, by omega⟩) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, List.getElem_append, List.length_append, List.length_ofFn,
        List.length_cons, List.length_nil]
      by_cases hlt : i < k.val
      · simp [hlt, show i < k.val + 2 by omega]
      · by_cases hlt2 : i < k.val + 2
        · have hsub : i - k.val = 0 ∨ i - k.val = 1 := by omega
          rcases hsub with h0 | h1'
          · simp only [hlt, hlt2, ↓reduceDIte, h0, List.getElem_cons_zero]
            exact congrArg f (Fin.ext (by simp; omega))
          · simp only [hlt, hlt2, ↓reduceDIte, h1', List.getElem_cons_succ, List.getElem_cons_zero]
            exact congrArg f (Fin.ext (by simp; omega))
        · simp only [hlt2, ↓reduceDIte]
          exact congrArg f (Fin.ext (by dsimp; omega))
  rw [h1, List.prod_append, List.prod_append, List.prod_cons, List.prod_singleton]

lemma list_ofFn_dropTwo {R : Type} [Monoid R] {p : ℕ} (k : Fin (2 * p + 1))
    (f : Fin (2 * (p + 1)) → R) :
    (List.ofFn (fun j : Fin (2 * p) => f (dropTwo k j))).prod =
      (List.ofFn (fun a : Fin k.val => f ⟨a.val, by omega⟩)).prod *
      (List.ofFn (fun a : Fin (2 * p - k.val) => f ⟨k.val + 2 + a.val, by omega⟩)).prod := by
  have h1 : List.ofFn (fun j : Fin (2 * p) => f (dropTwo k j)) =
      List.ofFn (fun a : Fin k.val => f ⟨a.val, by omega⟩) ++
      List.ofFn (fun a : Fin (2 * p - k.val) => f ⟨k.val + 2 + a.val, by omega⟩) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, dropTwo]
      by_cases hlt : i < k.val
      · simp [hlt]
      · simp only [hlt, ↓reduceDIte, ite_false]
        exact congrArg f (Fin.ext (by dsimp; omega))
  rw [h1, List.prod_append]

lemma psiWord_swap_adj {p : ℕ} (e : Fin (2 * (p + 1)) → Bool) (y : Fin (2 * (p + 1)) → Site G)
    (k : Fin (2 * p + 1)) (s t : Spin) (j : Spins (2 * p)) :
    let τ : PairPerm (p + 1) := Equiv.swap k.castSucc k.succ
    psiWord e y (insertTwo k s t j) =
      -psiWord (e ∘ τ) (y ∘ τ) (insertTwo k s t j ∘ τ) +
        (anticomm (e k.castSucc) (e k.succ) (y k.castSucc) (y k.succ) * eps s t) •
          psiWord (e ∘ dropTwo k) (y ∘ dropTwo k) j := by
  intro τ
  let L : Op G := (List.ofFn (fun a : Fin k.val =>
    psi (e ⟨a.val, by omega⟩) (y ⟨a.val, by omega⟩) (insertTwo k s t j ⟨a.val, by omega⟩))).prod
  let R : Op G := (List.ofFn (fun a : Fin (2 * p - k.val) =>
    psi (e ⟨k.val + 2 + a.val, by omega⟩) (y ⟨k.val + 2 + a.val, by omega⟩)
      (insertTwo k s t j ⟨k.val + 2 + a.val, by omega⟩))).prod
  have hL : psiWord e y (insertTwo k s t j) =
      L * (psi (e k.castSucc) (y k.castSucc) s * psi (e k.succ) (y k.succ) t) * R := by
    unfold psiWord
    rw [list_ofFn_split_adj k, insertTwo_castSucc, insertTwo_succ]
  have hR : psiWord (e ∘ τ) (y ∘ τ) (insertTwo k s t j ∘ τ) =
      L * (psi (e k.succ) (y k.succ) t * psi (e k.castSucc) (y k.castSucc) s) * R := by
    unfold psiWord
    rw [list_ofFn_split_adj k]
    simp only [Function.comp_apply, τ, swap_apply_left, swap_apply_right,
      insertTwo_castSucc, insertTwo_succ]
    congr 1; congr 1
    · congr 2; funext a
      have hne1 : (⟨a.val, by omega⟩ : Fin (2 * (p + 1))) ≠ k.castSucc :=
        fun h => by have := congrArg Fin.val h; simp at this; omega
      have hne2 : (⟨a.val, by omega⟩ : Fin (2 * (p + 1))) ≠ k.succ :=
        fun h => by have := congrArg Fin.val h; simp at this; omega
      rw [swap_apply_of_ne_of_ne hne1 hne2]
    · congr 2; funext a
      have hne1 : (⟨k.val + 2 + a.val, by omega⟩ : Fin (2 * (p + 1))) ≠ k.castSucc :=
        fun h => by have := congrArg Fin.val h; simp at this; omega
      have hne2 : (⟨k.val + 2 + a.val, by omega⟩ : Fin (2 * (p + 1))) ≠ k.succ :=
        fun h => by have := congrArg Fin.val h; simp at this; omega
      rw [swap_apply_of_ne_of_ne hne1 hne2]
  have hD : psiWord (e ∘ dropTwo k) (y ∘ dropTwo k) j = L * R := by
    unfold psiWord
    have hfun : (fun m : Fin (2 * p) => psi ((e ∘ dropTwo k) m) ((y ∘ dropTwo k) m) (j m)) =
        fun m : Fin (2 * p) =>
          psi (e (dropTwo k m)) (y (dropTwo k m)) (insertTwo k s t j (dropTwo k m)) :=
      funext fun m => by simp only [Function.comp_apply, insertTwo_dropTwo]
    rw [hfun, list_ofFn_dropTwo k (fun m => psi (e m) (y m) (insertTwo k s t j m))]
  have hac := psi_anticomm (e k.castSucc) (e k.succ) (y k.castSucc) (y k.succ) s t
  have hmid : psi (e k.castSucc) (y k.castSucc) s * psi (e k.succ) (y k.succ) t =
      -(psi (e k.succ) (y k.succ) t * psi (e k.castSucc) (y k.castSucc) s) +
        (anticomm (e k.castSucc) (e k.succ) (y k.castSucc) (y k.succ) * eps s t) • (1 : Op G) :=
    eq_neg_add_of_add_eq (by rw [add_comm]; exact hac)
  rw [hL, hR, hD, hmid, mul_add, add_mul, op_mul_neg, op_neg_mul,
    mul_smul_comm, smul_mul_assoc, mul_one]

lemma contracted_swap_adj_of {p : ℕ} (e : Fin (2 * (p + 1)) → Bool)
    (y : Fin (2 * (p + 1)) → Site G) (π : PairPerm (p + 1)) (k : Fin (2 * p + 1))
    {c : ℂ} {π' : PairPerm p}
    (hmatch : ∀ j : Spins (2 * p),
      (∑ s : Spin, ∑ t : Spin, matched π (insertTwo k s t j) * eps s t) = c * matched π' j) :
    let τ : PairPerm (p + 1) := Equiv.swap k.castSucc k.succ
    contracted e y π =
      -contracted (e ∘ τ) (y ∘ τ) (τ * π) +
      (c * anticomm (e k.castSucc) (e k.succ) (y k.castSucc) (y k.succ)) •
        contracted (e ∘ dropTwo k) (y ∘ dropTwo k) π' := by
  intro τ
  unfold contracted
  rw [sum_spins_insertTwo k]
  simp only [psiWord_swap_adj e y k, smul_add, smul_neg, sum_add_distrib, sum_neg_distrib]
  congr 1
  · congr 1
    rw [← sum_spins_insertTwo k (fun i => matched π i • psiWord (e ∘ τ) (y ∘ τ) (i ∘ τ)),
      ← Equiv.sum_comp (permSpin τ)]
    refine sum_congr rfl fun i _ => ?_
    have hτ : (i ∘ τ) ∘ τ = i := by funext a; simp [τ]
    have hm : matched π (i ∘ τ) = matched (τ * π) i := rfl
    simp only [permSpin, Equiv.coe_fn_mk, hτ, hm]
  · have hswap : (∑ s : Spin, ∑ t : Spin, ∑ j : Spins (2 * p),
        matched π (insertTwo k s t j) •
          ((anticomm (e k.castSucc) (e k.succ) (y k.castSucc) (y k.succ) * eps s t) •
            psiWord (e ∘ dropTwo k) (y ∘ dropTwo k) j)) =
      ∑ j : Spins (2 * p),
        ((∑ s : Spin, ∑ t : Spin, matched π (insertTwo k s t j) * eps s t) *
          anticomm (e k.castSucc) (e k.succ) (y k.castSucc) (y k.succ)) •
            psiWord (e ∘ dropTwo k) (y ∘ dropTwo k) j := by
      calc (∑ s : Spin, ∑ t : Spin, ∑ j : Spins (2 * p),
              matched π (insertTwo k s t j) •
                ((anticomm (e k.castSucc) (e k.succ) (y k.castSucc) (y k.succ) * eps s t) •
                  psiWord (e ∘ dropTwo k) (y ∘ dropTwo k) j))
          = ∑ s : Spin, ∑ j : Spins (2 * p), ∑ t : Spin,
              (matched π (insertTwo k s t j) * eps s t *
                anticomm (e k.castSucc) (e k.succ) (y k.castSucc) (y k.succ)) •
                  psiWord (e ∘ dropTwo k) (y ∘ dropTwo k) j := by
            refine sum_congr rfl fun s _ => ?_
            rw [sum_comm]
            refine sum_congr rfl fun j _ => sum_congr rfl fun t _ => ?_
            rw [smul_smul]; congr 1; ring
        _ = ∑ j : Spins (2 * p), ∑ s : Spin, ∑ t : Spin,
              (matched π (insertTwo k s t j) * eps s t *
                anticomm (e k.castSucc) (e k.succ) (y k.castSucc) (y k.succ)) •
                  psiWord (e ∘ dropTwo k) (y ∘ dropTwo k) j := sum_comm
        _ = _ := by
            refine sum_congr rfl fun j _ => ?_
            simp only [← Finset.sum_smul, ← Finset.sum_mul]
    rw [hswap, Finset.smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [hmatch j, smul_smul]
    congr 1; ring

lemma contracted_keepFirst {p : ℕ} (e : Fin (2 * (p + 1)) → Bool)
    (y : Fin (2 * (p + 1)) → Site G) (π : PairPerm p) :
    contracted e y (keepFirst (keepFirst π)) =
      pairOp (e 0) (e 1) (y 0) (y 1) *
        contracted (fun k : Fin (2 * p) => e k.succ.succ)
          (fun k : Fin (2 * p) => y k.succ.succ) π := by
  unfold contracted pairOp
  refine (split_spins (n := 2 * p) (β := Op G) (f := fun i : Spins (2 * (p + 1)) =>
    matched (keepFirst (keepFirst π)) i • psiWord e y i)).trans ?_
  rw [Finset.sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, mul_smul_comm]
  have hm : matched (p := p + 1) (keepFirst (keepFirst π)) (frontSpins s t j) =
      eps s t * matched π j := by
    have hb : backSpins (frontSpins s t j) = j := by funext k; simp [frontSpins, backSpins]
    have h0 : frontSpins s t j 0 = s := rfl
    have h1 : frontSpins s t j 1 = t := by simp [frontSpins]
    simpa only [h0, h1, hb] using matched_extend π (frontSpins s t j)
  have hw : psiWord e y (frontSpins s t j) =
      (psi (e 0) (y 0) s * psi (e 1) (y 1) t) *
        psiWord (fun k : Fin (2 * p) => e k.succ.succ)
          (fun k : Fin (2 * p) => y k.succ.succ) j := by
    unfold psiWord
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ← mul_assoc]
    rfl
  rw [hm, hw, smul_smul]

section BundleContract
variable {D : Bundle Δ}

def contractedOp {p : ℕ} (e : Fin (2 * p) → Bool) (y : Fin (2 * p) → D.Loc r)
    (π : PairPerm p) : D.Ops :=
  fun i => contracted e (fun k => (y k i).val) π

/-- Every epsilon-contracted `psi` word of even degree `2*p` belongs uniformly to
`Bundle.Synth D r (halfExcess e)`. -/
theorem synth_contracted : ∀ (p : ℕ) (e : Fin (2 * p) → Bool)
    (y : Fin (2 * p) → D.Loc r) (π : PairPerm p),
    D.Synth r (halfExcess e) (contractedOp e y π)
  | 0, e, y, π => by
    have he : halfExcess e = 0 := by simp [halfExcess]
    rw [he]
    convert Bundle.Synth.one (D := D) (r := r) using 1
    funext i
    simp only [contractedOp, contracted, Pi.one_apply]
    have hu : (univ : Finset (Spins 0)) = {Fin.elim0} := by
      ext j; simp only [mem_univ, mem_singleton, true_iff]; funext k; exact Fin.elim0 k
    rw [hu, sum_singleton]
    simp [matched, matching, psiWord]
  | p + 1, e, y, π => by
    have hih := synth_contracted p
    suffices hmeas : ∀ (N : ℕ) (e : Fin (2 * (p + 1)) → Bool)
        (y : Fin (2 * (p + 1)) → D.Loc r) (π : PairPerm (p + 1)),
        2 * (π 0).val + (π 1).val ≤ N → D.Synth r (halfExcess e) (contractedOp e y π) by
      exact hmeas (2 * (π 0).val + (π 1).val) e y π le_rfl
    intro N
    induction N with
    | zero =>
      intro e y π hN
      have h0 : (π 0).val = 0 := by omega
      have h1 : (π 1).val = 0 := by omega
      exact absurd (π.injective (Fin.ext (h1.trans h0.symm))) fin_one_ne_zero
    | succ N ihN =>
      intro e y π hN
      by_cases h0 : π 0 = 0
      · by_cases h1 : π 1 = 1
        · -- Both π 0 = 0 and π 1 = 1: peel off the front pair via keepFirst
          have hge2 (m : Fin (2 * p)) : 2 ≤ (π m.succ.succ).val := by
            have hn0 : π m.succ.succ ≠ 0 := fun h =>
              Fin.succ_ne_zero _ (π.injective (h.trans h0.symm))
            have hn1 : π m.succ.succ ≠ 1 := fun h =>
              Fin.succ_ne_zero m (Fin.succ_injective _ (π.injective (h.trans h1.symm)))
            have hv0 : (π m.succ.succ).val ≠ 0 := fun h => hn0 (Fin.ext h)
            have hv1 : (π m.succ.succ).val ≠ 1 := fun h =>
              hn1 (Fin.ext (by rw [h, fin_one_val]))
            omega
          let π₀ : PairPerm p := Equiv.ofBijective
            (fun m : Fin (2 * p) => ⟨(π m.succ.succ).val - 2, by have := hge2 m; omega⟩)
            (by
              have hinj : Function.Injective
                  (fun m : Fin (2 * p) =>
                    (⟨(π m.succ.succ).val - 2, by have := hge2 m; omega⟩ : Fin (2 * p))) := by
                intro a b hab
                have hv := congrArg Fin.val hab; dsimp at hv
                have ha := hge2 a; have hb := hge2 b
                exact Fin.succ_injective _ (Fin.succ_injective _ (π.injective (Fin.ext (by omega))))
              exact ⟨hinj, Finite.surjective_of_injective hinj⟩)
          have hπ : π = keepFirst (keepFirst π₀) := by
            ext a
            refine Fin.cases ?_ (fun b => Fin.cases ?_ (fun c => ?_) b) a
            · simp [h0]
            · have hk1 : keepFirst (keepFirst π₀) 1 = 1 :=
                (keepFirst_succ _ 0).trans (congrArg Fin.succ (keepFirst_zero π₀))
              change (π 1).val = (keepFirst (keepFirst π₀) 1).val
              rw [h1, hk1]
            · change (π c.succ.succ).val = (keepFirst (keepFirst π₀) c.succ.succ).val
              simp only [keepFirst_succ, Fin.val_succ]
              have hc := hge2 c
              change (π c.succ.succ).val = ((π c.succ.succ).val - 2) + 1 + 1
              omega
          rw [hπ, halfExcess_succ]
          have hpair := synth_pairOp (e 0) (e 1) (y 0) (y 1)
          have htail := hih (fun k : Fin (2 * p) => e k.succ.succ)
            (fun k : Fin (2 * p) => y k.succ.succ) π₀
          convert hpair.mul htail using 1
          funext i
          exact contracted_keepFirst e (fun k => (y k i).val) π₀
        · -- π 0 = 0, π 1 ≥ 2: swap (π 1 - 1) and π 1
          have hge2 : 2 ≤ (π 1).val := by
            have hv0 : (π 1).val ≠ 0 := fun h =>
              fin_one_ne_zero (π.injective ((Fin.ext h).trans h0.symm))
            have hv1 : (π 1).val ≠ 1 := fun h =>
              h1 (Fin.ext (by rw [h, fin_one_val]))
            omega
          let k : Fin (2 * p + 1) := ⟨(π 1).val - 1, by omega⟩
          let τ : PairPerm (p + 1) := Equiv.swap k.castSucc k.succ
          have hksucc : k.succ = π 1 := Fin.ext (by change ((π 1).val - 1) + 1 = (π 1).val; omega)
          have h0ne1 : (0 : Fin (2 * (p + 1))) ≠ k.castSucc :=
            fun h => by have := congrArg Fin.val h; simp [k] at this; omega
          have h0ne2 : (0 : Fin (2 * (p + 1))) ≠ k.succ :=
            fun h => by have := congrArg Fin.val h; simp [k] at this
          have hτ0 : (τ * π) 0 = 0 := by
            simp only [Perm.mul_apply, h0, τ, swap_apply_of_ne_of_ne h0ne1 h0ne2]
          have hτ1 : (τ * π) 1 = k.castSucc := by
            simp only [Perm.mul_apply, ← hksucc, τ, swap_apply_right]
          have hdec : 2 * ((τ * π) 0).val + ((τ * π) 1).val ≤ N := by
            rw [hτ0, hτ1]
            simp only [Fin.val_zero, Fin.val_castSucc, k] at hN ⊢
            rw [h0] at hN; simp only [Fin.val_zero] at hN
            omega
          have hnext : D.Synth r (halfExcess e) (contractedOp (e ∘ τ) (y ∘ τ) (τ * π)) := by
            rw [← halfExcess_perm e τ]
            exact ihN (e ∘ τ) (y ∘ τ) (τ * π) hdec
          obtain ⟨c, π', hc, hcomb⟩ := matched_contract_adj π k
          have hrem : D.Synth r (halfExcess e)
              (Bundle.scale
                (fun i => c * anticomm (e k.castSucc) (e k.succ) (y k.castSucc i).val (y k.succ i).val)
                (contractedOp (e ∘ dropTwo k) (y ∘ dropTwo k) π')) := by
            by_cases hek : e k.castSucc = e k.succ
            · convert Bundle.Synth.zero (D := D) (r := r) (halfExcess e) using 1
              funext i
              simp [Bundle.scale, anticomm, hek]
            · rw [← halfExcess_dropTwo hek]
              refine (hih (e ∘ dropTwo k) (y ∘ dropTwo k) π').smul ⟨2, fun i => ?_⟩
              rw [norm_mul]
              exact (mul_le_mul hc (anticomm_norm_le_one _ _ _ _) (norm_nonneg _) (by norm_num)).trans
                (by norm_num)
          have hfull := (hnext.const (-1)).add hrem
          convert hfull using 1
          funext i
          simp only [Pi.add_apply, Pi.smul_apply, Bundle.scale]
          change contracted e (fun m => (y m i).val) π =
            (-1 : ℂ) • contracted (e ∘ τ) ((fun m => (y m i).val) ∘ τ) (τ * π) +
              (c * anticomm (e k.castSucc) (e k.succ) (y k.castSucc i).val (y k.succ i).val) •
                contracted (e ∘ dropTwo k) ((fun m => (y m i).val) ∘ dropTwo k) π'
          rw [contracted_swap_adj_of e (fun m => (y m i).val) π k hcomb]
          module
      · -- π 0 ≥ 1: swap (π 0 - 1) and π 0
        have hge1 : 1 ≤ (π 0).val := by
          have hv0 : (π 0).val ≠ 0 := fun h => h0 (Fin.ext h)
          omega
        let k : Fin (2 * p + 1) := ⟨(π 0).val - 1, by omega⟩
        let τ : PairPerm (p + 1) := Equiv.swap k.castSucc k.succ
        have hksucc : k.succ = π 0 := Fin.ext (by change ((π 0).val - 1) + 1 = (π 0).val; omega)
        have hτ0 : (τ * π) 0 = k.castSucc := by
          simp only [Perm.mul_apply, ← hksucc, τ, swap_apply_right]
        have hdec : 2 * ((τ * π) 0).val + ((τ * π) 1).val ≤ N := by
          rw [hτ0]
          by_cases h1k : π 1 = k.castSucc
          · have hτ1 : (τ * π) 1 = k.succ := by
              simp only [Perm.mul_apply, h1k, τ, swap_apply_left]
            rw [hτ1, hksucc]
            have h1v : (π 1).val = (π 0).val - 1 := by
              rw [h1k]; rfl
            simp only [Fin.val_castSucc, k]
            omega
          · have h1ne2 : π 1 ≠ k.succ := by
              rw [hksucc]; intro h; exact fin_one_ne_zero (π.injective h)
            have hτ1 : (τ * π) 1 = π 1 := by
              simp only [Perm.mul_apply, τ, swap_apply_of_ne_of_ne h1k h1ne2]
            rw [hτ1]
            simp only [Fin.val_castSucc, k]
            omega
        have hnext : D.Synth r (halfExcess e) (contractedOp (e ∘ τ) (y ∘ τ) (τ * π)) := by
          rw [← halfExcess_perm e τ]
          exact ihN (e ∘ τ) (y ∘ τ) (τ * π) hdec
        obtain ⟨c, π', hc, hcomb⟩ := matched_contract_adj π k
        have hrem : D.Synth r (halfExcess e)
            (Bundle.scale
              (fun i => c * anticomm (e k.castSucc) (e k.succ) (y k.castSucc i).val (y k.succ i).val)
              (contractedOp (e ∘ dropTwo k) (y ∘ dropTwo k) π')) := by
          by_cases hek : e k.castSucc = e k.succ
          · convert Bundle.Synth.zero (D := D) (r := r) (halfExcess e) using 1
            funext i
            simp [Bundle.scale, anticomm, hek]
          · rw [← halfExcess_dropTwo hek]
            refine (hih (e ∘ dropTwo k) (y ∘ dropTwo k) π').smul ⟨2, fun i => ?_⟩
            rw [norm_mul]
            exact (mul_le_mul hc (anticomm_norm_le_one _ _ _ _) (norm_nonneg _) (by norm_num)).trans
              (by norm_num)
        have hfull := (hnext.const (-1)).add hrem
        convert hfull using 1
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, Bundle.scale]
        change contracted e (fun m => (y m i).val) π =
          (-1 : ℂ) • contracted (e ∘ τ) ((fun m => (y m i).val) ∘ τ) (τ * π) +
            (c * anticomm (e k.castSucc) (e k.succ) (y k.castSucc i).val (y k.succ i).val) •
              contracted (e ∘ dropTwo k) ((fun m => (y m i).val) ∘ dropTwo k) π'
        rw [contracted_swap_adj_of e (fun m => (y m i).val) π k hcomb]
        module

/-- Any uniformly bounded family of `SpinInvariant`-contracted `psi` words belongs to `Synth`. -/
theorem synth_spinInvariant (p : ℕ) (e : Fin (2 * p) → Bool) (y : Fin (2 * p) → D.Loc r)
    (c : ∀ _ : D.I, Spins (2 * p) → ℂ) (hinv : ∀ i, SpinInvariant (c i))
    {M : ℝ} (hM : ∀ i σ, ‖c i σ‖ ≤ M) :
    D.Synth r (halfExcess e)
      (fun i => ∑ σ : Spins (2 * p), c i σ • psiWord e (fun k => (y k i).val) σ) := by
  let B : ℝ := max 1 M
  have hB : 0 < B := lt_max_of_lt_left zero_lt_one
  have hBc : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  obtain ⟨C, _, hmatch⟩ := bound_match p
  have hnorm (i : D.I) :
      ∃ a : PairPerm p → ℂ, (∀ π, ‖a π‖ ≤ C) ∧
        ∀ σ, c i σ / (B : ℂ) = ∑ π, a π * matched π σ := by
    refine hmatch (fun σ => c i σ / (B : ℂ)) ?_ ?_
    · intro S σ
      have hs := congrArg (· / (B : ℂ)) (hinv i S σ)
      simpa only [Finset.sum_div, div_mul_eq_mul_div] using hs
    · intro σ
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB, div_le_iff₀ hB, one_mul]
      exact (hM i σ).trans (le_max_right _ _)
  choose a ha hrepr using hnorm
  have hsum : D.Synth r (halfExcess e)
      (∑ π : PairPerm p, Bundle.scale (fun i => (B : ℂ) * a i π) (contractedOp e y π)) := by
    refine Bundle.Synth.sum fun π => (synth_contracted p e y π).smul ⟨B * C, fun i => ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
    exact mul_le_mul_of_nonneg_left (ha i π) hB.le
  convert hsum using 1
  funext i
  rw [Finset.sum_apply]
  simp only [Bundle.scale, contractedOp, contracted, Finset.smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  simp only [smul_smul, ← Finset.sum_smul]
  congr 1
  have h := congrArg ((B : ℂ) * ·) (hrepr i σ)
  rw [mul_div_cancel₀ _ hBc, Finset.mul_sum] at h
  rw [h]
  refine sum_congr rfl fun π _ => by ring

end BundleContract

#print axioms synth_contracted
#print axioms synth_spinInvariant
end Hubbard.GraphPair.Reflect.Extended.Triplet
