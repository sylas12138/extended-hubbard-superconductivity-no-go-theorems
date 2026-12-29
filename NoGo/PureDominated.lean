module
public import NoGo.PureInvariant
public import NoGo.Matching
public import NoGo.Domination
@[expose] public section

/-! # Uniform domination of arbitrary spin-SU(2)-scalar pure 2p-annihilators

We combine:
1. Vacuum-coefficient reconstruction (`Pure.reconstruct`),
2. Spin invariance of each fixed-site slice (`SpinScalar.vacCoeff_invariant`),
3. Uniform epsilon-pairing expansion (`bound_match`),
4. CAR permutation of pure annihilation words (`annWord_perm`),
5. Polarization of each bond singlet into two normalized same-orbital singlets.

The resulting domination constant depends only on Δ, p, and r.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended
open Finset Equiv Rotation
variable {Δ n p r : ℕ} {G : Graph Δ}

/-! ## CAR permutations of pure annihilation words -/

lemma mul_neg_op (A B : Op G) : A * (-B) = -(A * B) := mul_neg A B
lemma neg_mul_op (A B : Op G) : (-A) * B = -(A * B) := neg_mul A B

lemma annModes_keepFirst (m : Fin (n + 1) → Mode G) (π : Perm (Fin n)) :
    annModes (m ∘ keepFirst π) = annModes ((m ∘ Fin.succ) ∘ π) * ann (m 0) := by
  simp only [annModes, Function.comp_apply, keepFirst_zero, keepFirst_succ]
  rfl

lemma annModes_swap_01 (m : Fin (n + 2) → Mode G) :
    annModes (m ∘ swap 0 1) = -annModes m := by
  have hne (k : Fin n) : k.succ.succ ≠ (1 : Fin (n + 2)) := by
    change k.succ.succ ≠ (0 : Fin (n + 1)).succ
    exact fun e => Fin.succ_ne_zero k (Fin.succ_injective _ e)
  have htail : (fun k : Fin n => m (swap 0 1 k.succ.succ)) = fun k : Fin n => m k.succ.succ := by
    funext k
    rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (hne k)]
  change (annModes (fun k : Fin n => m (swap 0 1 k.succ.succ)) * ann (m (swap 0 1 1))) *
      ann (m (swap 0 1 0)) = -((annModes (fun k : Fin n => m k.succ.succ) * ann (m 1)) * ann (m 0))
  rw [htail, swap_apply_right, swap_apply_left, mul_assoc, mul_assoc,
    swap_ann_ann (m 0) (m 1), mul_neg_op]

lemma swap_succ_succ (i j : Fin n) : swap i.succ j.succ = keepFirst (swap i j) := by
  ext k
  refine Fin.cases ?_ (fun l => ?_) k
  · simp [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm]
  · simp only [keepFirst_succ]
    by_cases h1 : l = i
    · subst h1; simp
    · by_cases h2 : l = j
      · subst h2; simp
      · simp [swap_apply_of_ne_of_ne h1 h2,
          swap_apply_of_ne_of_ne (fun e => h1 (Fin.succ_injective _ e))
            (fun e => h2 (Fin.succ_injective _ e))]

lemma swap_zero_of_ne {b : Fin (n + 2)} (h0 : b ≠ 0) (h1 : b ≠ 1) :
    swap (0 : Fin (n + 2)) b = swap 0 1 * swap 1 b * swap 0 1 := by
  ext x
  simp only [Perm.mul_apply]
  by_cases hx0 : x = 0
  · subst hx0; simp [swap_apply_of_ne_of_ne h0 h1]
  · by_cases hx1 : x = 1
    · subst hx1
      simp [swap_apply_of_ne_of_ne zero_ne_one.symm h1.symm,
        swap_apply_of_ne_of_ne zero_ne_one h0.symm]
    · by_cases hxb : x = b
      · subst hxb; simp [swap_apply_of_ne_of_ne h0 h1]
      · simp [swap_apply_of_ne_of_ne hx0 hxb, swap_apply_of_ne_of_ne hx0 hx1,
          swap_apply_of_ne_of_ne hx1 hxb]

lemma annModes_swap (m : Fin n → Mode G) {a b : Fin n} (hab : a ≠ b) :
    annModes (m ∘ swap a b) = -annModes m := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    have hsucc {i j : Fin n} (hij : i ≠ j) (m' : Fin (n + 1) → Mode G) :
        annModes (m' ∘ swap i.succ j.succ) = -annModes m' := by
      rw [swap_succ_succ, annModes_keepFirst, ih (m' ∘ Fin.succ) hij, neg_mul_op]
      rfl
    have hzero (j : Fin n) (m' : Fin (n + 1) → Mode G) :
        annModes (m' ∘ swap 0 j.succ) = -annModes m' := by
      cases n with
      | zero => exact Fin.elim0 j
      | succ n' =>
        by_cases hj : j = 0
        · subst hj
          exact annModes_swap_01 m'
        · have h0 : j.succ ≠ (0 : Fin (n' + 2)) := Fin.succ_ne_zero j
          have h1 : j.succ ≠ (1 : Fin (n' + 2)) := fun e => hj (Fin.succ_injective _ e)
          rw [swap_zero_of_ne h0 h1]
          change annModes (((m' ∘ swap 0 1) ∘ swap (0 : Fin (n' + 1)).succ j.succ) ∘ swap 0 1) = _
          rw [annModes_swap_01, hsucc (Ne.symm hj), annModes_swap_01, neg_neg]
    revert hab
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;> intro hab
    · exact (hab rfl).elim
    · exact hzero j m
    · rw [swap_comm]
      exact hzero i m
    · exact hsucc (fun e => hab (congrArg Fin.succ e)) m

lemma annModes_perm (m : Fin n → Mode G) (π : Perm (Fin n)) :
    annModes (m ∘ π) = ((Perm.sign π : ℤ) : ℂ) • annModes m := by
  induction π using Perm.swap_induction_on generalizing m with
  | one => simp
  | swap_mul π a b hab ih =>
    change annModes ((m ∘ swap a b) ∘ π) = _
    rw [ih (m ∘ swap a b), annModes_swap m hab, Perm.sign_mul, Perm.sign_swap hab,
      Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul, Int.cast_neg]
    module

lemma annWord_perm (j : Fin n → Site G) (τ : Spins n) (π : Perm (Fin n)) :
    annWord j (τ ∘ π.symm) = ((Perm.sign π : ℤ) : ℂ) • annWord (j ∘ π) τ := by
  have h : (fun k => (j k, (τ ∘ π.symm) k)) = (fun k => ((j ∘ π) k, τ k)) ∘ π.symm := by
    funext k; simp
  unfold annWord
  rw [h, annModes_perm, show Perm.sign π.symm = Perm.sign π from Perm.sign_inv π]

/-! ## Contraction of epsilon pairings with pure annihilation words -/

lemma double_singletBond (i j : Site G) :
    ann (j, 1) * ann (i, 0) - ann (j, 0) * ann (i, 1) = (2 : ℂ) • singletBond i j := by
  simp [singletBond, smul_smul]

lemma singletBond_symm (i j : Site G) : singletBond j i = singletBond i j := by
  unfold singletBond
  rw [swap_ann_ann (i, 1) (j, 0), swap_ann_ann (i, 0) (j, 1)]
  congr 1
  abel

lemma commute_ann_singletBond (a : Mode G) (i j : Site G) :
    Commute (ann a) (singletBond i j) := by
  unfold singletBond
  exact ((swap_product' (swap_ann_ann a _) (swap_ann_ann a _)).sub_right
    (swap_product' (swap_ann_ann a _) (swap_ann_ann a _))).smul_right _

lemma commute_singletBond (i j x y : Site G) :
    Commute (singletBond i j) (singletBond x y) := by
  change Commute ((1 / 2 : ℂ) • (ann (j, 1) * ann (i, 0) - ann (j, 0) * ann (i, 1)))
    (singletBond x y)
  exact (((commute_ann_singletBond _ _ _).mul_left (commute_ann_singletBond _ _ _)).sub_left
    ((commute_ann_singletBond _ _ _).mul_left (commute_ann_singletBond _ _ _))).smul_left _

def bondProduct : {p : ℕ} → (Fin (2 * p) → Site G) → Op G
  | 0, _ => 1
  | _ + 1, k => ((2 : ℂ) • singletBond (k 0) (k 1)) * bondProduct (fun l => k l.succ.succ)

lemma commute_bondProduct_singletBond (k : Fin (2 * p) → Site G) (i j : Site G) :
    Commute (bondProduct k) (singletBond i j) := by
  induction p with
  | zero => exact Commute.one_left _
  | succ p ih =>
    rw [bondProduct]
    exact ((commute_singletBond _ _ _ _).smul_left _).mul_left (ih _)

lemma matching_annWord (k : Fin (2 * p) → Site G) :
    (∑ τ : Spins (2 * p), matching p τ • annWord k τ) = bondProduct k := by
  induction p with
  | zero =>
    have hsum : (∑ τ : Spins (2 * 0), matching 0 τ • annWord k τ) =
        matching 0 (fun x => Fin.elim0 x) • annWord k (fun x => Fin.elim0 x) :=
      Finset.sum_eq_single (fun x => Fin.elim0 x)
        (fun τ _ h => (h (funext fun x => Fin.elim0 x)).elim) (fun h => (h (mem_univ _)).elim)
    rw [hsum]
    simp [matching, annWord, annModes, bondProduct]
  | succ p ih =>
    change (∑ τ : Spins (2 * p + 2), matching (p + 1) τ • annWord k τ) = bondProduct k
    rw [split_spins]
    have hterm (a b : Spin) (τ' : Spins (2 * p)) :
        matching (p + 1) (frontSpins a b τ') • annWord k (frontSpins a b τ') =
          (matching p τ' • annWord (fun l => k l.succ.succ) τ') *
            (eps a b • (ann (k 1, b) * ann (k 0, a))) := by
      have hm : matching (p + 1) (frontSpins a b τ') = eps a b * matching p τ' := by
        simp [matching, frontSpins]
      have ha : annWord k (frontSpins a b τ') =
          annWord (fun l => k l.succ.succ) τ' * (ann (k 1, b) * ann (k 0, a)) := by
        change (annWord (fun l => k l.succ.succ) τ' * ann (k 1, b)) * ann (k 0, a) = _
        exact mul_assoc _ _ _
      rw [hm, ha, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (matching p τ')]
    simp only [hterm, ← Finset.sum_mul, ← Finset.mul_sum, ih]
    have hpair : (∑ a : Spin, ∑ b : Spin, eps a b • (ann (k 1, b) * ann (k 0, a))) =
        (2 : ℂ) • singletBond (k 0) (k 1) := by
      rw [← double_singletBond]
      simp only [Fin.sum_univ_two, eps, ite_true, ite_false, one_ne_zero]
      module
    rw [hpair, bondProduct]
    exact ((commute_bondProduct_singletBond _ _ _).smul_right _).eq

/-! ## Polarization of bond singlets into normalized same-orbital singlets -/

def siteOrb (i : Site G) : Orbital G := fun x => if x = i then 1 else 0

def invSqrt2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

def pmOrb (i j : Site G) (s : ℂ) : Orbital G :=
  fun x => if x = i then invSqrt2 else if x = j then s * invSqrt2 else 0

lemma invSqrt2_sq : invSqrt2 * invSqrt2 = (2 : ℂ)⁻¹ := by
  unfold invSqrt2
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Complex.ofReal_ofNat]

lemma invSqrt2_norm_sq : ‖invSqrt2‖ ^ 2 = 1 / 2 := by
  unfold invSqrt2
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

lemma onBall_siteOrb {o i : Site G} (hi : i ∈ ball r o) : OnBall o r (siteOrb i) := by
  refine ⟨?_, ?_⟩
  · have he : (∑ x : Site G, ‖siteOrb i x‖ ^ 2) = ∑ x : Site G, if x = i then (1 : ℝ) else 0 := by
      refine sum_congr rfl (fun x _ => ?_)
      unfold siteOrb; split <;> simp
    rw [he, Fintype.sum_ite_eq']
  · intro x hx
    have hne : x ≠ i := fun h => hx (h ▸ mem_ball.mp hi)
    simp [siteOrb, hne]

lemma onBall_pmOrb {o i j : Site G} (hi : i ∈ ball r o) (hj : j ∈ ball r o)
    (hij : i ≠ j) {s : ℂ} (hs : ‖s‖ = 1) : OnBall o r (pmOrb i j s) := by
  refine ⟨?_, ?_⟩
  · have he : (∑ x : Site G, ‖pmOrb i j s x‖ ^ 2) =
        ∑ x : Site G, ((if x = i then (1 / 2 : ℝ) else 0) + if x = j then (1 / 2 : ℝ) else 0) := by
      refine sum_congr rfl (fun x _ => ?_)
      by_cases hxi : x = i
      · subst hxi
        simp [pmOrb, hij, invSqrt2_norm_sq]
      · by_cases hxj : x = j
        · subst hxj
          simp [pmOrb, hxi, hs, invSqrt2_norm_sq]
        · simp [pmOrb, hxi, hxj]
    rw [he, sum_add_distrib, Fintype.sum_ite_eq', Fintype.sum_ite_eq']
    norm_num
  · intro x hx
    have hxi : x ≠ i := fun h => hx (h ▸ mem_ball.mp hi)
    have hxj : x ≠ j := fun h => hx (h ▸ mem_ball.mp hj)
    simp [pmOrb, hxi, hxj]

lemma channel_siteOrb (i : Site G) : channel (siteOrb i) (siteOrb i) = singletBond i i := by
  rw [signal_one]
  have hterm (x y : Site G) : (siteOrb i x * siteOrb i y) • singletBond x y =
      if x = i then (if y = i then singletBond x y else 0) else 0 := by
    by_cases hx : x = i <;> by_cases hy : y = i <;> simp [siteOrb, hx, hy]
  simp only [hterm, sum_ite_irrel, sum_const_zero, Finset.sum_ite_eq', mem_univ, ite_true]

lemma channel_pmOrb_sub {i j : Site G} (hij : i ≠ j) :
    channel (pmOrb i j 1) (pmOrb i j 1) - channel (pmOrb i j (-1)) (pmOrb i j (-1)) =
      (2 : ℂ) • singletBond i j := by
  rw [signal_one, signal_one, ← sum_sub_distrib]
  have hcoeff (x y : Site G) :
      pmOrb i j 1 x * pmOrb i j 1 y - pmOrb i j (-1) x * pmOrb i j (-1) y =
        (if x = i then (if y = j then (1 : ℂ) else 0) else 0) +
        (if x = j then (if y = i then (1 : ℂ) else 0) else 0) := by
    have h2 : invSqrt2 * invSqrt2 + invSqrt2 * invSqrt2 = 1 := by
      rw [invSqrt2_sq]; norm_num
    by_cases hxi : x = i
    · subst x
      by_cases hyi : y = i
      · subst y; simp [pmOrb, hij]
      · by_cases hyj : y = j
        · subst y; simp [pmOrb, hij, hyi, h2]
        · simp [pmOrb, hij, hyi, hyj]
    · by_cases hxj : x = j
      · subst x
        by_cases hyi : y = i
        · subst y; simp [pmOrb, hij.symm, h2]
        · by_cases hyj : y = j
          · subst y; simp [pmOrb, hij.symm]
          · simp [pmOrb, hij.symm, hyi, hyj]
      · simp [pmOrb, hxi, hxj]
  have hsum : (∑ x : Site G, ((∑ y : Site G, (pmOrb i j 1 x * pmOrb i j 1 y) • singletBond x y) -
      ∑ y : Site G, (pmOrb i j (-1) x * pmOrb i j (-1) y) • singletBond x y)) =
      (∑ x : Site G, ∑ y : Site G,
        (if x = i then (if y = j then singletBond x y else 0) else 0)) +
      (∑ x : Site G, ∑ y : Site G,
        (if x = j then (if y = i then singletBond x y else 0) else 0)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl (fun x _ => ?_)
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl (fun y _ => ?_)
    have hsub : (pmOrb i j 1 x * pmOrb i j 1 y) • singletBond x y -
        (pmOrb i j (-1) x * pmOrb i j (-1) y) • singletBond x y =
        (pmOrb i j 1 x * pmOrb i j 1 y - pmOrb i j (-1) x * pmOrb i j (-1) y) •
          singletBond x y := (sub_smul _ _ _).symm
    rw [hsub, hcoeff x y, add_smul]
    congr 1 <;> (by_cases hx : x = i <;> by_cases hy : y = j <;>
      by_cases hx' : x = j <;> by_cases hy' : y = i <;> simp [hx, hy, hx', hy'])
  rw [hsum]
  have h1 : (∑ x : Site G, ∑ y : Site G,
      if x = i then (if y = j then singletBond x y else 0) else 0) = singletBond i j := by
    simp [Finset.sum_ite_eq']
  have h2 : (∑ x : Site G, ∑ y : Site G,
      if x = j then (if y = i then singletBond x y else 0) else 0) = singletBond j i := by
    simp [Finset.sum_ite_eq']
  rw [h1, h2, singletBond_symm, two_smul]

lemma polarize_singletBond {o i j : Site G} (hi : i ∈ ball r o) (hj : j ∈ ball r o) :
    ∃ (u : Bool → Orbital G) (s : Bool → ℂ),
      (∀ b, OnBall o r (u b)) ∧ (∀ b, ‖s b‖ = 1) ∧
      (2 : ℂ) • singletBond i j = ∑ b : Bool, s b • channel (u b) (u b) := by
  by_cases hij : i = j
  · subst hij
    refine ⟨fun _ => siteOrb i, fun _ => 1, fun _ => onBall_siteOrb hi, fun _ => norm_one, ?_⟩
    simp [channel_siteOrb, two_smul]
  · refine ⟨fun b => if b then pmOrb i j (-1) else pmOrb i j 1,
      fun b => if b then -1 else 1, ?_, ?_, ?_⟩
    · intro b; cases b
      · exact onBall_pmOrb hi hj hij norm_one
      · exact onBall_pmOrb hi hj hij (by simp)
    · intro b; cases b <;> simp
    · rw [← channel_pmOrb_sub hij]
      simp only [Fintype.sum_bool, ite_true, ite_false, Bool.false_eq_true]
      module

lemma bondProduct_expand {o : Site G} (k : Fin (2 * p) → Site G)
    (hk : ∀ l, k l ∈ ball r o) :
    ∃ (u : (Fin p → Bool) → Fin p → Orbital G) (s : (Fin p → Bool) → ℂ),
      (∀ ε a, OnBall o r (u ε a)) ∧ (∀ ε, ‖s ε‖ = 1) ∧
      bondProduct k = ∑ ε : Fin p → Bool, s ε • signal (u ε) := by
  induction p with
  | zero =>
    refine ⟨fun _ a => Fin.elim0 a, fun _ => 1, fun _ a => Fin.elim0 a, fun _ => norm_one, ?_⟩
    rw [Fintype.sum_unique]
    simp [bondProduct, signal, channelWord]
  | succ p ih =>
    obtain ⟨u₀, s₀, hu₀, hs₀, hbond⟩ := polarize_singletBond (hk 0) (hk 1)
    obtain ⟨u', s', hu', hs', hrest⟩ := ih (fun l => k l.succ.succ) (fun l => hk l.succ.succ)
    refine ⟨fun ε => Fin.cons (u₀ (ε 0)) (u' (fun a => ε a.succ)),
      fun ε => s₀ (ε 0) * s' (fun a => ε a.succ), ?_, ?_, ?_⟩
    · intro ε a
      exact Fin.cases (hu₀ _) (fun l => hu' _ l) a
    · intro ε
      rw [norm_mul, hs₀, hs', mul_one]
    · rw [bondProduct, hbond, hrest, Finset.sum_mul, sum_sites]
      refine sum_congr rfl (fun b _ => ?_)
      rw [Finset.mul_sum]
      refine sum_congr rfl (fun ε' _ => ?_)
      simp only [Fin.cons_zero, Fin.cons_succ, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [mul_comm (s' ε')]
      refine congrArg (_ • ·) ?_
      unfold signal
      rw [channelWord_succ]
      simp

lemma bondProduct_dominated {o : Site G} (k : Fin (2 * p) → Site G)
    (hk : ∀ l, k l ∈ ball r o) :
    Dominated o p r (bondProduct k) ((2 : ℝ) ^ p) := by
  obtain ⟨u, s, hu, hs, he⟩ := bondProduct_expand k hk
  rw [he]
  have hcard : (Fintype.card (Fin p → Bool) : ℝ) = (2 : ℝ) ^ p := by
    simp [Fintype.card_bool]
  rw [← mul_one ((2 : ℝ) ^ p), ← hcard]
  refine Dominated.sum zero_le_one (fun ε => ?_)
  exact ((Dominated.product (hu ε)).scale (s ε)).mono (by rw [hs ε, one_mul])

/-! ## Uniform domination for arbitrary spin-SU(2)-scalar pure 2p-annihilators -/

lemma ballBound_pos (Δ r : ℕ) : 0 < ballBound Δ r := by
  induction r with
  | zero => simp [ballBound]
  | succ r _ => simp [ballBound]

lemma sign_norm_eq_one (π : Perm (Fin n)) : ‖((Perm.sign π : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Perm.sign π) with h | h <;> simp [h]

theorem pure_dominated (Δ p r : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {G : Graph Δ} (o : Site G) (A : Op G),
      Pure (ball r o) (2 * p) A → SpinScalar A → Contract A →
      Dominated o p r A D := by
  obtain ⟨C, hC, hmatch⟩ := bound_match p
  have hbb : 0 < (ballBound Δ r : ℝ) := Nat.cast_pos.mpr (ballBound_pos Δ r)
  refine ⟨(ballBound Δ r : ℝ) ^ (2 * p) * C * (2 : ℝ) ^ p, by positivity, ?_⟩
  intro G o A hp hs hc
  choose a ha hdecomp using fun j : Fin (2 * p) → ball r o =>
    hmatch (vacCoeff A (fun k => (j k).val)) (hs.vacCoeff_invariant _) (vacCoeff_norm hc _)
  have hfact_ne : (((2 * p).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hA : A = (((2 * p).factorial : ℕ) : ℂ)⁻¹ •
      ∑ j : Fin (2 * p) → ball r o, ∑ π : PairPerm p,
        (a j π * ((Perm.sign π : ℤ) : ℂ)) • bondProduct ((fun k => (j k).val) ∘ π) := by
    have hrec := hp.reconstruct
    have hslice (j : Fin (2 * p) → ball r o) :
        (∑ σ : Spins (2 * p),
            vacCoeff A (fun k => (j k).val) σ • annWord (fun k => (j k).val) σ) =
          ∑ π : PairPerm p,
            (a j π * ((Perm.sign π : ℤ) : ℂ)) • bondProduct ((fun k => (j k).val) ∘ π) := by
      simp_rw [hdecomp j, Finset.sum_smul]
      rw [sum_comm]
      refine sum_congr rfl (fun π _ => ?_)
      have hpull : (∑ σ : Spins (2 * p),
            (a j π * matched π σ) • annWord (fun k => (j k).val) σ) =
          a j π • ∑ σ : Spins (2 * p), matched π σ • annWord (fun k => (j k).val) σ := by
        rw [Finset.smul_sum]
        exact sum_congr rfl (fun σ _ => mul_smul _ _ _)
      rw [hpull, ← Equiv.sum_comp (permSpin π.symm)]
      have hterm (τ : Spins (2 * p)) :
          matched π (permSpin π.symm τ) • annWord (fun k => (j k).val) (permSpin π.symm τ) =
            ((Perm.sign π : ℤ) : ℂ) •
              (matching p τ • annWord ((fun k => (j k).val) ∘ π) τ) := by
        have hm : matched π (permSpin π.symm τ) = matching p τ := by
          unfold matched permSpin
          congr 1
          funext k
          simp
        rw [hm, show permSpin π.symm τ = τ ∘ π.symm from rfl, annWord_perm, smul_comm]
      simp_rw [hterm]
      rw [← Finset.smul_sum, matching_annWord, smul_smul]
    simp_rw [hslice] at hrec
    rw [← hrec, smul_smul, inv_mul_cancel₀ hfact_ne, one_smul]
  rw [hA]
  have hinner (j : Fin (2 * p) → ball r o) :
      Dominated o p r
        (∑ π : PairPerm p,
          (a j π * ((Perm.sign π : ℤ) : ℂ)) • bondProduct ((fun k => (j k).val) ∘ π))
        (((2 * p).factorial : ℝ) * (C * (2 : ℝ) ^ p)) := by
    have hcard : (Fintype.card (PairPerm p) : ℝ) = ((2 * p).factorial : ℝ) := by
      simp [PairPerm, Fintype.card_perm, Fintype.card_fin]
    rw [← hcard]
    refine Dominated.sum (by positivity) (fun π => ?_)
    have hbd := bondProduct_dominated ((fun k => (j k).val) ∘ π) (fun l => (j (π l)).property)
    refine (hbd.scale _).mono ?_
    rw [norm_mul, sign_norm_eq_one, mul_one]
    exact mul_le_mul_of_nonneg_right (ha j π) (by positivity)
  have houter := Dominated.sum (by positivity) hinner
  have hscale := houter.scale (((2 * p).factorial : ℕ) : ℂ)⁻¹
  refine hscale.mono ?_
  have hcard_j : (Fintype.card (Fin (2 * p) → ball r o) : ℝ) ≤ (ballBound Δ r : ℝ) ^ (2 * p) := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (ball_card r o)) _
  have hfac_pos : (0 : ℝ) < ((2 * p).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [norm_inv, Complex.norm_natCast]
  calc
    ((2 * p).factorial : ℝ)⁻¹ *
        ((Fintype.card (Fin (2 * p) → ball r o) : ℝ) *
          (((2 * p).factorial : ℝ) * (C * (2 : ℝ) ^ p)))
      = (Fintype.card (Fin (2 * p) → ball r o) : ℝ) * (C * (2 : ℝ) ^ p) := by
        field_simp [hfac_pos.ne']
    _ ≤ (ballBound Δ r : ℝ) ^ (2 * p) * (C * (2 : ℝ) ^ p) :=
        mul_le_mul_of_nonneg_right hcard_j (by positivity)
    _ = (ballBound Δ r : ℝ) ^ (2 * p) * C * (2 : ℝ) ^ p := by ring

end Hubbard.GraphPair.Reflect.Extended
