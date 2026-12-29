module
public import NoGo.TripletBlocks
@[expose] public section

/-!
# PR 110 Theorem B. Fixed-local-range triplet Gram no-go

We close the fixed-range spin-triplet ODLRO exclusion in the full PR #97
model class (arbitrary bounded-degree bipartite graphs, complex opposite-
sublattice hopping, uniformly SPD finite-range density interaction, half-
filled zero-temperature ground states). No eta-SU(2) symmetry, translation
invariance, clustering, or unitarity assumption on the triplet d-vector is
used.

Main results:
* `triplet_gram_bound` / `triplet_gram_limit`: for every fixed internal graph
  distance `r`, the largest eigenvalue `λ_max` of the full three-component
  triplet pair Gram matrix (including equal-spin `↑↑`, `↓↓` and `m = 0`)
  satisfies `λ_max / V → 0` uniformly in the graph, couplings, and ground state.
* `triplet_form_bound`: Rayleigh-quotient bound for arbitrary complex spatial
  and nonunitary spin pair wavefunctions supported within graph distance `r`.
* `local_triplet_gram_bound` / `local_triplet_gram_limit`: same `λ_max / V → 0`
  no-go for any fixed-radius local spin-triplet pure pair family `O_i`.
* `triplet_gram_of_dressed`: explicit conditional form recording the scalar
  bridge `∀ r', (dressed Δ r' 2).QuietMeans R l u b w`.
-/

noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Matrix Finset Filter SpinBound
open scoped ComplexOrder Topology
variable {Δ R r : ℕ} {G : Graph Δ} {l u b w : ℝ}

lemma ballBound_pos (Δ : ℕ) : ∀ r : ℕ, 0 < ballBound Δ r
  | 0 => zero_lt_one
  | _ + 1 => Nat.succ_pos _

/-- Fixed-size enumeration of `ball r o` by `Fin (ballBound Δ r)`, keeping
every slot inside `ball r o`. -/
lemma ball_slots (o : Site G) (r : ℕ) :
    ∃ p : Fin (ballBound Δ r) → Site G, (∀ t, Near r o (p t)) ∧
      ∀ f : Site G → ℝ, (∀ j, 0 ≤ f j) →
        (∑ j ∈ ball r o, f j) ≤ ∑ t : Fin (ballBound Δ r), f (p t) := by
  classical
  let s := ball r o
  have hs : s.card ≤ ballBound Δ r := ball_card r o
  let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let p : Fin (ballBound Δ r) → Site G := fun t =>
    if h : t.val < s.card then (e ⟨t.val, h⟩).val else o
  refine ⟨p, fun t => ?_, fun f hf => ?_⟩
  · dsimp only [p]
    split_ifs with h
    · exact mem_ball.mp (e ⟨t.val, h⟩).property
    · exact Near.refl r o
  · let emb : Fin s.card ↪ Fin (ballBound Δ r) := Fin.castLEEmb hs
    have h1 : (∑ j ∈ s, f j) = ∑ a : Fin s.card, f (p (emb a)) := by
      rw [← Finset.sum_coe_sort s f, ← Equiv.sum_comp e]
      refine sum_congr rfl (fun a _ => ?_)
      have hlt : (emb a).val < s.card := a.isLt
      change f (e a).val = f (if h : (emb a).val < s.card then (e ⟨(emb a).val, h⟩).val else o)
      rw [dite_eq_left hlt]
      rfl
    rw [h1, ← Finset.sum_map univ emb (fun t => f (p t))]
    exact sum_le_univ_sum_of_nonneg (fun t => hf (p t))

/-- Ordered site pairs at graph distance at most `r` (equivalently `Near r p.1 p.2`). -/
abbrev RangePair (G : Graph Δ) (r : ℕ) := { p : Site G × Site G // p.2 ∈ ball r p.1 }

/-- Full fixed-range spin-triplet two-electron pair index: site pair of graph
distance at most `r` and spin projection `m ∈ {-1, 0, +1}` encoded by `Fin 3`. -/
abbrev TripletMode (G : Graph Δ) (r : ℕ) := RangePair G r × Fin 3

/-- Canonical normalized spin-1 triplet pair operators:
`0 ↦ c_{y↑} c_{x↑}`, `1 ↦ (c_{y↓} c_{x↑} + c_{y↑} c_{x↓}) / √2`, `2 ↦ c_{y↓} c_{x↓}`. -/
def tripletPair (x y : Site G) : Fin 3 → Op G
  | ⟨0, _⟩ => ann (y, 0) * ann (x, 0)
  | ⟨1, _⟩ => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ann (y, 1) * ann (x, 0) + ann (y, 0) * ann (x, 1))
  | ⟨2, _⟩ => ann (y, 1) * ann (x, 1)

def spinToIndex : Fin 3 → Index
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (1, 1)

lemma tripletPair_eq_tripOp (x y : Site G) (s : Fin 3) :
    tripletPair x y s =
      (if s = 1 then ((Real.sqrt 2 : ℝ) : ℂ) else 1) • tripOp x y (spinToIndex s) := by
  fin_cases s
  · simp [tripletPair, spinToIndex, tripOp_top]
  · change ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ann (y, 1) * ann (x, 0) + ann (y, 0) * ann (x, 1)) =
      (if (1 : Fin 3) = 1 then ((Real.sqrt 2 : ℝ) : ℂ) else 1) • tripOp x y (0, 1)
    rw [ite_eq_left rfl]
    unfold tripOp
    have hcoeff : ((Real.sqrt 2 : ℝ) : ℂ) * (2 : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          Complex.ofReal_ofNat]
      field_simp [hs]
      exact hsq
    rw [smul_smul, hcoeff, add_comm]
  · change ann (y, 1) * ann (x, 1) =
      (if (2 : Fin 3) = 1 then ((Real.sqrt 2 : ℝ) : ℂ) else 1) • tripOp x y (1, 1)
    rw [ite_eq_right (by decide : (2 : Fin 3) ≠ 1)]
    unfold tripOp
    module

lemma tripletPair_norm_sq_le (x y : Site G) (s : Fin 3) (v z : State G) :
    ‖overlap v (tripletPair x y s z)‖^2 ≤ 2 * ‖overlap v (tripOp x y (spinToIndex s) z)‖^2 := by
  rw [tripletPair_eq_tripOp, LinearMap.smul_apply, ov_smul, norm_mul, mul_pow]
  by_cases hs : s = 1
  · rw [ite_eq_left hs, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · rw [ite_eq_right hs, norm_one, one_pow, one_mul]
    nlinarith [sq_nonneg ‖overlap v (tripOp x y (spinToIndex s) z)‖]

def tripletBonds (G : Graph Δ) (r : ℕ) (idx : TripletMode G r) : Op G :=
  tripletPair idx.1.val.1 idx.1.val.2 idx.2

lemma tripletModes_nonempty (G : Graph Δ) (r : ℕ) :
    (univ : Finset (TripletMode G r)).Nonempty :=
  ⟨(⟨(⟨0, G.pos⟩, ⟨0, G.pos⟩), mem_ball.mpr (Near.refl r _)⟩, 0), mem_univ _⟩

def tripletGram (r : ℕ) (x : State G) := gram (tripletBonds G r) x

def tripletLambda (r : ℕ) (x : State G) : ℝ :=
  largest (tripletBonds G r) (tripletModes_nonempty G r) x

/-- Per-offset weight bound from `triplet_no_large_signal` (or any quiet block law). -/
lemma triplet_family_weight_of_signal
    (hsig : ∀ σ : ℝ, 0 < σ → ∃ N : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x : State G)
      (F : TripFamily G r) (a : Index), N ≤ G.n → G.Bipartite →
      Canonical (phys C.K C.K C.W) x → dotR (whole (F.D a) x) (whole (F.D a) x) < σ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x v : State G)
      (px py : Site G → Site G) (a : Index), N ≤ G.n → G.Bipartite →
      Canonical (phys C.K C.K C.W) x → overlap v v = 1 →
      (∀ i, Near r i (px i)) → (∀ i, Near r i (py i)) →
      (∑ i : Site G, ‖overlap v (tripOp (px i) (py i) a x)‖^2) < ρ * G.n := by
  obtain ⟨N, hN⟩ := hsig (ρ^2) (by positivity)
  refine ⟨N, ?_⟩
  intro G C x v px py a hG hB hcan hv hpx hpy
  let c : Site G → ℂ := fun i => star (overlap v (tripOp (px i) (py i) a x))
  have hc (i : Site G) : ‖c i‖ ≤ 1 := by
    unfold c
    rw [norm_star]
    exact ov_unit_bound (normalized_dot hv).le
      (((contract_of_bound (tripOp_unit (hpx i) (hpy i) a).bnd) x).trans
        (normalized_dot hcan.1.1).le)
  let F : TripFamily G r := ⟨px, py, c, hpx, hpy, hc⟩
  have h := hN C x F a hG hB hcan
  have ht : dotR v (whole (F.D a) x) =
      (G.n : ℝ)⁻¹ * ∑ i : Site G, ‖overlap v (tripOp (px i) (py i) a x)‖^2 := by
    rw [whole, LinearMap.smul_apply, LinearMap.sum_apply, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, dotR_rmul, dotR_sum]
    congr 1
    refine sum_congr rfl (fun i _ => ?_)
    simp only [TripFamily.D, F, c, LinearMap.smul_apply, dotR, ov_smul, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have ht' := dot_le_length v (whole (F.D a) x)
  rw [length_one hv, one_mul] at ht'
  have hlt : stateLength (whole (F.D a) x) < ρ := by
    rw [← length_sq] at h
    nlinarith only [h, hρ, length_nonneg (whole (F.D a) x)]
  have hl' := ht'.trans_lt hlt
  rw [ht, inv_mul_lt_iff₀ (Nat.cast_pos.mpr G.pos), mul_comm (G.n : ℝ)] at hl'
  exact hl'

lemma triplet_gram_of_signal
    (hsig : ∀ σ : ℝ, 0 < σ → ∃ N : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x : State G)
      (F : TripFamily G r) (a : Index), N ≤ G.n → G.Bipartite →
      Canonical (phys C.K C.K C.W) x → dotR (whole (F.D a) x) (whole (F.D a) x) < σ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x : State G),
      N ≤ G.n → G.Bipartite → Canonical (phys C.K C.K C.W) x →
      0 ≤ tripletLambda r x ∧ tripletLambda r x < ρ * (G.n : ℝ) := by
  have hBpos : (0 : ℝ) < ballBound Δ r := Nat.cast_pos.mpr (ballBound_pos Δ r)
  let ρ' : ℝ := ρ / (6 * (ballBound Δ r : ℝ))
  have hρ' : 0 < ρ' := by unfold ρ'; positivity
  obtain ⟨N, hN⟩ := triplet_family_weight_of_signal hsig hρ'
  refine ⟨N, ?_⟩
  intro G C x hG hB hcan
  obtain ⟨h0, v, hv, hmaj⟩ := gram_dual_majorant (tripletBonds G r) (tripletModes_nonempty G r) x
  refine ⟨h0, hmaj.trans_lt ?_⟩
  choose nb hnb hnb_sum using fun i : Site G => ball_slots i r
  have hsplit :
      (∑ idx : TripletMode G r, ‖overlap v (tripletBonds G r idx x)‖^2) ≤
      ∑ s : Fin 3, 2 * ∑ t : Fin (ballBound Δ r),
        ∑ i : Site G, ‖overlap v (tripOp i (nb i t) (spinToIndex s) x)‖^2 := by
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_le_sum (fun s _ => ?_)
    have h1 : (∑ p : RangePair G r, ‖overlap v (tripletBonds G r (p, s) x)‖^2) ≤
        2 * ∑ p : RangePair G r, ‖overlap v (tripOp p.1.1 p.1.2 (spinToIndex s) x)‖^2 := by
      rw [mul_sum]
      exact sum_le_sum (fun p _ => tripletPair_norm_sq_le p.1.1 p.1.2 s v x)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have h2 : (∑ p : RangePair G r, ‖overlap v (tripOp p.1.1 p.1.2 (spinToIndex s) x)‖^2) =
        ∑ i : Site G, ∑ j ∈ ball r i, ‖overlap v (tripOp i j (spinToIndex s) x)‖^2 := by
      have heq : (∑ p : RangePair G r, ‖overlap v (tripOp p.1.1 p.1.2 (spinToIndex s) x)‖^2) =
          ∑ q : Site G × Site G,
            if q.2 ∈ ball r q.1 then ‖overlap v (tripOp q.1 q.2 (spinToIndex s) x)‖^2 else 0 := by
        rw [← Finset.sum_subtype (univ.filter (fun q : Site G × Site G => q.2 ∈ ball r q.1))
          (fun q => by simp) (fun p => ‖overlap v (tripOp p.1 p.2 (spinToIndex s) x)‖^2)]
        rw [sum_filter]
      rw [heq, Fintype.sum_prod_type]
      refine sum_congr rfl (fun i _ => ?_)
      rw [← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext j
      simp
    rw [h2, sum_comm]
    exact sum_le_sum (fun i _ =>
      hnb_sum i (fun j => ‖overlap v (tripOp i j (spinToIndex s) x)‖^2) (fun _ => sq_nonneg _))
  have hlt :
      (∑ s : Fin 3, 2 * ∑ t : Fin (ballBound Δ r),
        ∑ i : Site G, ‖overlap v (tripOp i (nb i t) (spinToIndex s) x)‖^2) < ρ * (G.n : ℝ) := by
    have hterm (s : Fin 3) (t : Fin (ballBound Δ r)) :
        (∑ i : Site G, ‖overlap v (tripOp i (nb i t) (spinToIndex s) x)‖^2) < ρ' * (G.n : ℝ) :=
      hN C x v id (fun i => nb i t) (spinToIndex s) hG hB hcan hv (fun i => Near.refl r i)
        (fun i => hnb i t)
    have hneB : (univ : Finset (Fin (ballBound Δ r))).Nonempty :=
      ⟨⟨0, ballBound_pos Δ r⟩, mem_univ _⟩
    have hne3 : (univ : Finset (Fin 3)).Nonempty := ⟨0, mem_univ _⟩
    have hinner (s : Fin 3) :
        2 * (∑ t : Fin (ballBound Δ r),
          ∑ i : Site G, ‖overlap v (tripOp i (nb i t) (spinToIndex s) x)‖^2) <
        2 * ((ballBound Δ r : ℝ) * (ρ' * (G.n : ℝ))) := by
      refine mul_lt_mul_of_pos_left ?_ (by norm_num)
      have h := sum_lt_sum_of_nonempty hneB (fun t _ => hterm s t)
      simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using h
    have hout := sum_lt_sum_of_nonempty hne3 (fun s _ => hinner s)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hout
    refine hout.trans_eq ?_
    unfold ρ'
    field_simp [hBpos.ne']
    ring
  exact hsplit.trans_lt hlt

/-- **Theorem B (uniform finite-threshold fixed-range triplet Gram no-go)**.
For every fixed maximum internal graph distance `r`, the largest eigenvalue
`tripletLambda r x` of the full three-component spin-triplet pair Gram matrix
(including equal-spin and nonunitary pairing) obeys `λ_max / V < ρ` uniformly
in the graph, couplings, and half-filled ground state. -/
theorem triplet_gram_bound (Δ R r : ℕ) {l u b w ρ : ℝ}
    (hl : 0 < l) (hb : 0 < b) (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x : State G),
      N ≤ G.n → G.Bipartite → Canonical (phys C.K C.K C.W) x →
      0 ≤ tripletLambda r x ∧ tripletLambda r x < ρ * (G.n : ℝ) :=
  triplet_gram_of_signal (fun _ hσ => triplet_no_large_signal Δ R r hl hb hσ) hρ

/-- **Conditional bridge form of Theorem B**: records explicitly that any
general dressed-scalar `QuietMeans` theorem at charge `2` implies the
fixed-range triplet Gram bound. -/
theorem triplet_gram_of_dressed (Δ R r : ℕ) {l u b w ρ : ℝ}
    (hl : 0 < l) (hb : 0 < b) (hρ : 0 < ρ)
    (hdressed : ∀ r' : ℕ, (dressed Δ r' 2).QuietMeans R l u b w) :
    ∃ N : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x : State G),
      N ≤ G.n → G.Bipartite → Canonical (phys C.K C.K C.W) x →
      0 ≤ tripletLambda r x ∧ tripletLambda r x < ρ * (G.n : ℝ) := by
  have hsig : ∀ σ : ℝ, 0 < σ → ∃ N : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x : State G)
      (F : TripFamily G r) (a : Index), N ≤ G.n → G.Bipartite →
      Canonical (phys C.K C.K C.W) x → dotR (whole (F.D a) x) (whole (F.D a) x) < σ := by
    intro σ hσ
    by_contra! h
    refine triplet_no_start_of_dressed Δ R r (l := l) (u := u) (w := w) hl hb
      (c0 := (σ / 2)^2) (by positivity) hdressed ?_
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
      have h1 : σ / 2 ≤ ‖expect (lineOp (F.D a) m i) z‖ := hD.trans (Complex.re_le_norm _)
      have h2 : (σ / 2)^2 ≤ ‖expect (lineOp (F.D a) m i) z‖^2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      exact h2.trans (single_le_sum (f := fun a' : Index => ‖expect (lineOp (F.D a') m i) z‖^2)
        (fun _ _ => sq_nonneg _) (mem_univ a))
    exact ⟨G, C, x, z, i, F, by omega, hB, hcan, hz, hE', hnorm⟩
  exact triplet_gram_of_signal hsig hρ

/-- **Rayleigh-quotient form of Theorem B**: arbitrary complex spatial and
nonunitary spin-triplet pair wavefunctions supported within graph distance `r`
cannot have macroscopic pairing norm in any half-filled ground state. -/
theorem triplet_form_bound (Δ R r : ℕ) {l u b w ρ : ℝ}
    (hl : 0 < l) (hb : 0 < b) (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x : State G),
      N ≤ G.n → G.Bipartite → Canonical (phys C.K C.K C.W) x →
      ∀ a : TripletMode G r → ℂ,
      let y := ∑ p, a p • (tripletBonds G r p x)
      dotR y y ≤ ρ * (G.n : ℝ) * ∑ p, ‖a p‖^2 := by
  obtain ⟨N, hN⟩ := triplet_gram_bound Δ R r (l := l) (u := u) (w := w) hl hb hρ
  refine ⟨N, ?_⟩
  intro G C x hG hB hcan a
  exact (gram_rayleigh (tripletBonds G r) (tripletModes_nonempty G r) x a).trans
    (mul_le_mul_of_nonneg_right (hN C x hG hB hcan).2.le (by positivity))

lemma canonical_exists_triplet (H : Op G) : ∃ x : State G, Canonical H x := by
  have hcont : Continuous (fun v : State G => dotR v (H v)) :=
    Complex.continuous_re.comp (continuous_overlap_map continuous_id
      H.continuous_of_finiteDimensional)
  obtain ⟨v, hv, hm⟩ := (compact_sector G G.n).exists_isMinOn
    (nonempty_sector (by omega)) hcont.continuousOn
  exact ⟨v, ⟨hv.2, hv.1⟩, fun u h => isMinOn_iff.mp hm u ⟨h.2, h.1⟩⟩

/-- **Asymptotic Theorem B**: along any sequence of bounded-degree bipartite
graphs with `V → ∞`, arbitrary allowed couplings, and all (possibly degenerate)
half-filled ground states, `sup_x λ_max(tripletGram r x) / V → 0`. -/
theorem triplet_gram_limit (r : ℕ) (hl : 0 < l) (hb : 0 < b)
    (G : ℕ → Graph Δ) (C : ∀ n, Couplings (G n) l u b w R)
    (he : ∀ n, (G n).Bipartite) (hG : Tendsto (fun n => (G n).n) atTop atTop) :
    Tendsto (fun n =>
      sSup {y : ℝ | ∃ x : State (G n), Canonical (phys (C n).K (C n).K (C n).W) x ∧
        y = tripletLambda r x} / ((G n).n : ℝ)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨N, hN⟩ := triplet_gram_bound Δ R r (l := l) (u := u) (w := w) hl hb (half_pos hε)
  filter_upwards [hG.eventually (eventually_ge_atTop N)] with n hn
  obtain ⟨x, hx⟩ := canonical_exists_triplet (phys (C n).K (C n).K (C n).W)
  refine normalized_sup_bound (Nat.cast_pos.mpr (G n).pos) hε ⟨_, x, hx, rfl⟩ ?_
  rintro y ⟨z, hz, rfl⟩
  exact (hN (C n) z hn (he n) hz).imp_right (fun h => h.le)

/-! ### General fixed-radius local spin-triplet pure pair families -/

lemma ov_finset_sum {α : Type} (s : Finset α) (u : State G) (f : α → State G) :
    overlap u (∑ a ∈ s, f a) = ∑ a ∈ s, overlap u (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [overlap]
  | insert a s ha ih => rw [sum_insert ha, ov_add, ih, sum_insert ha]

/-- A local spin-triplet pure pair operator supported on `ball r o` with
uniformly bounded coefficients on the three spin-triplet channels. -/
def LocalTriplet (o : Site G) (r : ℕ) (M : ℝ) (A : Op G) : Prop :=
  ∃ coeff : Site G → Site G → Fin 3 → ℂ,
    (∀ u v s, u ∈ ball r o → v ∈ ball r o → ‖coeff u v s‖ ≤ M) ∧
    A = ∑ u ∈ ball r o, ∑ v ∈ ball r o, ∑ s : Fin 3, coeff u v s • tripletPair u v s

/-- Every uniformly bounded fixed-radius local spin-triplet pure pair family
`O : Site G → Op G` has vanishing Gram occupation density `λ_max / V → 0`. -/
theorem local_triplet_gram_bound (Δ R r : ℕ) {l u b w M ρ : ℝ}
    (hl : 0 < l) (hb : 0 < b) (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x : State G)
      (O : Site G → Op G), N ≤ G.n → G.Bipartite → Canonical (phys C.K C.K C.W) x →
      (∀ i, LocalTriplet i r M (O i)) →
      0 ≤ occupation O x ∧ occupation O x < ρ * (G.n : ℝ) := by
  let B : ℝ := ballBound Δ r
  have hB : 0 < B := Nat.cast_pos.mpr (ballBound_pos Δ r)
  let K : ℝ := 18 * B^4 * (M^2 + 1)
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨N, hN⟩ := triplet_family_weight_of_signal
    (fun _ hσ => triplet_no_large_signal Δ R r (l := l) (u := u) (w := w) hl hb hσ)
    (ρ := ρ / K) (by positivity)
  refine ⟨N, ?_⟩
  intro G C x O hG hBip hcan hO
  obtain ⟨h0, v, hv, hmaj⟩ := gram_dual_majorant O (sites_nonempty G) x
  refine ⟨h0, hmaj.trans_lt ?_⟩
  choose nb hnb hnb_sum using fun i : Site G => ball_slots i r
  have hsite (i : Site G) :
      ‖overlap v (O i x)‖^2 ≤
        6 * B^2 * (M^2 + 1) *
          ∑ t1 : Fin (ballBound Δ r), ∑ t2 : Fin (ballBound Δ r), ∑ s : Fin 3,
            ‖overlap v (tripOp (nb i t1) (nb i t2) (spinToIndex s) x)‖^2 := by
    obtain ⟨coeff, hcoeff, hOeq⟩ := hO i
    let idxSet : Finset (Site G × Site G × Fin 3) := (ball r i) ×ˢ ((ball r i) ×ˢ univ)
    have hcard : (idxSet.card : ℝ) ≤ 3 * B^2 := by
      have hbc : ((ball r i).card : ℝ) ≤ B := Nat.cast_le.mpr (ball_card r i)
      simp only [idxSet, card_product, card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
      nlinarith only [hbc, hB]
    have hov : overlap v (O i x) =
        ∑ p ∈ idxSet, coeff p.1 p.2.1 p.2.2 * overlap v (tripletPair p.1 p.2.1 p.2.2 x) := by
      rw [hOeq]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply]
      rw [ov_finset_sum]
      conv_rhs => rw [sum_product]
      refine sum_congr rfl (fun u _ => ?_)
      rw [ov_finset_sum]
      conv_rhs => rw [sum_product]
      refine sum_congr rfl (fun u' _ => ?_)
      rw [ov_finset_sum]
      refine sum_congr rfl (fun s _ => ?_)
      rw [ov_smul]
    rw [hov]
    have hnorm : ‖∑ p ∈ idxSet,
        coeff p.1 p.2.1 p.2.2 * overlap v (tripletPair p.1 p.2.1 p.2.2 x)‖^2 ≤
        (idxSet.card : ℝ) * ∑ p ∈ idxSet,
          ‖coeff p.1 p.2.1 p.2.2 * overlap v (tripletPair p.1 p.2.1 p.2.2 x)‖^2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
      exact sq_sum_le_card_mul_sum_sq
    have hterm :
        (∑ p ∈ idxSet, ‖coeff p.1 p.2.1 p.2.2 * overlap v (tripletPair p.1 p.2.1 p.2.2 x)‖^2) ≤
        2 * (M^2 + 1) * ∑ t1 : Fin (ballBound Δ r), ∑ t2 : Fin (ballBound Δ r), ∑ s : Fin 3,
          ‖overlap v (tripOp (nb i t1) (nb i t2) (spinToIndex s) x)‖^2 := by
      have h1 : (∑ p ∈ idxSet,
            ‖coeff p.1 p.2.1 p.2.2 * overlap v (tripletPair p.1 p.2.1 p.2.2 x)‖^2) ≤
          2 * (M^2 + 1) * ∑ p ∈ idxSet,
            ‖overlap v (tripOp p.1 p.2.1 (spinToIndex p.2.2) x)‖^2 := by
        rw [mul_sum]
        refine sum_le_sum (fun p hp => ?_)
        have hu : p.1 ∈ ball r i := (mem_product.mp hp).1
        have hv' : p.2.1 ∈ ball r i := (mem_product.mp (mem_product.mp hp).2).1
        have hcM : ‖coeff p.1 p.2.1 p.2.2‖^2 ≤ M^2 + 1 := by
          have hcm := pow_le_pow_left₀ (norm_nonneg _) (hcoeff p.1 p.2.1 p.2.2 hu hv') 2
          linarith only [hcm]
        rw [norm_mul, mul_pow]
        have htr := tripletPair_norm_sq_le p.1 p.2.1 p.2.2 v x
        have hstep := mul_le_mul hcM htr (sq_nonneg _) (by positivity)
        linarith only [hstep]
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [sum_product]
      simp_rw [sum_product]
      have houter := hnb_sum i (fun u => ∑ u' ∈ ball r i, ∑ s : Fin 3,
          ‖overlap v (tripOp u u' (spinToIndex s) x)‖^2)
        (fun _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)))
      refine houter.trans (sum_le_sum (fun t1 _ => ?_))
      exact hnb_sum i (fun u' => ∑ s : Fin 3,
          ‖overlap v (tripOp (nb i t1) u' (spinToIndex s) x)‖^2)
        (fun _ => sum_nonneg (fun _ _ => sq_nonneg _))
    have hmul := mul_le_mul hcard hterm (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
    exact hnorm.trans (hmul.trans_eq (by ring))
  have htotal : (∑ i : Site G, ‖overlap v (O i x)‖^2) ≤
      6 * B^2 * (M^2 + 1) *
        ∑ t1 : Fin (ballBound Δ r), ∑ t2 : Fin (ballBound Δ r), ∑ s : Fin 3,
          ∑ i : Site G, ‖overlap v (tripOp (nb i t1) (nb i t2) (spinToIndex s) x)‖^2 := by
    refine (sum_le_sum (fun i _ => hsite i)).trans ?_
    rw [← mul_sum]
    apply le_of_eq
    congr 1
    rw [sum_comm]
    refine sum_congr rfl (fun t1 _ => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun t2 _ => ?_)
    rw [sum_comm]
  have hlt :
      (∑ t1 : Fin (ballBound Δ r), ∑ t2 : Fin (ballBound Δ r), ∑ s : Fin 3,
        ∑ i : Site G, ‖overlap v (tripOp (nb i t1) (nb i t2) (spinToIndex s) x)‖^2) <
      3 * B^2 * ((ρ / K) * (G.n : ℝ)) := by
    have hneB : (univ : Finset (Fin (ballBound Δ r))).Nonempty :=
      ⟨⟨0, ballBound_pos Δ r⟩, mem_univ _⟩
    have hne3 : (univ : Finset (Fin 3)).Nonempty := ⟨0, mem_univ _⟩
    have h1 (t1 t2 : Fin (ballBound Δ r)) :
        (∑ s : Fin 3, ∑ i : Site G, ‖overlap v (tripOp (nb i t1) (nb i t2) (spinToIndex s) x)‖^2) <
          3 * ((ρ / K) * (G.n : ℝ)) := by
      have h := sum_lt_sum_of_nonempty hne3 (fun s _ =>
        hN C x v (fun i => nb i t1) (fun i => nb i t2) (spinToIndex s)
          hG hBip hcan hv (fun i => hnb i t1) (fun i => hnb i t2))
      simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using h
    have h2 (t1 : Fin (ballBound Δ r)) :
        (∑ t2 : Fin (ballBound Δ r), ∑ s : Fin 3,
          ∑ i : Site G, ‖overlap v (tripOp (nb i t1) (nb i t2) (spinToIndex s) x)‖^2) <
          B * (3 * ((ρ / K) * (G.n : ℝ))) := by
      have h := sum_lt_sum_of_nonempty hneB (fun t2 _ => h1 t1 t2)
      simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, B] using h
    have h3 := sum_lt_sum_of_nonempty hneB (fun t1 _ => h2 t1)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, B] at h3
    linarith only [h3]
  have hfin := mul_lt_mul_of_pos_left hlt (by positivity : 0 < 6 * B^2 * (M^2 + 1))
  refine htotal.trans_lt (hfin.trans_eq ?_)
  unfold K
  field_simp [hB.ne', (show (0 : ℝ) < M^2 + 1 by positivity).ne']
  ring

theorem local_triplet_gram_limit (r : ℕ) {M : ℝ} (hl : 0 < l) (hb : 0 < b)
    (G : ℕ → Graph Δ) (C : ∀ n, Couplings (G n) l u b w R)
    (x : ∀ n, State (G n)) (O : ∀ n, Site (G n) → Op (G n))
    (hn : Tendsto (fun n => (G n).n) atTop atTop) (he : ∀ n, (G n).Bipartite)
    (hg : ∀ n, Canonical (phys (C n).K (C n).K (C n).W) (x n))
    (hO : ∀ n i, LocalTriplet i r M (O n i)) :
    Tendsto (fun n => occupation (O n) (x n) / ((G n).n : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := local_triplet_gram_bound Δ R r (l := l) (u := u) (w := w) (M := M) hl hb hε
  filter_upwards [hn.eventually (eventually_ge_atTop N)] with n hn'
  have ⟨h0, hlt⟩ := hN (C n) (x n) (O n) hn' (he n) (hg n) (hO n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg h0 (Nat.cast_nonneg _)),
    div_lt_iff₀ (Nat.cast_pos.mpr (G n).pos)]
  exact hlt

/-! ### Operator-norm bounded local spin-triplet pure pair families -/

lemma tripletPair_antisymm (x y : Site G) (s : Fin 3) :
    tripletPair y x s = -tripletPair x y s := by
  fin_cases s
  · change ann (x, 0) * ann (y, 0) = -(ann (y, 0) * ann (x, 0))
    exact swap_ann_ann _ _
  · change ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ann (x, 1) * ann (y, 0) + ann (x, 0) * ann (y, 1)) =
      -(((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ann (y, 1) * ann (x, 0) + ann (y, 0) * ann (x, 1)))
    rw [swap_ann_ann (x, 1) (y, 0), swap_ann_ann (x, 0) (y, 1)]
    module
  · change ann (x, 1) * ann (y, 1) = -(ann (y, 1) * ann (x, 1))
    exact swap_ann_ann _ _

def emptyVac (G : Graph Δ) : State G := basisVector ∅

lemma emptyVac_overlap : overlap (emptyVac G) (emptyVac G) = 1 := by
  simp [emptyVac, basisVector, overlap]

lemma ann_emptyVac (m : Mode G) : ann m (emptyVac G) = 0 := by
  funext S
  simp [ann_eval, emptyVac, basisVector]

lemma ann_cre_emptyVac (m n : Mode G) :
    ann m (cre n (emptyVac G)) = (if m = n then (1 : ℂ) else 0) • emptyVac G := by
  have h := DFunLike.congr_fun (swap_ann_cre m n) (emptyVac G)
  simp only [LinearMap.add_apply, mul_apply_eq_comp, ann_emptyVac, map_zero, add_zero] at h
  rw [h]
  split_ifs <;> simp

lemma ann_ann_cre_cre_emptyVac (m1 m2 m3 m4 : Mode G) :
    ann m1 (ann m2 (cre m3 (cre m4 (emptyVac G)))) =
      ((if m2 = m3 ∧ m1 = m4 then (1 : ℂ) else 0) -
       (if m2 = m4 ∧ m1 = m3 then (1 : ℂ) else 0)) • emptyVac G := by
  have h1 := DFunLike.congr_fun (swap_ann_cre m2 m3) (cre m4 (emptyVac G))
  simp only [LinearMap.add_apply, mul_apply_eq_comp] at h1
  have h2 : ann m2 (cre m3 (cre m4 (emptyVac G))) =
      (if m2 = m3 then cre m4 (emptyVac G) else 0) -
      cre m3 (ann m2 (cre m4 (emptyVac G))) := by
    have := eq_sub_of_add_eq h1
    rw [this]
    split_ifs <;> simp
  rw [h2, map_sub, ann_cre_emptyVac, map_smul, map_smul, ann_cre_emptyVac]
  have hf : ann m1 (if m2 = m3 then cre m4 (emptyVac G) else 0) =
      (if m2 = m3 ∧ m1 = m4 then (1 : ℂ) else 0) • emptyVac G := by
    by_cases h23 : m2 = m3
    · rw [ite_eq_left h23, ann_cre_emptyVac]
      by_cases h14 : m1 = m4
      · rw [ite_eq_left h14, ite_eq_left ⟨h23, h14⟩]
      · rw [ite_eq_right h14, ite_eq_right (fun h => h14 h.2)]
    · rw [ite_eq_right h23, map_zero, ite_eq_right (fun h => h23 h.1), zero_smul]
  have hg : (if m2 = m4 then (1 : ℂ) else 0) • ((if m1 = m3 then (1 : ℂ) else 0) • emptyVac G) =
      (if m2 = m4 ∧ m1 = m3 then (1 : ℂ) else 0) • emptyVac G := by
    by_cases h24 : m2 = m4
    · rw [ite_eq_left h24, one_smul]
      by_cases h13 : m1 = m3
      · rw [ite_eq_left h13, ite_eq_left ⟨h24, h13⟩]
      · rw [ite_eq_right h13, ite_eq_right (fun h => h13 h.2)]
    · rw [ite_eq_right h24, zero_smul, ite_eq_right (fun h => h24 h.1), zero_smul]
  rw [hf, hg, ← sub_smul]

/-- Any spin-triplet pure pair operator supported on `ball r o` of operator norm at most `1`,
with no assumption on how its expansion coefficients are bounded. -/
def LocalTripletUnit (o : Site G) (r : ℕ) (A : Op G) : Prop :=
  OpBound A 1 ∧ ∃ coeff : Site G → Site G → Fin 3 → ℂ,
    A = ∑ u ∈ ball r o, ∑ v ∈ ball r o, ∑ s : Fin 3, coeff u v s • tripletPair u v s

lemma LocalTripletUnit.to_localTriplet {o : Site G} {A : Op G}
    (h : LocalTripletUnit o r A) : LocalTriplet o r 1 A := by
  rcases h with ⟨hA, coeff, hAeq⟩
  let a : Site G → Site G → Fin 3 → ℂ := fun u v s => (2 : ℂ)⁻¹ * (coeff u v s - coeff v u s)
  have ha_anti (u v : Site G) (s : Fin 3) : a v u s = -a u v s := by
    unfold a; ring
  have hA_a : A = ∑ u ∈ ball r o, ∑ v ∈ ball r o, ∑ s : Fin 3, a u v s • tripletPair u v s := by
    have hflip : A = ∑ u ∈ ball r o, ∑ v ∈ ball r o, ∑ s : Fin 3,
        (-coeff v u s) • tripletPair u v s := by
      rw [hAeq, sum_comm]
      refine sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => sum_congr rfl (fun s _ => ?_)))
      rw [tripletPair_antisymm u v s, smul_neg, ← neg_smul]
    have hadd : (2 : ℂ) • A = ∑ u ∈ ball r o, ∑ v ∈ ball r o, ∑ s : Fin 3,
        (coeff u v s - coeff v u s) • tripletPair u v s := by
      calc
        (2 : ℂ) • A = A + A := by module
        _ = (∑ u ∈ ball r o, ∑ v ∈ ball r o, ∑ s : Fin 3, coeff u v s • tripletPair u v s) +
            (∑ u ∈ ball r o, ∑ v ∈ ball r o, ∑ s : Fin 3, (-coeff v u s) • tripletPair u v s) := by
          conv_lhs => lhs; rw [hAeq]
          conv_lhs => rhs; rw [hflip]
        _ = ∑ u ∈ ball r o, ∑ v ∈ ball r o, ∑ s : Fin 3,
            (coeff u v s - coeff v u s) • tripletPair u v s := by
          simp only [← sum_add_distrib, ← add_smul, sub_eq_add_neg]
    calc
      A = (2 : ℂ)⁻¹ • ((2 : ℂ) • A) := by rw [smul_smul]; norm_num
      _ = ∑ u ∈ ball r o, ∑ v ∈ ball r o, ∑ s : Fin 3, a u v s • tripletPair u v s := by
        rw [hadd]
        simp only [Finset.smul_sum, smul_smul, a]
  refine ⟨a, ?_, hA_a⟩
  intro u v s hu hv
  by_cases huv : u = v
  · subst huv; simp [a]
  · have hprobe (m3 m4 : Mode G) : ‖overlap (emptyVac G) (A (cre m3 (cre m4 (emptyVac G))))‖ ≤ 1 := by
      have hlen_vac : stateLength (emptyVac G) = 1 := length_one emptyVac_overlap
      have hlen_psi : stateLength (cre m3 (cre m4 (emptyVac G))) ≤ 1 := by
        have h1 : dotR (cre m3 (cre m4 (emptyVac G))) (cre m3 (cre m4 (emptyVac G))) ≤ 1 :=
          ((cre_contract m3 _).trans (cre_contract m4 _)).trans
            (normalized_dot emptyVac_overlap).le
        rw [← length_sq] at h1
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq (length_nonneg _), Real.sqrt_one] at h2
      have hlen_A : stateLength (A (cre m3 (cre m4 (emptyVac G)))) ≤ 1 :=
        (hA _).trans (by rw [one_mul]; exact hlen_psi)
      exact (norm_overlap_le _ _).trans (by rw [hlen_vac, one_mul]; exact hlen_A)
    have heval (m3 m4 : Mode G) :
        overlap (emptyVac G) (A (cre m3 (cre m4 (emptyVac G)))) =
          ∑ u' ∈ ball r o, ∑ v' ∈ ball r o, ∑ s' : Fin 3,
            a u' v' s' * overlap (emptyVac G) (tripletPair u' v' s' (cre m3 (cre m4 (emptyVac G)))) := by
      rw [hA_a]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply]
      rw [ov_finset_sum]
      refine sum_congr rfl (fun u' _ => ?_)
      rw [ov_finset_sum]
      refine sum_congr rfl (fun v' _ => ?_)
      rw [ov_finset_sum]
      refine sum_congr rfl (fun s' _ => ?_)
      rw [ov_smul]
    have hov_mode (m1 m2 m3 m4 : Mode G) :
        overlap (emptyVac G) ((ann m1 * ann m2) (cre m3 (cre m4 (emptyVac G)))) =
          (if m2 = m3 ∧ m1 = m4 then (1 : ℂ) else 0) -
          (if m2 = m4 ∧ m1 = m3 then (1 : ℂ) else 0) := by
      rw [mul_apply_eq_comp, ann_ann_cre_cre_emptyVac, ov_smul, emptyVac_overlap, mul_one]
    fin_cases s
    · have hval : overlap (emptyVac G) (A (cre (u, 0) (cre (v, 0) (emptyVac G)))) =
          (2 : ℂ) * a u v 0 := by
        rw [heval]
        have hinner (u' v' : Site G) :
            (∑ s' : Fin 3, a u' v' s' *
              overlap (emptyVac G) (tripletPair u' v' s' (cre (u, 0) (cre (v, 0) (emptyVac G))))) =
            a u' v' 0 * ((if u' = u ∧ v' = v then (1 : ℂ) else 0) -
              (if u' = v ∧ v' = u then (1 : ℂ) else 0)) := by
          rw [Fin.sum_univ_three]
          have h0 : overlap (emptyVac G) (tripletPair u' v' 0 (cre (u, 0) (cre (v, 0) (emptyVac G)))) =
              (if u' = u ∧ v' = v then (1 : ℂ) else 0) -
              (if u' = v ∧ v' = u then (1 : ℂ) else 0) := by
            simpa [tripletPair, Prod.mk.injEq] using hov_mode (v', 0) (u', 0) (u, 0) (v, 0)
          have h1 : overlap (emptyVac G) (tripletPair u' v' 1 (cre (u, 0) (cre (v, 0) (emptyVac G)))) = 0 := by
            change overlap (emptyVac G) ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
              (ann (v', 1) * ann (u', 0) + ann (v', 0) * ann (u', 1))) (cre (u, 0) (cre (v, 0) (emptyVac G)))) = 0
            rw [LinearMap.smul_apply, LinearMap.add_apply, ov_smul, ov_add, hov_mode, hov_mode]
            simp
          have h2 : overlap (emptyVac G) (tripletPair u' v' 2 (cre (u, 0) (cre (v, 0) (emptyVac G)))) = 0 := by
            simpa [tripletPair, Prod.mk.injEq] using hov_mode (v', 1) (u', 1) (u, 0) (v, 0)
          rw [h0, h1, h2]
          ring
        simp_rw [hinner, mul_sub, sum_sub_distrib]
        have hs1 : (∑ u' ∈ ball r o, ∑ v' ∈ ball r o,
            a u' v' 0 * if u' = u ∧ v' = v then (1 : ℂ) else 0) = a u v 0 := by
          rw [sum_eq_single u]
          · rw [sum_eq_single v]
            · simp
            · intro v' _ hne; simp [hne]
            · intro hnot; exact absurd hv hnot
          · intro u' _ hne; simp [hne]
          · intro hnot; exact absurd hu hnot
        have hs2 : (∑ u' ∈ ball r o, ∑ v' ∈ ball r o,
            a u' v' 0 * if u' = v ∧ v' = u then (1 : ℂ) else 0) = a v u 0 := by
          rw [sum_eq_single v]
          · rw [sum_eq_single u]
            · simp
            · intro v' _ hne; simp [hne]
            · intro hnot; exact absurd hu hnot
          · intro u' _ hne; simp [hne]
          · intro hnot; exact absurd hv hnot
        rw [hs1, hs2, ha_anti u v 0]
        ring
      have hb := hprobe (u, 0) (v, 0)
      rw [hval, norm_mul, Complex.norm_ofNat] at hb
      change ‖a u v 0‖ ≤ 1
      linarith only [hb, norm_nonneg (a u v 0)]
    · have hval : overlap (emptyVac G) (A (cre (u, 0) (cre (v, 1) (emptyVac G)))) =
          ((Real.sqrt 2 : ℝ) : ℂ) * a u v 1 := by
        rw [heval]
        have hinner (u' v' : Site G) :
            (∑ s' : Fin 3, a u' v' s' *
              overlap (emptyVac G) (tripletPair u' v' s' (cre (u, 0) (cre (v, 1) (emptyVac G))))) =
            a u' v' 1 * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
              ((if u' = u ∧ v' = v then (1 : ℂ) else 0) -
               (if u' = v ∧ v' = u then (1 : ℂ) else 0))) := by
          rw [Fin.sum_univ_three]
          have h0 : overlap (emptyVac G) (tripletPair u' v' 0 (cre (u, 0) (cre (v, 1) (emptyVac G)))) = 0 := by
            simpa [tripletPair, Prod.mk.injEq] using hov_mode (v', 0) (u', 0) (u, 0) (v, 1)
          have h1 : overlap (emptyVac G) (tripletPair u' v' 1 (cre (u, 0) (cre (v, 1) (emptyVac G)))) =
              ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                ((if u' = u ∧ v' = v then (1 : ℂ) else 0) -
                 (if u' = v ∧ v' = u then (1 : ℂ) else 0)) := by
            change overlap (emptyVac G) ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
              (ann (v', 1) * ann (u', 0) + ann (v', 0) * ann (u', 1))) (cre (u, 0) (cre (v, 1) (emptyVac G)))) = _
            rw [LinearMap.smul_apply, LinearMap.add_apply, ov_smul, ov_add, hov_mode, hov_mode]
            simp [Prod.mk.injEq]
            ring
          have h2 : overlap (emptyVac G) (tripletPair u' v' 2 (cre (u, 0) (cre (v, 1) (emptyVac G)))) = 0 := by
            simpa [tripletPair, Prod.mk.injEq] using hov_mode (v', 1) (u', 1) (u, 0) (v, 1)
          rw [h0, h1, h2]
          ring
        simp_rw [hinner]
        have hpull : (∑ u' ∈ ball r o, ∑ v' ∈ ball r o,
            a u' v' 1 * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
              ((if u' = u ∧ v' = v then (1 : ℂ) else 0) -
               (if u' = v ∧ v' = u then (1 : ℂ) else 0)))) =
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (a u v 1 - a v u 1) := by
          have hrw : (∑ u' ∈ ball r o, ∑ v' ∈ ball r o,
              a u' v' 1 * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                ((if u' = u ∧ v' = v then (1 : ℂ) else 0) -
                 (if u' = v ∧ v' = u then (1 : ℂ) else 0)))) =
              ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                ((∑ u' ∈ ball r o, ∑ v' ∈ ball r o,
                    a u' v' 1 * if u' = u ∧ v' = v then (1 : ℂ) else 0) -
                 (∑ u' ∈ ball r o, ∑ v' ∈ ball r o,
                    a u' v' 1 * if u' = v ∧ v' = u then (1 : ℂ) else 0)) := by
            rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib]
            refine sum_congr rfl (fun u' _ => ?_)
            rw [Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib]
            refine sum_congr rfl (fun v' _ => by ring)
          rw [hrw]
          congr 1
          have hs1 : (∑ u' ∈ ball r o, ∑ v' ∈ ball r o,
              a u' v' 1 * if u' = u ∧ v' = v then (1 : ℂ) else 0) = a u v 1 := by
            rw [sum_eq_single u]
            · rw [sum_eq_single v]
              · simp
              · intro v' _ hne; simp [hne]
              · intro hnot; exact absurd hv hnot
            · intro u' _ hne; simp [hne]
            · intro hnot; exact absurd hu hnot
          have hs2 : (∑ u' ∈ ball r o, ∑ v' ∈ ball r o,
              a u' v' 1 * if u' = v ∧ v' = u then (1 : ℂ) else 0) = a v u 1 := by
            rw [sum_eq_single v]
            · rw [sum_eq_single u]
              · simp
              · intro v' _ hne; simp [hne]
              · intro hnot; exact absurd hu hnot
            · intro u' _ hne; simp [hne]
            · intro hnot; exact absurd hv hnot
          rw [hs1, hs2]
        rw [hpull, ha_anti u v 1]
        have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
        have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
          rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
            Complex.ofReal_ofNat]
        calc
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (a u v 1 - -a u v 1)
          _ = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * 2) * a u v 1 := by ring
          _ = ((Real.sqrt 2 : ℝ) : ℂ) * a u v 1 := by
            congr 1; field_simp [hs]; exact hsq.symm
      have hb := hprobe (u, 0) (v, 1)
      rw [hval, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg 2)] at hb
      have hge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have h1 : ‖a u v 1‖ ≤ Real.sqrt 2 * ‖a u v 1‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hge1
      exact h1.trans hb
    · have hval : overlap (emptyVac G) (A (cre (u, 1) (cre (v, 1) (emptyVac G)))) =
          (2 : ℂ) * a u v 2 := by
        rw [heval]
        have hinner (u' v' : Site G) :
            (∑ s' : Fin 3, a u' v' s' *
              overlap (emptyVac G) (tripletPair u' v' s' (cre (u, 1) (cre (v, 1) (emptyVac G))))) =
            a u' v' 2 * ((if u' = u ∧ v' = v then (1 : ℂ) else 0) -
              (if u' = v ∧ v' = u then (1 : ℂ) else 0)) := by
          rw [Fin.sum_univ_three]
          have h0 : overlap (emptyVac G) (tripletPair u' v' 0 (cre (u, 1) (cre (v, 1) (emptyVac G)))) = 0 := by
            simpa [tripletPair, Prod.mk.injEq] using hov_mode (v', 0) (u', 0) (u, 1) (v, 1)
          have h1 : overlap (emptyVac G) (tripletPair u' v' 1 (cre (u, 1) (cre (v, 1) (emptyVac G)))) = 0 := by
            change overlap (emptyVac G) ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
              (ann (v', 1) * ann (u', 0) + ann (v', 0) * ann (u', 1))) (cre (u, 1) (cre (v, 1) (emptyVac G)))) = 0
            rw [LinearMap.smul_apply, LinearMap.add_apply, ov_smul, ov_add, hov_mode, hov_mode]
            simp
          have h2 : overlap (emptyVac G) (tripletPair u' v' 2 (cre (u, 1) (cre (v, 1) (emptyVac G)))) =
              (if u' = u ∧ v' = v then (1 : ℂ) else 0) -
              (if u' = v ∧ v' = u then (1 : ℂ) else 0) := by
            simpa [tripletPair, Prod.mk.injEq] using hov_mode (v', 1) (u', 1) (u, 1) (v, 1)
          rw [h0, h1, h2]
          ring
        simp_rw [hinner, mul_sub, sum_sub_distrib]
        have hs1 : (∑ u' ∈ ball r o, ∑ v' ∈ ball r o,
            a u' v' 2 * if u' = u ∧ v' = v then (1 : ℂ) else 0) = a u v 2 := by
          rw [sum_eq_single u]
          · rw [sum_eq_single v]
            · simp
            · intro v' _ hne; simp [hne]
            · intro hnot; exact absurd hv hnot
          · intro u' _ hne; simp [hne]
          · intro hnot; exact absurd hu hnot
        have hs2 : (∑ u' ∈ ball r o, ∑ v' ∈ ball r o,
            a u' v' 2 * if u' = v ∧ v' = u then (1 : ℂ) else 0) = a v u 2 := by
          rw [sum_eq_single v]
          · rw [sum_eq_single u]
            · simp
            · intro v' _ hne; simp [hne]
            · intro hnot; exact absurd hu hnot
          · intro u' _ hne; simp [hne]
          · intro hnot; exact absurd hv hnot
        rw [hs1, hs2, ha_anti u v 2]
        ring
      have hb := hprobe (u, 1) (v, 1)
      rw [hval, norm_mul, Complex.norm_ofNat] at hb
      change ‖a u v 2‖ ≤ 1
      linarith only [hb, norm_nonneg (a u v 2)]

/-- Every fixed-radius local spin-triplet pure pair family of operator norm at
most `1` has vanishing Gram occupation density `λ_max / V → 0` uniformly, with
no separate bound on expansion coefficients. -/
theorem local_triplet_unit_gram_bound (Δ R r : ℕ) {l u b w ρ : ℝ}
    (hl : 0 < l) (hb : 0 < b) (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x : State G)
      (O : Site G → Op G), N ≤ G.n → G.Bipartite → Canonical (phys C.K C.K C.W) x →
      (∀ i, LocalTripletUnit i r (O i)) →
      0 ≤ occupation O x ∧ occupation O x < ρ * (G.n : ℝ) := by
  obtain ⟨N, hN⟩ := local_triplet_gram_bound Δ R r (l := l) (u := u) (w := w) (M := 1) hl hb hρ
  exact ⟨N, fun C x O hG hB hcan hO => hN C x O hG hB hcan (fun i => (hO i).to_localTriplet)⟩

theorem local_triplet_unit_gram_limit (r : ℕ) (hl : 0 < l) (hb : 0 < b)
    (G : ℕ → Graph Δ) (C : ∀ n, Couplings (G n) l u b w R)
    (x : ∀ n, State (G n)) (O : ∀ n, Site (G n) → Op (G n))
    (hn : Tendsto (fun n => (G n).n) atTop atTop) (he : ∀ n, (G n).Bipartite)
    (hg : ∀ n, Canonical (phys (C n).K (C n).K (C n).W) (x n))
    (hO : ∀ n i, LocalTripletUnit i r (O n i)) :
    Tendsto (fun n => occupation (O n) (x n) / ((G n).n : ℝ)) atTop (𝓝 0) :=
  local_triplet_gram_limit r (M := 1) hl hb G C x O hn he hg
    (fun n i => (hO n i).to_localTriplet)

#print axioms triplet_gram_bound
#print axioms triplet_gram_of_dressed
#print axioms triplet_form_bound
#print axioms triplet_gram_limit
#print axioms local_triplet_gram_bound
#print axioms local_triplet_gram_limit
#print axioms local_triplet_unit_gram_bound
#print axioms local_triplet_unit_gram_limit
end Hubbard.GraphPair.Reflect.Extended.Triplet
