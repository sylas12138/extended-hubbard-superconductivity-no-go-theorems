module
public import NoGo.PureDominated
@[expose] public section

/-! # Theorem B: No macroscopic local pure-annihilation spin-singlet order

This connects the uniform domination theorem for arbitrary spin-SU(2)-scalar
pure 2p-annihilators (`pure_dominated`) to the Gram matrix occupation theorems
(`dominated_uniform`, `dominated_limit`, `gram_rayleigh`) for the extended
half-filled Hubbard model with arbitrary orbital Peierls flux and finite-range
uniformly positive-definite centered charge interaction.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended
open Matrix Finset Filter Rotation
open scoped Topology ComplexOrder
variable {Δ p r R : ℕ} {G : Graph Δ} {l u b w : ℝ}
variable {B : Finset (Site G)} {o : Site G} {A C : Op G}

/-- A local spin-SU(2)-scalar pure 2p-electron annihilation operator supported
in the radius-r ball around center o, with operator norm at most 1. -/
structure PureSinglet (o : Site G) (p r : ℕ) (A : Op G) : Prop where
  pure : Pure (ball r o) (2 * p) A
  scalar : SpinScalar A
  bound : OpBound A 1

/-! ## Closure properties and concrete physical examples (incl. charge-4e quartets) -/

lemma Pure.ann {i : Site G} (hi : i ∈ B) (s : Spin) : Pure B 1 (ann (i, s)) := by
  simpa only [one_mul] using Pure.letter (B := B) ⟨i, hi⟩ s Pure.unit

lemma Pure.mul {m n : ℕ} (ha : Pure B m A) (hc : Pure B n C) : Pure B (m + n) (A * C) := by
  induction hc with
  | unit => rw [mul_one]; exact ha
  | zero k => rw [mul_zero]; exact .zero _
  | add _ _ ih1 ih2 => rw [mul_add]; exact ih1.add ih2
  | scale z _ ih => rw [mul_smul_comm]; exact .scale z ih
  | letter i s _ ih => rw [← mul_assoc]; exact .letter i s ih

lemma Pure.of_singletBond {i j : Site G} (hi : i ∈ B) (hj : j ∈ B) :
    Pure B 2 (singletBond i j) := by
  unfold singletBond
  exact (((Pure.ann hj 1).mul (Pure.ann hi 0)).sub
    ((Pure.ann hj 0).mul (Pure.ann hi 1))).scale (1 / 2)

lemma Pure.of_packet {f : Orbital G} (hf : OnBall o r f) (s : Spin) :
    Pure (ball r o) 1 (packet f s) := by
  unfold packet
  refine Pure.sum (fun i => ?_)
  by_cases hi : i ∈ ball r o
  · exact (Pure.ann hi s).scale (f i)
  · rw [hf.outside i (mt mem_ball.mpr hi), zero_smul]
    exact .zero 1

lemma Pure.of_channel {f g : Orbital G} (hf : OnBall o r f) (hg : OnBall o r g) :
    Pure (ball r o) 2 (channel f g) :=
  (Pure.of_packet hg 1).mul (Pure.of_packet hf 0)

lemma Pure.of_signal {f : Fin p → Orbital G} (hf : ∀ a, OnBall o r (f a)) :
    Pure (ball r o) (2 * p) (signal f) := by
  induction p with
  | zero =>
    have h1 : signal f = 1 := by simp [signal, channelWord]
    rw [h1, Nat.mul_zero]
    exact Pure.unit
  | succ p ih =>
    unfold signal
    rw [channelWord_succ]
    change Pure (ball r o) (2 * (p + 1)) (channel (f 0) (f 0) * signal (fun a => f a.succ))
    have h := (Pure.of_channel (hf 0) (hf 0)).mul (ih (fun a => hf a.succ))
    simpa only [show 2 + 2 * p = 2 * (p + 1) by omega] using h

lemma PureSinglet.zero (o : Site G) (p r : ℕ) : PureSinglet o p r (0 : Op G) := by
  refine ⟨.zero _, SpinScalar.zero, ?_⟩
  intro x
  rw [LinearMap.zero_apply, length_zero, one_mul]
  exact length_nonneg _

lemma PureSinglet.scale (hA : PureSinglet o p r A) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    PureSinglet o p r (z • A) :=
  ⟨hA.pure.scale z, hA.scalar.scale z, (hA.bound.smul z).mono (by simpa using hz)⟩

lemma PureSinglet.mul {q : ℕ} (hA : PureSinglet o p r A) (hC : PureSinglet o q r C) :
    PureSinglet o (p + q) r (A * C) := by
  refine ⟨?_, hA.scalar.mul hC.scalar, (hA.bound.mul hC.bound zero_le_one).mono (by norm_num)⟩
  simpa only [show 2 * p + 2 * q = 2 * (p + q) by omega] using hA.pure.mul hC.pure

lemma PureSinglet.of_signal {f : Fin p → Orbital G} (hf : ∀ a, OnBall o r (f a)) :
    PureSinglet o p r (signal f) :=
  ⟨Pure.of_signal hf, SpinScalar.signal f, (signal_unit hf).bnd⟩

lemma PureSinglet.of_singletBond {i j : Site G} (hi : i ∈ ball r o) (hj : j ∈ ball r o) :
    PureSinglet o 1 r (singletBond i j) := by
  refine ⟨Pure.of_singletBond hi hj, SpinScalar.singletBond i j, ?_⟩
  have h1 : OpBound (ann (j, 1) * ann (i, 0)) 1 :=
    SpinBound.unit ((ann_contract _).mul (ann_contract _))
  have h2 : OpBound (ann (j, 0) * ann (i, 1)) 1 :=
    SpinBound.unit ((ann_contract _).mul (ann_contract _))
  unfold singletBond
  exact ((h1.sub h2).smul (1 / 2 : ℂ)).mono (by norm_num)

/-- Every product of two singlet bonds inside the radius-r ball is an admissible
charge-4e (p = 2) local spin-SU(2)-scalar pure annihilator. -/
lemma PureSinglet.of_quartet {i j k l : Site G}
    (hi : i ∈ ball r o) (hj : j ∈ ball r o) (hk : k ∈ ball r o) (hl : l ∈ ball r o) :
    PureSinglet o 2 r (singletBond i j * singletBond k l) :=
  (PureSinglet.of_singletBond hi hj).mul (PureSinglet.of_singletBond hk hl)

/-! ## Gram matrix entry identification and canonical ground-state existence -/

lemma gram_entry_dag (O : Site G → Op G) (x : State G) (i j : Site G) :
    gram O x i j = overlap x ((dag (O i) * O j) x) := by
  simp [gram, mul_apply_eq_comp, dag_ov]

lemma canonical_exists_phys (H : Op G) : ∃ x : State G, Canonical H x := by
  have hcont : Continuous (fun v : State G => dotR v (H v)) :=
    Complex.continuous_re.comp (continuous_overlap_map continuous_id
      H.continuous_of_finiteDimensional)
  obtain ⟨v, hv, hm⟩ := (compact_sector G G.n).exists_isMinOn
    (nonempty_sector (by omega)) hcont.continuousOn
  exact ⟨v, ⟨hv.2, hv.1⟩, fun u h => isMinOn_iff.mp hm u ⟨h.2, h.1⟩⟩

/-! ## Theorem B: Uniform Gram bounds and macroscopic occupation limits -/

/-- Theorem B in its uniform finite-threshold form: for fixed Δ, p ≥ 1, radius r,
interaction range R and coupling bounds, the largest eigenvalue of the Gram matrix
G_{ij} = ⟨O_i† O_j⟩ satisfies 0 ≤ λ_max(G) < ε V uniformly over all connected
bipartite graphs of size V ≥ N, all canonical half-filled ground states, and all
families of local spin-SU(2)-scalar pure 2p-annihilators of norm at most 1. -/
theorem pure_eigenvalue_bound (Δ p r R : ℕ) {l u b w ε : ℝ}
    (hl : 0 < l) (hb : 0 < b) (hp : 0 < p) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x : State G)
      (O : Site G → Op G), N ≤ G.n → G.Bipartite →
      Canonical (phys C.K C.K C.W) x → (∀ i, PureSinglet i p r (O i)) →
      0 ≤ occupation O x ∧ occupation O x < ε * (G.n : ℝ) := by
  obtain ⟨D, hD, hdom⟩ := pure_dominated Δ p r
  obtain ⟨N, hN⟩ := dominated_uniform Δ p r R (u := u) (w := w) hl hb hp hD hε
  refine ⟨N, ?_⟩
  intro G C x O hG he hg hO
  refine ⟨(gram_dual_majorant O (sites_nonempty G) x).1, ?_⟩
  exact hN C x O hG he hg (fun i =>
    hdom i (O i) (hO i).pure (hO i).scalar (contract_of_bound (hO i).bound))

/-- Unbundled form of Theorem B, displaying the pure-annihilator, SU(2)-scalar,
and unit-norm hypotheses explicitly. -/
theorem pure_uniform (Δ p r R : ℕ) {l u b w ε : ℝ}
    (hl : 0 < l) (hb : 0 < b) (hp : 0 < p) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x : State G)
      (O : Site G → Op G), N ≤ G.n → G.Bipartite →
      Canonical (phys C.K C.K C.W) x →
      (∀ i, Pure (ball r i) (2 * p) (O i)) →
      (∀ i, SpinScalar (O i)) →
      (∀ i, OpBound (O i) 1) →
      0 ≤ occupation O x ∧ occupation O x < ε * (G.n : ℝ) := by
  obtain ⟨N, hN⟩ := pure_eigenvalue_bound Δ p r R (u := u) (w := w) hl hb hp hε
  exact ⟨N, fun C x O hG he hg hp' hs' hb' =>
    hN C x O hG he hg (fun i => ⟨hp' i, hs' i, hb' i⟩)⟩

/-- Rayleigh-quotient / arbitrary superposition form of Theorem B: for any
complex spatial weights a : Site G → ℂ, ‖∑_i a_i O_i x‖² ≤ ε V ∑_i |a_i|². -/
theorem pure_form_bound (Δ p r R : ℕ) {l u b w ε : ℝ}
    (hl : 0 < l) (hb : 0 < b) (hp : 0 < p) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x : State G)
      (O : Site G → Op G), N ≤ G.n → G.Bipartite →
      Canonical (phys C.K C.K C.W) x → (∀ i, PureSinglet i p r (O i)) →
      ∀ a : Site G → ℂ,
        let y := ∑ i, a i • O i x
        dotR y y ≤ ε * (G.n : ℝ) * ∑ i, ‖a i‖ ^ 2 := by
  obtain ⟨N, hN⟩ := pure_eigenvalue_bound Δ p r R (u := u) (w := w) hl hb hp hε
  refine ⟨N, ?_⟩
  intro G C x O hG he hg hO a
  exact (gram_rayleigh O (sites_nonempty G) x a).trans
    (mul_le_mul_of_nonneg_right (hN C x O hG he hg hO).2.le (by positivity))

/-- Theorem B along any sequence of allowed graphs, couplings, canonical
half-filled ground states, and local spin-SU(2)-scalar pure 2p-annihilators. -/
theorem pure_eigenvalue_limit {G : ℕ → Graph Δ} (C : Sequence G l u b w R)
    (x : ∀ n, State (G n)) (O : ∀ n, Site (G n) → Op (G n))
    (hl : 0 < l) (hb : 0 < b) (hp : 0 < p)
    (hn : Tendsto (fun n => (G n).n) atTop atTop) (he : ∀ n, (G n).Bipartite)
    (hg : ∀ n, Canonical (phys (C n).K (C n).K (C n).W) (x n))
    (ho : ∀ n i, PureSinglet i p r (O n i)) :
    Tendsto (fun n => occupation (O n) (x n) / ((G n).n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨D, hD, hdom⟩ := pure_dominated Δ p r
  exact dominated_limit (r := r) C x O hl hb hp hD hn he hg (fun n i =>
    hdom i (O n i) (ho n i).pure (ho n i).scalar (contract_of_bound (ho n i).bound))

/-- Theorem B in full supremum form: λ_max(G)/V → 0 uniformly over all
canonical half-filled ground states and all local spin-SU(2)-scalar pure
2p-annihilator families of norm at most 1. -/
theorem pure_sup_limit {G : ℕ → Graph Δ} (C : Sequence G l u b w R)
    (hl : 0 < l) (hb : 0 < b) (hp : 0 < p)
    (hn : Tendsto (fun n => (G n).n) atTop atTop) (he : ∀ n, (G n).Bipartite) :
    Tendsto (fun n =>
      sSup {y : ℝ | ∃ (x : State (G n)) (O : Site (G n) → Op (G n)),
        Canonical (phys (C n).K (C n).K (C n).W) x ∧
        (∀ i, PureSinglet i p r (O i)) ∧ y = occupation O x} / ((G n).n : ℝ))
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨N, hN⟩ := pure_eigenvalue_bound Δ p r R (u := u) (w := w) hl hb hp (half_pos hε)
  filter_upwards [hn.eventually (eventually_ge_atTop N)] with n hn'
  obtain ⟨x, hx⟩ := canonical_exists_phys (phys (C n).K (C n).K (C n).W)
  refine normalized_sup_bound (Nat.cast_pos.mpr (G n).pos) hε
    ⟨_, x, fun _ => 0, hx, fun i => PureSinglet.zero i p r, rfl⟩ ?_
  rintro y ⟨z, O, hz, hO, rfl⟩
  exact (hN (C n) z O hn' (he n) hz hO).imp_right le_of_lt

#print axioms pure_dominated
#print axioms pure_eigenvalue_bound
#print axioms pure_uniform
#print axioms pure_form_bound
#print axioms pure_eigenvalue_limit
#print axioms pure_sup_limit

end Hubbard.GraphPair.Reflect.Extended
