module
public import NoGo.Gram
@[expose] public section
/-! # Reduction to a single product per site for the transition estimate

Only an upper bound on transition amplitudes is needed. There is no loss
of uniformity in allowing the maximizing product to depend on the two states.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended
open Finset Filter
open scoped Topology ComplexOrder
variable {Δ p r R : ℕ} {G : Graph Δ} {l u b w D E : ℝ}
variable {o : Site G} {A B : Op G}

def Dominated (o : Site G) (p r : ℕ) (A : Op G) (D : ℝ) : Prop :=
  ∀ x v : State G, ∃ f : Fin p → Orbital G, (∀ a, OnBall o r (f a)) ∧
    ‖overlap v (A x)‖ ≤ D * ‖overlap v (signal f x)‖

lemma Dominated.product {f : Fin p → Orbital G} (hf : ∀ a, OnBall o r (f a)) :
    Dominated o p r (signal f) 1 :=
  fun x v => ⟨f,hf,by rw [one_mul]⟩

lemma Dominated.zero (hD : 0 ≤ D) : Dominated o p r 0 D := by
  intro x v
  refine ⟨fun _ _ => 0,fun _ => ⟨by simp,fun _ _ => rfl⟩,?_⟩
  have hz : overlap v (0:State G) = 0 := by simp [overlap]
  rw [LinearMap.zero_apply,hz,norm_zero]
  exact mul_nonneg hD (norm_nonneg _)

lemma Dominated.mono (h : Dominated o p r A D) (hle : D ≤ E) : Dominated o p r A E := by
  intro x v
  obtain ⟨f,hf,hA⟩ := h x v
  exact ⟨f,hf,hA.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))⟩

lemma Dominated.scale (h : Dominated o p r A D) (z : ℂ) :
    Dominated o p r (z • A) (‖z‖*D) := by
  intro x v
  obtain ⟨f,hf,hA⟩ := h x v
  refine ⟨f,hf,?_⟩
  rw [LinearMap.smul_apply,ov_smul,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hA (norm_nonneg _)

lemma Dominated.add (ha : Dominated o p r A D) (hb : Dominated o p r B E)
    (hD : 0 ≤ D) (hE : 0 ≤ E) : Dominated o p r (A+B) (D+E) := by
  intro x v
  obtain ⟨f,hf,hA⟩ := ha x v
  obtain ⟨g,hg,hB⟩ := hb x v
  rw [LinearMap.add_apply,ov_add]
  rcases le_total ‖overlap v (signal f x)‖ ‖overlap v (signal g x)‖ with h|h
  · refine ⟨g,hg,?_⟩
    rw [add_mul]
    exact (norm_add_le _ _).trans
      (add_le_add (hA.trans (mul_le_mul_of_nonneg_left h hD)) hB)
  · refine ⟨f,hf,?_⟩
    rw [add_mul]
    exact (norm_add_le _ _).trans
      (add_le_add hA (hB.trans (mul_le_mul_of_nonneg_left h hE)))

lemma Dominated.sum {ι : Type} [Fintype ι] {F : ι → Op G}
    (hD : 0 ≤ D) (hf : ∀ i, Dominated o p r (F i) D) :
    Dominated o p r (∑ i, F i) (Fintype.card ι * D) := by
  classical
  suffices h : ∀ s : Finset ι, Dominated o p r (∑ i ∈ s, F i) (s.card*D) from
    by simpa only [card_univ] using h univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Dominated.zero (by positivity)
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      add_comm _ D]
    exact (hf i).add ih hD (by positivity)


theorem dominated_uniform (Δ p r R : ℕ) {l u b w D : ℝ} (hl : 0 < l) (hb : 0 < b)
    (hp : 0 < p) (hD : 0 < D) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x : State G) (O : Site G → Op G),
      N ≤ G.n → G.Bipartite → Canonical (phys C.K C.K C.W) x →
      (∀ i, Dominated i p r (O i) D) → occupation O x < ρ * G.n := by
  obtain ⟨N,hh⟩ := product_weight Δ p r R (u:=u) (w:=w) hl hb hp (ρ:=ρ/D^2) (by positivity)
  refine ⟨N,?_⟩
  intro G C x O hG he hg hO
  obtain ⟨_,v,hv,h⟩ := gram_dual_majorant O (sites_nonempty G) x
  choose f hf hbound using fun i => hO i x v
  have hsum := sum_le_sum (s:=univ) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hbound i) 2)
  simp only [mul_pow,← mul_sum] at hsum
  have h' := mul_lt_mul_of_pos_left (hh C x v f hG he hg hv hf) (sq_pos_of_pos hD)
  rw [← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ hD.ne')] at h'
  exact h.trans_lt (hsum.trans_lt h')

theorem dominated_limit {G : ℕ → Graph Δ} (C : Sequence G l u b w R)
    (x : ∀ n, State (G n)) (O : ∀ n, Site (G n) → Op (G n))
    (hl : 0 < l) (hb : 0 < b) (hp : 0 < p) (hD : 0 < D)
    (hn : Tendsto (fun n => (G n).n) atTop atTop) (he : ∀ n, (G n).Bipartite)
    (hg : ∀ n, Canonical (phys (C n).K (C n).K (C n).W) (x n))
    (ho : ∀ n i, Dominated i p r (O n i) D) :
    Tendsto (fun n => occupation (O n) (x n) / (G n).n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩ := dominated_uniform Δ p r R (u:=u) (w:=w) hl hb hp hD hε
  filter_upwards [hn.eventually (eventually_ge_atTop N)] with n hn'
  have h0 : 0 ≤ occupation (O n) (x n) := (gram_dual_majorant _ (sites_nonempty _) _).1
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg h0 (Nat.cast_nonneg _)),
    div_lt_iff₀ (Nat.cast_pos.mpr (G n).pos)]
  exact hN (C n) (x n) (O n) hn' (he n) (hg n) (ho n)

/-- The full no-go for a single bounded coefficient times one product of
p same-orbital singlets at each center. Orbitals, phases and supports may
depend on both the center and the system. -/
theorem product_limit {G : ℕ → Graph Δ} (C : Sequence G l u b w R)
    (x : ∀ n, State (G n)) (F : ∀ n, Composite (G n) p r)
    (hl : 0 < l) (hb : 0 < b) (hp : 0 < p)
    (hn : Tendsto (fun n => (G n).n) atTop atTop) (he : ∀ n, (G n).Bipartite)
    (hg : ∀ n, Canonical (phys (C n).K (C n).K (C n).W) (x n)) :
    Tendsto (fun n => occupation (F n).op (x n) / (G n).n) atTop (𝓝 0) := by
  refine dominated_limit (r:=r) C x (fun n => (F n).op) hl hb hp zero_lt_one hn he hg ?_
  intro n i
  exact ((Dominated.product ((F n).orbit i)).scale ((F n).c i)).mono
    (by rw [mul_one]; exact (F n).weight i)

end Hubbard.GraphPair.Reflect.Extended
