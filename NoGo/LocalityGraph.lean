module

public import NoGo.WardTorus
public import NoGo.WardSchur
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Discrete metric graphs, diameter cuts, polynomial growth, and the 2D torus

This module provides volume-independent geometric primitives for Lieb–Robinson
bounds and Schur contraction weights:
1. Set distances, diameters, balls, and the sharp diameter cut lemma;
2. Polynomial volume growth and uniform exponential sums yielding `Schur w M`;
3. Explicit instantiation on `Hubbard.Ward.Torus.Cell L` and `Torus.Bond L`
   with volume-independent growth constant `4` in dimension `2`.
-/

noncomputable section
namespace Hubbard.Ward.Locality

open Finset

structure MetricGraph (V : Type) where
  dist : V → V → ℕ
  dist_self : ∀ x, dist x x = 0
  dist_symm : ∀ x y, dist x y = dist y x
  dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

namespace MetricGraph

variable {V : Type} (G : MetricGraph V)

section FiniteSets
variable [Fintype V] [DecidableEq V]

def ball (x : V) (r : ℕ) : Finset V :=
  Finset.univ.filter fun y => G.dist x y ≤ r

def ballSet (X : Finset V) (r : ℕ) : Finset V :=
  X.biUnion fun x => G.ball x r

def distSet (X Y : Finset V) : ℕ :=
  if h : (X ×ˢ Y).Nonempty then (X ×ˢ Y).inf' h fun p => G.dist p.1 p.2 else 0

def diam (X : Finset V) : ℕ :=
  (X ×ˢ X).sup fun p => G.dist p.1 p.2

theorem mem_ball {x y : V} {r : ℕ} : y ∈ G.ball x r ↔ G.dist x y ≤ r := by
  simp [ball]

theorem self_mem_ball (x : V) (r : ℕ) : x ∈ G.ball x r := by
  simp [ball, G.dist_self]

theorem mem_ballSet {X : Finset V} {r : ℕ} {y : V} :
    y ∈ G.ballSet X r ↔ ∃ x ∈ X, G.dist x y ≤ r := by
  simp [ballSet, ball]

theorem subset_ballSet (X : Finset V) (r : ℕ) : X ⊆ G.ballSet X r := by
  intro x hx
  exact G.mem_ballSet.mpr ⟨x, hx, by simp [G.dist_self]⟩

theorem ballSet_mono {X Y : Finset V} (h : X ⊆ Y) (r : ℕ) :
    G.ballSet X r ⊆ G.ballSet Y r := by
  intro y hy
  obtain ⟨x, hx, hd⟩ := G.mem_ballSet.mp hy
  exact G.mem_ballSet.mpr ⟨x, h hx, hd⟩

theorem ballSet_mono_radius (X : Finset V) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    G.ballSet X r₁ ⊆ G.ballSet X r₂ := by
  intro y hy
  obtain ⟨x, hx, hd⟩ := G.mem_ballSet.mp hy
  exact G.mem_ballSet.mpr ⟨x, hx, hd.trans h⟩

theorem card_ballSet_le (X : Finset V) (r : ℕ) :
    (G.ballSet X r).card ≤ ∑ x ∈ X, (G.ball x r).card :=
  Finset.card_biUnion_le

theorem distSet_le {X Y : Finset V} {x y : V} (hx : x ∈ X) (hy : y ∈ Y) :
    G.distSet X Y ≤ G.dist x y := by
  have hne : (X ×ˢ Y).Nonempty := ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩⟩
  simp only [distSet, hne, ↓reduceDIte]
  exact Finset.inf'_le (f := fun p : V × V => G.dist p.1 p.2)
    ((Finset.mem_product (p := (x, y))).mpr ⟨hx, hy⟩)

omit [Fintype V] [DecidableEq V] in
theorem exists_mem_distSet {X Y : Finset V} (hX : X.Nonempty) (hY : Y.Nonempty) :
    ∃ x ∈ X, ∃ y ∈ Y, G.dist x y = G.distSet X Y := by
  have hne : (X ×ˢ Y).Nonempty := hX.product hY
  obtain ⟨⟨x, y⟩, hmem, heq⟩ := Finset.exists_mem_eq_inf' hne (fun p : V × V => G.dist p.1 p.2)
  rw [Finset.mem_product] at hmem
  exact ⟨x, hmem.1, y, hmem.2, by simp only [distSet, hne, ↓reduceDIte, ← heq]⟩

theorem distSet_symm (X Y : Finset V) : G.distSet X Y = G.distSet Y X := by
  by_cases hX : X.Nonempty
  · by_cases hY : Y.Nonempty
    · apply le_antisymm
      · obtain ⟨y, hy, x, hx, heq⟩ := G.exists_mem_distSet hY hX
        rw [← heq, G.dist_symm]
        exact G.distSet_le hx hy
      · obtain ⟨x, hx, y, hy, heq⟩ := G.exists_mem_distSet hX hY
        rw [← heq, G.dist_symm]
        exact G.distSet_le hy hx
    · have h1 : ¬ (X ×ˢ Y).Nonempty := fun ⟨p, hp⟩ => hY ⟨p.2, (Finset.mem_product.mp hp).2⟩
      have h2 : ¬ (Y ×ˢ X).Nonempty := fun ⟨p, hp⟩ => hY ⟨p.1, (Finset.mem_product.mp hp).1⟩
      simp [distSet, h1, h2]
  · have h1 : ¬ (X ×ˢ Y).Nonempty := fun ⟨p, hp⟩ => hX ⟨p.1, (Finset.mem_product.mp hp).1⟩
    have h2 : ¬ (Y ×ˢ X).Nonempty := fun ⟨p, hp⟩ => hX ⟨p.2, (Finset.mem_product.mp hp).2⟩
    simp [distSet, h1, h2]

theorem distSet_eq_zero_of_not_disjoint {X Y : Finset V} (h : ¬ Disjoint X Y) :
    G.distSet X Y = 0 := by
  rw [Finset.not_disjoint_iff] at h
  obtain ⟨z, hzX, hzY⟩ := h
  exact Nat.eq_zero_of_le_zero ((G.distSet_le hzX hzY).trans (by simp [G.dist_self]))

theorem dist_le_diam {X : Finset V} {x y : V} (hx : x ∈ X) (hy : y ∈ X) :
    G.dist x y ≤ G.diam X :=
  Finset.le_sup (f := fun p : V × V => G.dist p.1 p.2)
    ((Finset.mem_product (p := (x, y))).mpr ⟨hx, hy⟩)

theorem diam_le_iff {X : Finset V} {r : ℕ} :
    G.diam X ≤ r ↔ ∀ x ∈ X, ∀ y ∈ X, G.dist x y ≤ r := by
  simp only [diam, Finset.sup_le_iff, Finset.mem_product, Prod.forall, and_imp]
  exact ⟨fun h x hx y hy => h x y hx hy, fun h x y hx hy => h x hx y hy⟩

theorem diam_mono {X Y : Finset V} (h : X ⊆ Y) : G.diam X ≤ G.diam Y :=
  G.diam_le_iff.mpr fun _ hx _ hy => G.dist_le_diam (h hx) (h hy)

omit [Fintype V] [DecidableEq V] in
theorem exists_mem_diam {X : Finset V} (hX : X.Nonempty) :
    ∃ x ∈ X, ∃ y ∈ X, G.dist x y = G.diam X := by
  have hne : (X ×ˢ X).Nonempty := hX.product hX
  obtain ⟨⟨x, y⟩, hmem, heq⟩ := Finset.exists_mem_eq_sup (X ×ˢ X) hne (fun p => G.dist p.1 p.2)
  rw [Finset.mem_product] at hmem
  exact ⟨x, hmem.1, y, hmem.2, heq.symm⟩

theorem distSet_triangle_of_not_disjoint {X A B : Finset V}
    (hX : X.Nonempty) (hAB : ¬ Disjoint A B) :
    G.distSet X B ≤ G.distSet X A + G.diam A := by
  rw [Finset.not_disjoint_iff] at hAB
  obtain ⟨z, hzA, hzB⟩ := hAB
  obtain ⟨x, hx, y, hy, heq⟩ := G.exists_mem_distSet hX ⟨z, hzA⟩
  calc G.distSet X B ≤ G.dist x z := G.distSet_le hx hzB
    _ ≤ G.dist x y + G.dist y z := G.dist_triangle x y z
    _ ≤ G.distSet X A + G.diam A := by
        rw [heq]
        exact Nat.add_le_add_left (G.dist_le_diam hy hzA) _

theorem diam_union_le {I J : Finset V} (hI : I.Nonempty) (hJ : J.Nonempty) :
    G.diam (I ∪ J) ≤ G.diam I + G.diam J + G.distSet I J := by
  obtain ⟨x, hxI, y, hyJ, hxy⟩ := G.exists_mem_distSet hI hJ
  rw [G.diam_le_iff]
  intro u hu v hv
  rcases Finset.mem_union.mp hu with huI | huJ <;>
  rcases Finset.mem_union.mp hv with hvI | hvJ
  · exact (G.dist_le_diam huI hvI).trans (by omega)
  · have h1 := G.dist_triangle u x v
    have h2 := G.dist_triangle x y v
    have h3 := G.dist_le_diam huI hxI
    have h4 := G.dist_le_diam hyJ hvJ
    omega
  · have h1 := G.dist_triangle u y v
    have h2 := G.dist_triangle y x v
    have h3 := G.dist_le_diam huJ hyJ
    have h4 := G.dist_le_diam hxI hvI
    rw [G.dist_symm y x] at h2
    omega
  · exact (G.dist_le_diam huJ hvJ).trans (by omega)

theorem disjoint_ballSet {I J : Finset V} {r : ℕ}
    (_hI : I.Nonempty) (_hJ : J.Nonempty) (hr : 2 * r < G.distSet I J) :
    Disjoint (G.ballSet I r) (G.ballSet J r) := by
  rw [Finset.disjoint_left]
  intro z hzI hzJ
  obtain ⟨x, hxI, hxz⟩ := G.mem_ballSet.mp hzI
  obtain ⟨y, hyJ, hyz⟩ := G.mem_ballSet.mp hzJ
  have h1 : G.distSet I J ≤ G.dist x y := G.distSet_le hxI hyJ
  have h2 : G.dist x y ≤ G.dist x z + G.dist z y := G.dist_triangle x z y
  rw [G.dist_symm z y] at h2
  omega

theorem distSet_not_subset_ballSet {X A : Finset V} {r : ℕ}
    (hX : X.Nonempty) (hA : A.Nonempty) (hnot : ¬ A ⊆ G.ballSet X r) :
    r + 1 ≤ G.distSet X A + G.diam A := by
  rw [Finset.not_subset] at hnot
  obtain ⟨z, hzA, hznot⟩ := hnot
  obtain ⟨x, hx, y, hy, heq⟩ := G.exists_mem_distSet hX hA
  have hxz : r < G.dist x z := by
    by_contra hle
    exact hznot (G.mem_ballSet.mpr ⟨x, hx, Nat.le_of_not_lt hle⟩)
  have htri : G.dist x z ≤ G.dist x y + G.dist y z := G.dist_triangle x y z
  have hdiam : G.dist y z ≤ G.diam A := G.dist_le_diam hy hzA
  omega

/-- Sharp diameter cut lemma: if `(S.card - 1) * δ < diam S` and `a ∈ S`, then `S`
splits into two disjoint nonempty parts `S₁` (containing `a`) and `S₂` separated by
distance strictly greater than `δ`. -/
theorem exists_cut_of_diam {S : Finset V} {a : V} {δ : ℕ}
    (ha : a ∈ S) (hdiam : (S.card - 1) * δ < G.diam S) :
    ∃ S₁ S₂ : Finset V, a ∈ S₁ ∧ S₂.Nonempty ∧ Disjoint S₁ S₂ ∧
      S₁ ∪ S₂ = S ∧ ∀ u ∈ S₁, ∀ v ∈ S₂, δ < G.dist u v := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := G.exists_mem_diam ⟨a, ha⟩
  let reach : ℕ → Finset V := Nat.rec {x} fun _ prev =>
    S.filter fun v => ∃ u ∈ prev, G.dist u v ≤ δ
  have hsub : ∀ k, reach k ⊆ S := by
    intro k
    induction k with
    | zero => exact Finset.singleton_subset_iff.mpr hx
    | succ k _ => exact Finset.filter_subset _ _
  have hmono : ∀ k, reach k ⊆ reach (k + 1) := by
    intro k u hu
    exact Finset.mem_filter.mpr ⟨hsub k hu, u, hu, by simp [G.dist_self]⟩
  have hx_mem : ∀ k, x ∈ reach k := by
    intro k
    induction k with
    | zero => simp [reach]
    | succ k ih => exact hmono k ih
  have hdist : ∀ k, ∀ v ∈ reach k, G.dist x v ≤ k * δ := by
    intro k
    induction k with
    | zero =>
      intro v hv
      have hvs : v = x := Finset.mem_singleton.mp hv
      subst hvs
      simp [G.dist_self]
    | succ k ih =>
      intro v hv
      obtain ⟨_, u, hu, huv⟩ := Finset.mem_filter.mp hv
      have h1 := G.dist_triangle x u v
      have h2 := ih u hu
      rw [Nat.succ_mul]
      omega
  have hy_not : y ∉ reach (S.card - 1) := by
    intro hyr
    have h1 := hdist (S.card - 1) y hyr
    omega
  have hcard_lt : (reach (S.card - 1)).card < S.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub _, fun heq => hy_not (by rw [heq]; exact hy)⟩)
  have hexists_eq : ∃ k < S.card - 1, reach (k + 1) = reach k := by
    by_contra hno
    push_neg at hno
    have hgrow : ∀ k ≤ S.card - 1, k + 1 ≤ (reach k).card := by
      intro k
      induction k with
      | zero =>
        intro _
        simp [reach]
      | succ k ih =>
        intro hk
        have hlt : (reach k).card < (reach (k + 1)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hmono k, fun h => hno k (by omega) h.symm⟩)
        have hprev := ih (by omega)
        omega
    have h1 := hgrow (S.card - 1) le_rfl
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨a, ha⟩
    omega
  obtain ⟨k, _, hfix⟩ := hexists_eq
  let A := reach k
  let B := S \ A
  have hA_sub : A ⊆ S := hsub k
  have hxA : x ∈ A := hx_mem k
  have hyB : y ∈ B := by
    refine Finset.mem_sdiff.mpr ⟨hy, fun hyA => hy_not ?_⟩
    have hreach_le : ∀ m n, m ≤ n → reach m ⊆ reach n := by
      intro m n hmn
      induction hmn with
      | refl => exact Subset.rfl
      | @step n _ ih => exact ih.trans (hmono n)
    exact hreach_le k (S.card - 1) (by omega) hyA
  have hdisj : Disjoint A B := disjoint_sdiff
  have hunion : A ∪ B = S := Finset.union_sdiff_of_subset hA_sub
  have hsep : ∀ u ∈ A, ∀ v ∈ B, δ < G.dist u v := by
    intro u hu v hv
    by_contra hle
    have hv' : v ∈ reach (k + 1) :=
      Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, u, hu, Nat.le_of_not_lt hle⟩
    rw [hfix] at hv'
    exact (Finset.mem_sdiff.mp hv).2 hv'
  rcases Classical.em (a ∈ A) with haA | haA
  · exact ⟨A, B, haA, ⟨y, hyB⟩, hdisj, hunion, hsep⟩
  · have haB : a ∈ B := Finset.mem_sdiff.mpr ⟨ha, haA⟩
    refine ⟨B, A, haB, ⟨x, hxA⟩, hdisj.symm, by rw [Finset.union_comm, hunion], ?_⟩
    intro u hu v hv
    rw [G.dist_symm]
    exact hsep v hv u hu

end FiniteSets

section Growth
variable [Fintype V] [DecidableEq V]

/-- Uniform polynomial volume growth of metric balls. -/
structure PolyGrowth (C_vol : ℝ) (d : ℕ) : Prop where
  posC : 0 ≤ C_vol
  ball_card : ∀ x r, ((G.ball x r).card : ℝ) ≤ C_vol * ((r : ℝ) + 1) ^ d

/-- Explicit constant for absorbing polynomial factors `((r : ℝ) + 1)^d` into `exp(-c * r)`. -/
def polyExpConst (d : ℕ) (c : ℝ) : ℝ :=
  (d.factorial : ℝ) * Real.exp (c / 2) / (c / 2) ^ d

theorem polyExpConst_pos (d : ℕ) {c : ℝ} (hc : 0 < c) : 0 < polyExpConst d c := by
  unfold polyExpConst
  positivity

theorem poly_mul_exp_le (d : ℕ) {c : ℝ} (hc : 0 < c) (r : ℕ) :
    ((r : ℝ) + 1) ^ d * Real.exp (-c * (r : ℝ)) ≤
      polyExpConst d c * Real.exp (-(c / 2) * (r : ℝ)) := by
  have hc2 : 0 < c / 2 := half_pos hc
  have hx : 0 ≤ (c / 2) * ((r : ℝ) + 1) := by positivity
  have hexp := Real.pow_div_factorial_le_exp ((c / 2) * ((r : ℝ) + 1)) hx d
  have hpow : ((r : ℝ) + 1) ^ d ≤
      polyExpConst d c * Real.exp ((c / 2) * (r : ℝ)) := by
    have h1 : ((c / 2) * ((r : ℝ) + 1)) ^ d ≤
        (d.factorial : ℝ) * Real.exp ((c / 2) * ((r : ℝ) + 1)) := by
      have hf : (0 : ℝ) < d.factorial := by positivity
      exact ((div_le_iff₀ hf).mp hexp).trans (le_of_eq (mul_comm _ _))
    rw [mul_pow] at h1
    have h2 : ((r : ℝ) + 1) ^ d ≤
        (d.factorial : ℝ) * Real.exp ((c / 2) * ((r : ℝ) + 1)) / (c / 2) ^ d :=
      (le_div_iff₀ (pow_pos hc2 d)).mpr (by linarith)
    refine h2.trans (le_of_eq ?_)
    unfold polyExpConst
    rw [mul_add, mul_one, Real.exp_add]
    ring
  calc ((r : ℝ) + 1) ^ d * Real.exp (-c * (r : ℝ))
      ≤ (polyExpConst d c * Real.exp ((c / 2) * (r : ℝ))) * Real.exp (-c * (r : ℝ)) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = polyExpConst d c * Real.exp (-(c / 2) * (r : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

theorem geom_exp_sum_le {γ : ℝ} (hγ : 0 < γ) (N : ℕ) :
    (∑ r ∈ Finset.range N, Real.exp (-γ * (r : ℝ))) ≤ (1 - Real.exp (-γ))⁻¹ := by
  have hlt : Real.exp (-γ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ)
  have hpos : 0 < 1 - Real.exp (-γ) := sub_pos.mpr hlt
  have hrew : (∑ r ∈ Finset.range N, Real.exp (-γ * (r : ℝ))) =
      ∑ r ∈ Finset.range N, (Real.exp (-γ)) ^ r := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  rw [hrew, geom_sum_eq hlt.ne]
  have hnum : (Real.exp (-γ)) ^ N - 1 ≤ 0 := by
    have : (Real.exp (-γ)) ^ N ≤ 1 := pow_le_one₀ (Real.exp_pos _).le hlt.le
    linarith
  have hden : Real.exp (-γ) - 1 = -(1 - Real.exp (-γ)) := by ring
  rw [hden, div_neg, ← neg_div, neg_sub]
  apply (div_le_iff₀ hpos).mpr
  rw [inv_mul_cancel₀ hpos.ne']
  have : 0 ≤ (Real.exp (-γ)) ^ N := pow_nonneg (Real.exp_pos _).le N
  linarith

/-- Uniform volume-independent bound on the sum of `exp(-γ * dist x y)` over all vertices. -/
def expSumBound (C_vol : ℝ) (d : ℕ) (γ : ℝ) : ℝ :=
  C_vol * polyExpConst d γ * (1 - Real.exp (-(γ / 2)))⁻¹

theorem expSumBound_nonneg {C_vol : ℝ} (hC : 0 ≤ C_vol) (d : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    0 ≤ expSumBound C_vol d γ := by
  unfold expSumBound
  have h1 := polyExpConst_pos d hγ
  have h2 : 0 < 1 - Real.exp (-(γ / 2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos hγ)))
  positivity

theorem sum_exp_dist_le {C_vol : ℝ} {d : ℕ} (hpg : G.PolyGrowth C_vol d)
    {γ : ℝ} (hγ : 0 < γ) (x : V) :
    (∑ y : V, Real.exp (-γ * (G.dist x y : ℝ))) ≤ expSumBound C_vol d γ := by
  let N := (Finset.univ.sup fun y : V => G.dist x y) + 1
  have hmem : ∀ y ∈ (Finset.univ : Finset V), G.dist x y ∈ Finset.range N := fun y _ =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ y)))
  rw [← Finset.sum_fiberwise_of_maps_to hmem]
  have hstep : ∀ r ∈ Finset.range N,
      (∑ y ∈ Finset.univ.filter (fun y => G.dist x y = r),
        Real.exp (-γ * (G.dist x y : ℝ))) ≤
      C_vol * polyExpConst d γ * Real.exp (-(γ / 2) * (r : ℝ)) := by
    intro r _
    have hcongr : (∑ y ∈ Finset.univ.filter (fun y => G.dist x y = r),
        Real.exp (-γ * (G.dist x y : ℝ))) =
        ((Finset.univ.filter (fun y => G.dist x y = r)).card : ℝ) *
          Real.exp (-γ * (r : ℝ)) := by
      rw [Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hcongr]
    have hsub : (Finset.univ.filter fun y => G.dist x y = r) ⊆ G.ball x r := fun y hy =>
      G.mem_ball.mpr (le_of_eq (Finset.mem_filter.mp hy).2)
    have hcard : ((Finset.univ.filter fun y => G.dist x y = r).card : ℝ) ≤
        C_vol * ((r : ℝ) + 1) ^ d :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hpg.ball_card x r)
    calc ((Finset.univ.filter fun y => G.dist x y = r).card : ℝ) * Real.exp (-γ * (r : ℝ))
        ≤ (C_vol * ((r : ℝ) + 1) ^ d) * Real.exp (-γ * (r : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      _ = C_vol * (((r : ℝ) + 1) ^ d * Real.exp (-γ * (r : ℝ))) := mul_assoc _ _ _
      _ ≤ C_vol * (polyExpConst d γ * Real.exp (-(γ / 2) * (r : ℝ))) :=
          mul_le_mul_of_nonneg_left (poly_mul_exp_le d hγ r) hpg.posC
      _ = C_vol * polyExpConst d γ * Real.exp (-(γ / 2) * (r : ℝ)) := (mul_assoc _ _ _).symm
  calc (∑ r ∈ Finset.range N, ∑ y ∈ Finset.univ.filter (fun y => G.dist x y = r),
          Real.exp (-γ * (G.dist x y : ℝ)))
      ≤ ∑ r ∈ Finset.range N, C_vol * polyExpConst d γ * Real.exp (-(γ / 2) * (r : ℝ)) :=
        Finset.sum_le_sum hstep
    _ = C_vol * polyExpConst d γ * ∑ r ∈ Finset.range N, Real.exp (-(γ / 2) * (r : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ C_vol * polyExpConst d γ * (1 - Real.exp (-(γ / 2)))⁻¹ :=
        mul_le_mul_of_nonneg_left (geom_exp_sum_le (half_pos hγ) N)
          (mul_nonneg hpg.posC (polyExpConst_pos d hγ).le)
    _ = expSumBound C_vol d γ := rfl

/-- Uniform volume-independent `Schur` bound for exponential edge kernels. -/
theorem schur_exp_weight {E : Type} [Fintype E] {C_vol C_w γ : ℝ} {d deg : ℕ}
    (hpg : G.PolyGrowth C_vol d) (hCw : 0 ≤ C_w) (hγ : 0 < γ)
    (anchor : E → V)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e : E => anchor e = v).card ≤ deg) :
    Hubbard.Ward.Schur (fun e f : E => C_w * Real.exp (-γ * (G.dist (anchor e) (anchor f) : ℝ)))
      (C_w * (deg : ℝ) * expSumBound C_vol d γ) := by
  have hrow : ∀ e : E,
      (∑ f : E, C_w * Real.exp (-γ * (G.dist (anchor e) (anchor f) : ℝ))) ≤
        C_w * (deg : ℝ) * expSumBound C_vol d γ := by
    intro e
    rw [← Finset.mul_sum]
    have hfib : (∑ f : E, Real.exp (-γ * (G.dist (anchor e) (anchor f) : ℝ))) =
        ∑ v : V, ∑ f ∈ Finset.univ.filter (fun f : E => anchor f = v),
          Real.exp (-γ * (G.dist (anchor e) (anchor f) : ℝ)) := by
      rw [Finset.sum_fiberwise_of_maps_to fun _ _ => Finset.mem_univ _]
    rw [hfib]
    have hinner : ∀ v : V,
        (∑ f ∈ Finset.univ.filter (fun f : E => anchor f = v),
          Real.exp (-γ * (G.dist (anchor e) (anchor f) : ℝ))) ≤
        (deg : ℝ) * Real.exp (-γ * (G.dist (anchor e) v : ℝ)) := by
      intro v
      have hEq : (∑ f ∈ Finset.univ.filter (fun f : E => anchor f = v),
          Real.exp (-γ * (G.dist (anchor e) (anchor f) : ℝ))) =
          ((Finset.univ.filter (fun f : E => anchor f = v)).card : ℝ) *
            Real.exp (-γ * (G.dist (anchor e) v : ℝ)) := by
        rw [Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.mp hf).2]]
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hEq]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdeg v)) (Real.exp_pos _).le
    have hsum : (∑ v : V, ∑ f ∈ Finset.univ.filter (fun f : E => anchor f = v),
          Real.exp (-γ * (G.dist (anchor e) (anchor f) : ℝ))) ≤
        (deg : ℝ) * expSumBound C_vol d γ := by
      calc (∑ v : V, ∑ f ∈ Finset.univ.filter (fun f : E => anchor f = v),
              Real.exp (-γ * (G.dist (anchor e) (anchor f) : ℝ)))
          ≤ ∑ v : V, (deg : ℝ) * Real.exp (-γ * (G.dist (anchor e) v : ℝ)) :=
            Finset.sum_le_sum fun v _ => hinner v
        _ = (deg : ℝ) * ∑ v : V, Real.exp (-γ * (G.dist (anchor e) v : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (deg : ℝ) * expSumBound C_vol d γ :=
            mul_le_mul_of_nonneg_left (G.sum_exp_dist_le hpg hγ (anchor e)) (Nat.cast_nonneg deg)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum hCw
  refine ⟨mul_nonneg (mul_nonneg hCw (Nat.cast_nonneg deg)) (expSumBound_nonneg hpg.posC d hγ),
    fun _ _ => mul_nonneg hCw (Real.exp_pos _).le, hrow, ?_⟩
  intro f
  simpa only [G.dist_symm] using hrow f

end Growth
end MetricGraph

section TorusGeometry

open Hubbard.Ward.Torus

def zmodDist {L : ℕ} [NeZero L] (x : ZMod L) : ℕ :=
  min x.val (L - x.val)

theorem zmodDist_zero (L : ℕ) [NeZero L] : zmodDist (0 : ZMod L) = 0 := by
  simp [zmodDist]

theorem zmodDist_neg {L : ℕ} [NeZero L] (x : ZMod L) : zmodDist (-x) = zmodDist x := by
  unfold zmodDist
  by_cases hx : x = 0
  · subst hx; simp
  · have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h => hx (by
      have := ZMod.natCast_zmod_val x
      rw [h, Nat.cast_zero] at this
      exact this.symm)
    have hlt : x.val < L := x.val_lt
    have hval : (-x).val = L - x.val := by
      rw [ZMod.neg_val, ite_eq_right hx]
    rw [hval, Nat.sub_sub_self hlt.le, min_comm]

theorem zmodDist_add {L : ℕ} [NeZero L] (x y : ZMod L) :
    zmodDist (x + y) ≤ zmodDist x + zmodDist y := by
  have hx := x.val_lt
  have hy := y.val_lt
  have hxy : (x + y).val = (x.val + y.val) % L := ZMod.val_add x y
  unfold zmodDist
  rw [hxy]
  by_cases hsum : x.val + y.val < L
  · rw [Nat.mod_eq_of_lt hsum]
    omega
  · have hmod : (x.val + y.val) % L = x.val + y.val - L := by
      have hlt2 : x.val + y.val - L < L := by omega
      have heq : x.val + y.val = (x.val + y.val - L) + L := by omega
      conv_lhs => rw [heq]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    rw [hmod]
    omega

theorem zmodDist_one_le (L : ℕ) [NeZero L] : zmodDist (1 : ZMod L) ≤ 1 := by
  unfold zmodDist
  have h : (1 : ZMod L).val ≤ 1 := by
    by_cases hL : L = 1
    · subst hL
      have : (1 : ZMod 1).val < 1 := (1 : ZMod 1).val_lt
      omega
    · haveI : Fact (1 < L) := ⟨by have := NeZero.pos L; omega⟩
      rw [ZMod.val_one]
  exact (min_le_left _ _).trans h

def torusGraph (L : ℕ) [NeZero L] : MetricGraph (Cell L) where
  dist x y := zmodDist (x.1 - y.1) + zmodDist (x.2 - y.2)
  dist_self x := by simp [zmodDist_zero]
  dist_symm x y := by
    rw [← neg_sub y.1 x.1, ← neg_sub y.2 x.2, zmodDist_neg, zmodDist_neg]
  dist_triangle x y z := by
    have h1 : x.1 - z.1 = (x.1 - y.1) + (y.1 - z.1) := by ring
    have h2 : x.2 - z.2 = (x.2 - y.2) + (y.2 - z.2) := by ring
    rw [h1, h2]
    have d1 := zmodDist_add (x.1 - y.1) (y.1 - z.1)
    have d2 := zmodDist_add (x.2 - y.2) (y.2 - z.2)
    omega

theorem card_zmod_ball {L : ℕ} [NeZero L] (a : ZMod L) (r : ℕ) :
    (Finset.univ.filter fun b : ZMod L => zmodDist (a - b) ≤ r).card ≤ 2 * r + 1 := by
  let S : Finset (ZMod L) := (Finset.Icc (-(r : ℤ)) (r : ℤ)).image fun k : ℤ => a - (k : ZMod L)
  have hsub : (Finset.univ.filter fun b : ZMod L => zmodDist (a - b) ≤ r) ⊆ S := by
    intro b hb
    have hd : zmodDist (a - b) ≤ r := (Finset.mem_filter.mp hb).2
    rw [Finset.mem_image]
    unfold zmodDist at hd
    rcases le_total (a - b).val (L - (a - b).val) with h | h
    · rw [min_eq_left h] at hd
      refine ⟨((a - b).val : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      simp [ZMod.natCast_zmod_val]
    · rw [min_eq_right h] at hd
      refine ⟨-((L - (a - b).val : ℕ) : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      have hlt : (a - b).val ≤ L := (a - b).val_lt.le
      have hcast : (((L - (a - b).val : ℕ) : ℤ) : ZMod L) = -(a - b) := by
        rw [Int.cast_natCast, Nat.cast_sub hlt, ZMod.natCast_self, zero_sub,
          ZMod.natCast_zmod_val]
      rw [Int.cast_neg, hcast]
      ring
  calc (Finset.univ.filter fun b : ZMod L => zmodDist (a - b) ≤ r).card
      ≤ S.card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc (-(r : ℤ)) (r : ℤ)).card := Finset.card_image_le
    _ = 2 * r + 1 := by
        rw [Int.card_Icc]
        omega

/-- Volume-independent quadratic ball growth on the `L × L` square torus. -/
theorem torusGraph_polyGrowth (L : ℕ) [NeZero L] :
    (torusGraph L).PolyGrowth 4 2 := by
  refine ⟨by norm_num, fun x r => ?_⟩
  let B1 := Finset.univ.filter fun b : ZMod L => zmodDist (x.1 - b) ≤ r
  let B2 := Finset.univ.filter fun b : ZMod L => zmodDist (x.2 - b) ≤ r
  have hsub : (torusGraph L).ball x r ⊆ B1 ×ˢ B2 := by
    intro y hy
    have hd : zmodDist (x.1 - y.1) + zmodDist (x.2 - y.2) ≤ r :=
      (torusGraph L).mem_ball.mp hy
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
  have hcard : ((torusGraph L).ball x r).card ≤ (2 * r + 1) * (2 * r + 1) := by
    calc ((torusGraph L).ball x r).card
        ≤ (B1 ×ˢ B2).card := Finset.card_le_card hsub
      _ = B1.card * B2.card := Finset.card_product _ _
      _ ≤ (2 * r + 1) * (2 * r + 1) := Nat.mul_le_mul (card_zmod_ball x.1 r) (card_zmod_ball x.2 r)
  have hcast : (((torusGraph L).ball x r).card : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) ^ 2 := by
    rw [sq]
    exact_mod_cast hcard
  have hle : ((2 * r + 1 : ℕ) : ℝ) ≤ 2 * ((r : ℝ) + 1) := by
    push_cast
    linarith
  calc (((torusGraph L).ball x r).card : ℝ)
      ≤ ((2 * r + 1 : ℕ) : ℝ) ^ 2 := hcast
    _ ≤ (2 * ((r : ℝ) + 1)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
    _ = 4 * ((r : ℝ) + 1) ^ 2 := by ring

theorem torusBond_deg (L : ℕ) [NeZero L] (v : Cell L) :
    (Finset.univ.filter fun e : Bond L => e.1 = v).card ≤ 2 := by
  let S : Finset (Bond L) := ({v} : Finset (Cell L)) ×ˢ (Finset.univ : Finset Bool)
  have hsub : (Finset.univ.filter fun e : Bond L => e.1 = v) ⊆ S := by
    intro e he
    exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr (Finset.mem_filter.mp he).2,
      Finset.mem_univ _⟩
  calc (Finset.univ.filter fun e : Bond L => e.1 = v).card
      ≤ S.card := Finset.card_le_card hsub
    _ = 2 := by simp [S]

theorem torusBond_dist (L : ℕ) [NeZero L] (e : Bond L) :
    (torusGraph L).dist ((G L).tail e) ((G L).head e) ≤ 1 := by
  rcases e with ⟨z, b⟩
  cases b <;>
    simp only [torusGraph, G, step, Bool.false_eq_true, ite_true, ite_false,
      Prod.fst_add, Prod.snd_add, add_zero, sub_add_cancel_left, sub_self,
      zmodDist_zero, zmodDist_neg, zero_add]
  · exact zmodDist_one_le L
  · exact zmodDist_one_le L

end TorusGeometry

#print axioms MetricGraph.exists_cut_of_diam
#print axioms MetricGraph.schur_exp_weight
#print axioms torusGraph_polyGrowth

end Hubbard.Ward.Locality
