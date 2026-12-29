/-
Adapted from Benedikt Fauseweh, FullDensity.lean, 2026, Zenodo
https://doi.org/10.5281/zenodo.25394137 (CC BY 4.0)
https://creativecommons.org/licenses/by/4.0/
Changes by manybody-lab: split modules, expose intermediate lemmas and
port to Lean/mathlib 4.37.1 for reuse. See PROVENANCE.md.
-/
module

public import NoGo.Original.Fock

@[expose] public section

variable {Δ : ℕ}
noncomputable section

/-! ## Existence of a half-filled minimizer -/
namespace Hubbard.GraphPair
open Finset
variable {L : Graph Δ}

lemma continuous_overlap_map {X : Type*} [TopologicalSpace X] {x y : X → State L}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun z => overlap (x z) (y z)) := by
  unfold overlap
  apply continuous_finsetSum
  intro S _
  exact (Complex.continuous_conj.comp ((continuous_apply S).comp hx)).mul
    ((continuous_apply S).comp hy)

lemma continuous_annihilate (a : Mode L) :
    Continuous (annihilate a) := by
  apply continuous_pi
  intro S
  unfold annihilate
  by_cases ha : a ∈ S
  · simp only [ha, ↓reduceIte]
    exact continuous_const
  · simp only [ha, ↓reduceIte]
    exact continuous_const.mul (continuous_apply _)

lemma continuous_energy (U : ℝ) : Continuous (energy (L := L) U) := by
  unfold energy doubleOccupancy
  refine Continuous.sub (continuous_const.mul (continuous_finsetSum _ ?_)) ?_
  · intro i _
    have hi := (continuous_annihilate (i, 1)).comp (continuous_annihilate (i, 0))
    exact Complex.continuous_re.comp (continuous_overlap_map hi hi)
  · refine continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ =>
        continuous_finsetSum _ fun s _ => continuous_const.mul ?_
    exact Complex.continuous_re.comp (continuous_overlap_map
      (continuous_annihilate (i, s)) (continuous_annihilate (j, s)))

lemma closed_sector (L : Graph Δ) (N : ℕ) : IsClosed {x : State L | Sector N x} := by
  have he : {x : State L | Sector N x} =
      ⋂ S ∈ {S : Finset (Mode L) | S.card ≠ N}, {x : State L | x S = 0} := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_iInter, Sector]
    constructor
    · exact fun h S hs => by_contra fun hx => hs (h S hx)
    · exact fun h S hx => by_contra fun hs => hx (h S hs)
  rw [he]
  exact isClosed_biInter fun S _ => isClosed_eq (continuous_apply S) continuous_const

lemma compact_sector (L : Graph Δ) (N : ℕ) :
    IsCompact {x : State L | Sector N x ∧ overlap x x = 1} := by
  apply (isCompact_closedBall (0 : State L) 1).of_isClosed_subset
  · exact (closed_sector L N).inter
      (isClosed_eq (continuous_overlap_map continuous_id continuous_id) continuous_const)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro S
  have h := normalized_dot hx.2
  rw [dotR_eq_sum] at h
  have ht : ‖x S‖ ^ 2 ≤ 1 :=
    (single_le_sum (f := fun T => ‖x T‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ S)).trans h.le
  nlinarith

/-- Canonical ground energy. Only sectors with normalized states are used. -/
def level (U : ℝ) (L : Graph Δ) (N : ℕ) : ℝ :=
  sInf (energy U '' {x : State L | Sector N x ∧ overlap x x = 1})

lemma level_min {U : ℝ} {N : ℕ} {x : State L} (h : Sector N x) (hx : overlap x x = 1) :
    level U L N ≤ energy U x :=
  csInf_le ((compact_sector L N).image (continuous_energy U)).bddBelow ⟨x, ⟨h, hx⟩, rfl⟩

lemma nonempty_sector {N : ℕ} (hN : N ≤ 2 * L.n) :
    {x : State L | Sector N x ∧ overlap x x = 1}.Nonempty := by
  have h : N ≤ (univ : Finset (Mode L)).card := by
    simpa [Mode, Site, Spin, sq, mul_comm 2] using hN
  obtain ⟨S, _, hS⟩ := exists_subset_card_eq h
  refine ⟨fun T => if T = S then 1 else 0, ?_, ?_⟩
  · intro T ht
    by_cases h : T = S
    · exact h ▸ hS
    · simp [h] at ht
  · simp [overlap]

/-- Every realizable sector admits a normalized minimizer. -/
lemma level_attained (U : ℝ) (L : Graph Δ) (N : ℕ) (hN : N ≤ 2 * L.n) :
    ∃ x : State L, Sector N x ∧ overlap x x = 1 ∧ level U L N = energy U x := by
  obtain ⟨x, hx, hmin⟩ := (compact_sector L N).exists_isMinOn
    (nonempty_sector hN) (continuous_energy U).continuousOn
  refine ⟨x, hx.1, hx.2, IsLeast.csInf_eq ⟨⟨x, hx, rfl⟩, ?_⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  exact isMinOn_iff.mp hmin y hy

lemma exists_ground (U : ℝ) (L : Graph Δ) :
    ∃ x : State L, GroundState U x := by
  have hN : L.n ≤ 2 * L.n := by omega
  obtain ⟨x, hx, hxx, he⟩ := level_attained U L _ hN
  refine ⟨x, ⟨hxx, hx⟩, ?_⟩
  intro y hy
  rw [← he]
  exact level_min hy.2 hy.1

end Hubbard.GraphPair

/-! ## From canonical minimizers to the full Fock space -/
namespace Hubbard.GraphPair
open Finset
variable {L : Graph Δ}

lemma dr_left (x y : State L) (c : ℝ) :
    dotR ((c : ℂ) • x) y = c * dotR x y := by
  rw [dotR_comm, dotR_rmul, dotR_comm]

lemma dr_add_left (x y z : State L) : dotR (x+y) z = dotR x z + dotR y z := by
  rw [dotR_comm, dotR_add, dotR_comm z x, dotR_comm z y]

lemma dr_sub (x y z : State L) : dotR x (y-z) = dotR x y - dotR x z := by
  rw [dotR, dotR, dotR, ov_sub, Complex.sub_re]

lemma totalN_sector {N : ℕ} {x : State L} (h : Sector N x) : totalN L x = (N : ℂ) • x := by
  funext S
  rw [totalN_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hx : x S = 0
  · simp [hx]
  · rw [h S hx]

lemma grand_sector {N : ℕ} {x : State L} (U : ℝ) (h : Sector N x) :
    Sector N (grand U x) := by
  rw [grand, LinearMap.sub_apply, LinearMap.smul_apply, totalN_sector h]
  intro S hs
  by_cases hx : x S = 0
  · exact ham_sector U h S (fun he => hs (by simp [he, hx]))
  · exact h S hx

lemma grand_symm (U : ℝ) (x y : State L) : dotR x (grand U y) = dotR y (grand U x) := by
  have ht : dotR x (totalN L y) = dotR y (totalN L x) := by
    rw [dotR_comm y, dotR, dotR, overlap, overlap]
    congr 1
    apply Fintype.sum_congr
    intro S
    simp [totalN_apply, star_mul, mul_left_comm, mul_assoc]
  simp only [grand, LinearMap.sub_apply, LinearMap.smul_apply, dr_sub, dotR_rmul, ht,
    ham_symm U x y]

lemma half_sector {x : State L} (h : Admissible x) : Sector (L.n) x := by
  exact h.2

lemma grand_energy {N : ℕ} {x : State L} (U : ℝ) (h : Sector N x) :
    dotR x (grand U x) = energy U x - U/2 * N * dotR x x := by
  rw [grand, LinearMap.sub_apply, dr_sub, ham_energy, LinearMap.smul_apply, dotR_rmul,
    totalN_sector h, ← Complex.ofReal_natCast, dotR_rmul, mul_assoc]

lemma compact_all (L : Graph Δ) : IsCompact {x : State L | overlap x x = 1} := by
  apply (isCompact_closedBall (0 : State L) 1).of_isClosed_subset
  · exact isClosed_eq (continuous_overlap_map continuous_id continuous_id) continuous_const
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro S
  have h := normalized_dot hx
  rw [dotR_eq_sum] at h
  have ht : ‖x S‖ ^ 2 ≤ 1 :=
    (single_le_sum (f := fun T => ‖x T‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ S)).trans h.le
  nlinarith

lemma unit_scale (A : Op L) {x : State L} (hp : 0 < dotR x x) :
    dotR (unitState x) (A (unitState x)) = dotR x (A x) / dotR x x := by
  rw [unitState, map_smul, dr_left, dotR_rmul, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt hp.le, div_eq_mul_inv, mul_comm]

lemma unrestricted_bound {U : ℝ} {y : State L}
    (hmin : ∀ z : State L, overlap z z = 1 → dotR y (grand U y) ≤ dotR z (grand U z)) (v : State L) :
    dotR y (grand U y) * dotR v v ≤ dotR v (grand U v) := by
  by_cases hv : v = 0
  · simp [hv, dotR, overlap]
  have hp := dotR_pos hv
  have h := hmin _ (unit_overlap hp)
  rw [unit_scale _ hp] at h
  exact (le_div_iff₀ hp).mp h

lemma unrestricted_stationary {U : ℝ} {y : State L} (hy : overlap y y = 1)
    (hmin : ∀ z : State L, overlap z z = 1 → dotR y (grand U y) ≤ dotR z (grand U z)) (v : State L) :
    dotR v (grand U y) = dotR y (grand U y) * dotR v y := by
  let b := dotR v (grand U y) - dotR y (grand U y) * dotR v y
  let c := dotR v (grand U v) - dotR y (grand U y) * dotR v v
  have hn (t : ℝ) : 0 ≤ c + t * (2 * b) := by
    have h := unrestricted_bound hmin (v + (t : ℂ) • y)
    simp only [map_add, map_smul, dotR_add, dr_add_left, dr_left, dotR_rmul,
      normalized_dot hy, grand_symm U y v, dotR_comm y v] at h
    unfold c b
    linarith
  apply sub_eq_zero.mp
  change b = 0
  by_contra hb
  have h := hn ((-c - 1) / (2 * b))
  rw [div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hb)] at h
  linarith

lemma canonical_component {U : ℝ} {x y : State L} (hx : GroundState U x)
    (hy : overlap y y = 1) (hs : ∃ S, S.card = L.n ∧ y S ≠ 0)
    (hmin : ∀ z : State L, overlap z z = 1 → dotR y (grand U y) ≤ dotR z (grand U z)) :
    dotR x (grand U x) ≤ dotR y (grand U y) := by
  let v : State L := fun S => if S.card = L.n then y S else 0
  have hv : Sector (L.n) v := by
    intro S hh
    by_contra hn
    simp [v, hn] at hh
  have hp : 0 < dotR v v := by
    apply dotR_pos
    obtain ⟨S, hS, h⟩ := hs
    intro he
    exact h (by simpa [v, hS] using congrFun he S)
  have he (z : State L) (hz : Sector (L.n) z) : dotR z y = dotR z v := by
    rw [dotR, dotR, overlap, overlap]
    congr 1
    apply Fintype.sum_congr
    intro S
    by_cases h : z S = 0
    · simp [h]
    · simp [v, hz S h]
  have ht := unrestricted_stationary hy hmin v
  rw [grand_symm, dotR_comm y, he _ (grand_sector U hv), dotR_comm _ v, he _ hv] at ht
  have hb : energy U x * dotR v v ≤ energy U v := by
    rw [← ham_energy U v]
    apply ground_bound hx
    exact hv
  apply le_of_mul_le_mul_right _ hp
  rw [← ht, grand_energy U (half_sector hx.1), grand_energy U hv, normalized_dot hx.1.1]
  linarith

end Hubbard.GraphPair

/-! ## Reflected operators and fermionic signs -/
namespace Hubbard.GraphPair.Reflect
open Matrix SpinBasis
variable {L : Graph Δ}

def occ (i : Site L) : Mat (SpinSet L) := diagonal fun a => (occVal i a : ℂ)

def centered (L : Graph Δ) (U E : ℝ) : Mat (SpinSet L) :=
  kinetic L + ((U/2:ℝ):ℂ) • (∑ i : Site L, occ i) -
    (((E + U*(L.n:ℝ)/2)/2:ℝ):ℂ) • (1 : Mat (SpinSet L))

lemma occ_hermitian (i : Site L) : (occ i).IsHermitian := by
  rw [Matrix.IsHermitian,occ]
  ext a b
  by_cases h : a = b
  · simp [h]
  · simp [h, Ne.symm h]

lemma occ_sq (i : Site L) : occ i * occ i = occ i := by
  rw [occ, diagonal_mul_diagonal]
  congr 1
  funext a
  by_cases h : i ∈ a <;> simp [occVal, h]

lemma centered_hermitian (L : Graph Δ) (U E : ℝ) : (centered L U E).IsHermitian := by
  simp only [Matrix.IsHermitian, centered, conjTranspose_sub, conjTranspose_add, conjTranspose_sum,
    conjTranspose_smul, conjTranspose_one, (occ_hermitian _).eq, (kinetic_hermitian _).eq,
    Complex.star_def, Complex.conj_ofReal]

theorem transform_ip (x y : State L) : ip (transform L x) (transform L y) = dotR x y := by
  rw [ip, dotR, transform_overlap]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
  exact Finset.sum_comm

lemma occ_identity (A : Mat (SpinSet L)) (a b : SpinSet L) :
    (((∑ i, (occVal i a - occVal i b)^2 : ℝ) : ℂ) * A a b) =
      ((∑ i : Site L, occ i) * A) a b + (A * ∑ i : Site L, occ i) a b -
        2 * (∑ i : Site L, occ i * A * occ i) a b := by
  simp only [Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum, Matrix.sum_apply,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Fintype.sum_congr
  intro i
  simp only [occ, diagonal_mul, mul_diagonal]
  by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> norm_num [occVal,ha,hb]
  ring

theorem gen_grand (hL : L.Bipartite) (U E : ℝ) (x : State L) :
    gen (centered L U E) occ U (transform L x) =
      transform L (grand U x - (E:ℂ) • x) := by
  rw [gen_apply, map_sub, map_smul]
  simp only [(occ_hermitian _).eq, centered, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul,
    Matrix.mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, transform_grand hL,
    Complex.ofReal_mul, Complex.ofReal_sub, mul_assoc ((U/2:ℝ):ℂ), sub_mul _ _ (transform L x a b),
    occ_identity]
  push_cast
  ring

end Hubbard.GraphPair.Reflect

namespace Hubbard.GraphPair.Reflect
open Matrix SpinBasis
variable {L : Graph Δ}

def link (i j : Site L) : Mat (SpinSet L) := (oneAnn i)ᴴ * oneAnn j

lemma link_self (i : Site L) : link i i = occ i := by
  ext a b
  rw [link, oneCre_mul, occ, diagonal_apply]
  by_cases ha : i ∈ a
  · rw [ite_eq_left ha, oneAnn_apply, ite_eq_right (Finset.notMem_erase _ _), Finset.insert_erase ha,
      ← signAt_insert (a.erase i), Finset.insert_erase ha]
    by_cases h : a = b
    · subst b
      simp [occVal,ha,signAt_sq]
    simp [h]
  simp [ha,occVal]

lemma link_adj (i j : Site L) : (link i j)ᴴ = link j i := by
  simp [link]

lemma ann_link (i j k : Site L) :
    oneAnn i * link j k - link j k * oneAnn i = if i = j then oneAnn k else 0 := by
  obtain ⟨x,hx⟩ := (transform L).surjective 1
  have hh := congrArg (fun T : Op L => transform L (T x))
    (ann_bilinear (i,0) (j,0) (k,0))
  simp only [bracket, LinearMap.sub_apply, mul_apply_eq_comp, map_sub, up_ann, up_cre,
    hx, mul_one, Prod.mk.injEq, and_true] at hh
  rw [link, Matrix.mul_assoc (oneAnn j)ᴴ]
  by_cases h : i = j
  · simpa only [h,ite_true,up_ann,hx,mul_one] using hh
  · simpa only [ite_eq_right h,LinearMap.zero_apply,map_zero] using hh

lemma link_cre (i j k : Site L) :
    link i j * (oneAnn k)ᴴ - (oneAnn k)ᴴ * link i j =
      if j = k then (oneAnn i)ᴴ else 0 := by
  have hh := congrArg Matrix.conjTranspose (ann_link k j i)
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, link_adj] at hh
  by_cases h : j = k
  · simpa [h] using hh
  · simpa [h, Ne.symm h] using hh

lemma link_bracket (i j k l : Site L) :
    link i j * link k l - link k l * link i j =
      (if j=k then link i l else 0) - (if l=i then link k j else 0) := by
  have he : link i j * link k l - link k l * link i j =
      (oneAnn i)ᴴ * (oneAnn j * link k l - link k l * oneAnn j) -
        (link k l * (oneAnn i)ᴴ - (oneAnn i)ᴴ * link k l) * oneAnn j := by
    unfold link
    noncomm_ring
  rw [he, ann_link, link_cre]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, link]

lemma total_link (i j : Site L) :
    (∑ k : Site L, occ k) * link i j - link i j * (∑ k : Site L, occ k) = 0 := by
  simp only [← link_self, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    link_bracket]
  simp only [Finset.sum_sub_distrib, Fintype.sum_ite_eq, Fintype.sum_ite_eq', sub_self]

lemma kinetic_link (i j : Site L) :
    kinetic L * link i j - link i j * kinetic L =
      (∑ k, ((-hopping k i : ℝ) : ℂ) • link k j) -
        ∑ k, ((-hopping j k : ℝ):ℂ) • link i k := by
  have he : kinetic L = ∑ k : Site L, ∑ l : Site L, ((-hopping k l : ℝ) : ℂ) • link k l :=
    rfl
  simp only [he, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    ← Finset.sum_sub_distrib, ← smul_sub, link_bracket]
  simp only [smul_sub, smul_ite, smul_zero, Finset.sum_sub_distrib,
    Fintype.sum_ite_eq']
  rw [Finset.sum_comm (f := fun k l => if j = k then ((-hopping k l : ℝ):ℂ) • link i l else 0)]
  simp only [Fintype.sum_ite_eq]

lemma centered_link (U E : ℝ) (i j : Site L) :
    centered L U E * link i j - link i j * centered L U E =
      (∑ k, ((-hopping k i : ℝ) : ℂ) • link k j) -
        ∑ k, ((-hopping j k : ℝ):ℂ) • link i k := by
  simp only [centered, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [sub_sub_sub_cancel_right, add_sub_add_comm, ← smul_sub, total_link, smul_zero,
    add_zero, kinetic_link]

lemma link_left (i j : Site L) (X : Mat (SpinSet L)) :
    ip (link i j * X) (link i j * X) ≤ ip X X := by
  obtain ⟨x,rfl⟩ := (transform L).surjective X
  rw [link, ← up_hop, transform_ip, transform_ip, mul_apply_eq_comp]
  exact (cre_bound _ _).trans (ann_bound _ _)

end Hubbard.GraphPair.Reflect

namespace Hubbard.GraphPair.Reflect
open Matrix SpinBasis
variable {L : Graph Δ}

def adjusted (x : State L) : Mat (SpinSet L) :=
  Matrix.of fun a b => (-1:ℂ)^(a.card*(a.card-1)/2) * transform L x a b

def magOp (i : Site L) : Op L := (checker i:ℂ) • (cre (i,1) * ann (i,0))

def rowSign (n : ℕ) : ℂ := (-1:ℂ)^(n*(n-1)/2)

lemma rowSign_succ (n : ℕ) : rowSign (n+1) = rowSign n * (-1:ℂ)^n := by
  have he : (n+1)*n = n*(n-1)+2*n := by
    cases n
    · simp
    · rw [Nat.add_sub_cancel]
      ring
  rw [rowSign, rowSign, ← pow_add, Nat.add_sub_cancel]
  congr 1
  omega

def rowPhase (L : Graph Δ) : Mat (SpinSet L) :=
  diagonal fun a => rowSign a.card

lemma adjusted_eq (x : State L) : adjusted x = rowPhase L * transform L x := by
  ext a b
  rw [rowPhase, diagonal_mul]
  rfl

lemma adjusted_smul (c : ℂ) (x : State L) : adjusted (c • x) = c • adjusted x := by
  rw [adjusted_eq,adjusted_eq,map_smul,mul_smul_comm]

lemma adjusted_sum {ι : Type} [Fintype ι] (x : ι → State L) :
    adjusted (∑ i, x i) = ∑ i, adjusted (x i) := by
  simp only [adjusted_eq,map_sum,Finset.mul_sum]

lemma rowPhase_unit (L : Graph Δ) : (rowPhase L)ᴴ * rowPhase L = 1 := by
  rw [rowPhase,diagonal_conjTranspose,diagonal_mul_diagonal]
  suffices hh : (fun a : SpinSet L => star (rowSign a.card) * rowSign a.card) = fun _ => 1 by
    simp only [Pi.star_apply,hh,diagonal_one]
  funext a
  simp only [rowSign,star_pow,star_neg,star_one,← mul_pow,neg_mul_neg,one_mul,one_pow]

theorem adjusted_overlap (x y : State L) :
    ((adjusted x)ᴴ * adjusted y).trace = overlap x y := by
  rw [adjusted_eq,adjusted_eq,conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (rowPhase L)ᴴ, rowPhase_unit, one_mul, transform_overlap]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]
  exact Finset.sum_comm

lemma adjusted_ip (x y : State L) : ip (adjusted x) (adjusted y) = dotR x y :=
  congrArg Complex.re (adjusted_overlap x y)

lemma adjusted_ann_mul (i : Site L) (x : State L) (A : Mat (SpinSet L)) (a b : SpinSet L) :
    (oneAnn i * adjusted x * A) a b =
      rowSign a.card * (-1:ℂ)^a.card * (transform L (ann (i,0) x) * A) a b := by
  rw [up_ann, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  apply Fintype.sum_congr
  intro c
  rw [oneAnn_mul,oneAnn_mul,adjusted_eq,rowPhase,diagonal_mul]
  by_cases ha : i ∈ a
  · simp [ha]
  rw [ite_eq_right ha,ite_eq_right ha,Finset.card_insert_of_notMem ha,rowSign_succ]
  ring

theorem adjusted_mag (i : Site L) (x : State L) :
    adjusted (magOp i x) = oneAnn i * adjusted x * (oneAnn i)ᴴ := by
  ext a b
  rw [magOp,LinearMap.smul_apply,mul_apply_eq_comp,adjusted_smul,Matrix.smul_apply,
    adjusted_ann_mul,adjusted_eq,rowPhase,diagonal_mul,down_cre,downSign,smul_eq_mul]
  have hs : (checker i:ℂ)^2 = 1 := by exact_mod_cast checker_sq i
  calc
    _ = (checker i:ℂ)^2 * (rowSign a.card * (-1:ℂ)^a.card *
      (transform L (ann (i,0) x) * (oneAnn i)ᴴ) a b) := by ring
    _ = _ := by rw [hs,one_mul]

theorem adjusted_pair (i j : Site L) (x : State L) :
    adjusted (ann (j,1) (ann (i,0) x)) = (checker j:ℂ) • (oneAnn i * adjusted x * oneAnn j) := by
  ext a b
  rw [Matrix.smul_apply, adjusted_ann_mul, adjusted_eq,rowPhase,diagonal_mul,
    down_ann,downSign,smul_eq_mul]
  ring

lemma link_phase (i j : Site L) :
    link i j * rowPhase L = rowPhase L * link i j := by
  ext a b
  rw [rowPhase,mul_diagonal,diagonal_mul,link,oneCre_mul]
  by_cases ha : i ∈ a
  · rw [ite_eq_left ha,oneAnn_apply]
    by_cases hj : j ∈ a.erase i
    · simp [hj]
    rw [ite_eq_right hj]
    by_cases hb : insert j (a.erase i) = b
    · subst b
      rw [Finset.card_insert_of_notMem hj, Finset.card_erase_add_one ha, mul_comm]
    simp [hb]
  simp [ha]

lemma occ_phase (i : Site L) : occ i * rowPhase L = rowPhase L * occ i := by
  rw [← link_self, link_phase]

lemma centered_phase (L : Graph Δ) (U E : ℝ) :
    centered L U E * rowPhase L = rowPhase L * centered L U E := by
  have he : kinetic L = ∑ i : Site L, ∑ j : Site L, ((-hopping i j : ℝ):ℂ) • link i j := rfl
  simp only [centered,he,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
    mul_smul_comm,smul_mul_assoc,mul_one,one_mul,Finset.sum_mul,Finset.mul_sum,occ_phase,link_phase]

theorem adjusted_gen (hL : L.Bipartite) (U E : ℝ) (x : State L) :
    gen (centered L U E) occ U (adjusted x) =
      adjusted (grand U x - (E:ℂ) • x) := by
  rw [adjusted_eq,adjusted_eq, ← gen_grand hL, gen_apply,gen_apply,
    Matrix.mul_sub,Matrix.mul_add,mul_smul_comm,Finset.mul_sum]
  simp only [← Matrix.mul_assoc, centered_phase, occ_phase]

theorem adjusted_energy (hL : L.Bipartite) (U E : ℝ) (x : State L) :
    ip (adjusted x) (gen (centered L U E) occ U (adjusted x)) =
      dotR x (grand U x) - E * dotR x x := by
  rw [adjusted_gen hL,adjusted_ip,dr_sub,dotR_rmul]

end Hubbard.GraphPair.Reflect

namespace Hubbard.GraphPair
variable {L : Graph Δ}

lemma dot_sub_r (x y z : State L) : dotR x (y-z) = dotR x y - dotR x z := by
  simp [dotR, ov_sub]

lemma dot_sub_l (x y z : State L) : dotR (x-y) z = dotR x z - dotR y z := by
  rw [dotR_comm, dot_sub_r, dotR_comm z x, dotR_comm z y]

lemma bracket_skew (A B : Op L)
    (ha : ∀ y z, dotR (A y) z = dotR y (A z))
    (hb : ∀ y z, dotR (B y) z = dotR y (B z)) (y z : State L) :
    dotR (bracket A B y) z = -dotR y (bracket A B z) := by
  simp only [bracket, LinearMap.sub_apply, mul_apply_eq_comp, dot_sub_l, dot_sub_r, ha, hb]
  ring

lemma bracket_symmetric (A B : Op L)
    (ha : ∀ y z, dotR (A y) z = dotR y (A z))
    (hb : ∀ y z, dotR (B y) z = -dotR y (B z)) (y z : State L) :
    dotR (bracket A B y) z = dotR y (bracket A B z) := by
  simp only [bracket, LinearMap.sub_apply, mul_apply_eq_comp, dot_sub_l, dot_sub_r, ha, hb]
  ring

end Hubbard.GraphPair

/-! ## Rotations mixing up particles and down holes -/
namespace Hubbard.GraphPair.Pseudospin
variable {L : Graph Δ}

lemma nmOp (A B : Op L) : -A * B = -(A * B) := neg_mul A B
lemma mnOp (A B : Op L) : A * -B = -(A * B) := mul_neg A B
lemma nmnOp (A B : Op L) : -A * -B = A * B := neg_mul_neg A B

def make (a b : Mode L) := cre a * cre b
def drop (a b : Mode L) := ann b * ann a
def rotor (a b : Mode L) := make a b - drop a b

lemma make_first {a b : Mode L} (h : a ≠ b) : make a b * cre a = 0 := by
  rw [make, mul_assoc, cre_cre b a h.symm, mnOp, ← mul_assoc, cre_nil, zero_mul, neg_zero]

lemma make_last (a b : Mode L) : make a b * cre b = 0 := by
  rw [make, mul_assoc, cre_nil, mul_zero]

lemma drop_first (a b : Mode L) : drop a b * ann a = 0 := by
  rw [drop, mul_assoc, ann_nil, mul_zero]

lemma drop_last {a b : Mode L} (h : a ≠ b) : drop a b * ann b = 0 := by
  rw [drop, mul_assoc, ann_ann a b h, mnOp, ← mul_assoc, ann_nil, zero_mul, neg_zero]

lemma make_sq {a b : Mode L} (h : a ≠ b) : make a b * make a b = 0 := by
  change make a b * (cre a * cre b) = 0
  rw [← mul_assoc, make_first h, zero_mul]

lemma drop_sq {a b : Mode L} (h : a ≠ b) : drop a b * drop a b = 0 := by
  change drop a b * (ann b * ann a) = 0
  rw [← mul_assoc, drop_last h, zero_mul]

lemma empty_number (a : Mode L) : 1 - number a = ann a * cre a :=
  (eq_sub_of_add_eq (car_same a)).symm

lemma make_drop {a b : Mode L} (h : a ≠ b) :
    make a b * drop a b = number a * number b := by
  rw [make, drop, mul_assoc, ← mul_assoc (cre b)]
  change cre a * (number b * ann a) = _
  rw [(ann_number_comm a b h).symm.eq, ← mul_assoc]
  rfl

lemma drop_make {a b : Mode L} (h : a ≠ b) :
    drop a b * make a b = (1 - number a) * (1 - number b) := by
  rw [drop, make, mul_assoc, ← mul_assoc (ann a), ← empty_number,
    ← mul_assoc, mul_sub, mul_one, (ann_number_comm b a h.symm).eq]
  have he : ann b - number a * ann b = (1 - number a) * ann b := by rw [sub_mul, one_mul]
  rw [he, mul_assoc, ← empty_number]

lemma drop_idem {a b : Mode L} (h : a ≠ b) : drop a b * make a b * drop a b = drop a b := by
  have he (c : Mode L) (hc : drop a b * ann c = 0) : drop a b * number c = drop a b := by
    rw [show number c = 1 - ann c * cre c by rw [← empty_number, sub_sub_cancel]]
    rw [mul_sub, mul_one, ← mul_assoc, hc, zero_mul, sub_zero]
  rw [mul_assoc, make_drop h, ← mul_assoc, he a (drop_first a b), he b (drop_last h)]

lemma make_idem {a b : Mode L} (h : a ≠ b) : make a b * drop a b * make a b = make a b := by
  have he (c : Mode L) (hc : make a b * cre c = 0) : make a b * (1 - number c) = make a b := by
    rw [mul_sub, mul_one, number, ← mul_assoc, hc, zero_mul, sub_zero]
  rw [mul_assoc, drop_make h, ← mul_assoc, he a (make_first h), he b (make_last a b)]

lemma rotor_cube {a b : Mode L} (h : a ≠ b) :
    rotor a b * rotor a b * rotor a b = -rotor a b := by
  simp only [rotor, sub_mul, mul_sub, make_sq h, drop_sq h, zero_mul, make_idem h,
    drop_idem h, mul_assoc (make a b) (drop a b) (drop a b),
    mul_assoc (drop a b) (make a b) (make a b), mul_zero]
  abel

lemma rotor_swap {a b : Mode L} (h : a ≠ b) : rotor b a = -rotor a b := by
  rw [rotor, rotor, make, make, drop, drop, ann_ann a b h, cre_cre b a h.symm]
  abel

lemma rotor_ann {a b : Mode L} (h : a ≠ b) :
    ann a * rotor a b = rotor a b * ann a + cre b ∧
    rotor a b * ann a * rotor a b = 0 := by
  have hz : ann a * drop a b = 0 := by
    rw [drop, ← mul_assoc, ann_ann a b h, nmOp, mul_assoc, ann_nil, mul_zero, neg_zero]
  have hm : ann a * make a b = make a b * ann a + cre b := by
    rw [make, ← mul_assoc, eq_sub_of_add_eq (car_same a), sub_mul, one_mul,
        mul_assoc, ann_cre a b h, mnOp, ← mul_assoc]
    abel
  have he : rotor a b * ann a = make a b * ann a := by
    rw [rotor, sub_mul, drop_first, sub_zero]
  have hc : ann a * rotor a b = rotor a b * ann a + cre b := by
    rw [he, rotor, mul_sub, hz, sub_zero, hm]
  refine ⟨hc, ?_⟩
  rw [he, mul_assoc, hc, he, mul_add, ← mul_assoc, make_sq h, zero_mul, make_last, zero_add]

lemma rotor_cre {a b : Mode L} (h : a ≠ b) :
    cre a * rotor a b = rotor a b * cre a + ann b ∧
    rotor a b * cre a * rotor a b = 0 := by
  have hz : cre a * make a b = 0 := by
    rw [make, ← mul_assoc, cre_nil, zero_mul]
  have hm : cre a * drop a b = drop a b * cre a - ann b := by
    rw [drop, ← mul_assoc, cre_ann a b h, nmOp, mul_assoc, mul_assoc,
        eq_sub_of_add_eq (car_same a), mul_sub, mul_one]
    abel
  have he : rotor a b * cre a = -(drop a b * cre a) := by
    rw [rotor, sub_mul, make_first h, zero_sub]
  have hc : cre a * rotor a b = rotor a b * cre a + ann b := by
    rw [he, rotor, mul_sub, hz, hm]
    abel
  refine ⟨hc, ?_⟩
  rw [he, nmOp, mul_assoc, hc, he, mul_add, mnOp, ← mul_assoc, drop_sq h,
    zero_mul, drop_last h, neg_zero, zero_add, neg_zero]

def halfRoot : ℂ := (Real.sqrt (1/2) : ℂ)

lemma halfRoot_sq : halfRoot ^ 2 = 1/2 := by
  rw [halfRoot, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

def turn (G : Op L) (t : ℂ) : Op L :=
  1 + (1 - halfRoot) • (G * G) + (halfRoot * t) • G

lemma turn_cancel {G : Op L} (hg : G * G * G = -G)
    {t : ℂ} (ht : t^2 = 1) : turn G (-t) * turn G t = 1 := by
  have hh : G * G * (G * G) = -(G * G) := by rw [← mul_assoc, hg, nmOp]
  have hi : G * (G * G) = -G := by rw [← mul_assoc, hg]
  simp only [turn, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hh, hg, hi]
  match_scalars <;> ring_nf
  rw [ht, halfRoot_sq]
  ring

lemma turn_field {G c e : Op L} (hc : c * G = G * c + e)
    (he : e * G = G * e - c) (hz : G * c * G = 0) (hw : G * e * G = 0)
    {t : ℂ} (ht : t^2 = 1) : c * turn G t = turn G t * (halfRoot • (c + t • e)) := by
  have hGc : G * G * c = -(G * e) := by
    rw [mul_assoc, show G * c = c * G - e by rw [hc, add_sub_cancel_right],
      mul_sub, ← mul_assoc, hz, zero_sub]
  have hGe : G * G * e = G * c := by
    rw [mul_assoc, show G * e = e * G + c by rw [he, sub_add_cancel], mul_add, ← mul_assoc,
      hw, zero_add]
  have hcG : c * (G * G) = G * e - c := by
    rw [← mul_assoc, hc, add_mul, hz, zero_add, he]
  simp only [turn, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    hcG, hc, hGc, hGe]
  match_scalars <;> ring_nf
  rw [ht, halfRoot_sq]
  ring

lemma turn_swap {a b : Mode L} (h : a ≠ b) (t : ℂ) :
    turn (rotor b a) (-t) = turn (rotor a b) t := by
  rw [rotor_swap h]
  simp [turn, nmnOp]

lemma turn_ann {a b : Mode L} (h : a ≠ b) {t : ℂ} (ht : t^2 = 1) :
    ann a * turn (rotor a b) t =
    turn (rotor a b) t * (halfRoot • (ann a + t • cre b)) := by
  obtain ⟨hc, hz⟩ := rotor_ann h
  obtain ⟨he, hw⟩ := rotor_cre h.symm
  rw [rotor_swap h, mnOp, nmOp] at he
  rw [rotor_swap h, nmOp, nmnOp] at hw
  exact turn_field hc (by rw [← neg_inj, he]; abel) hz hw ht

lemma turn_cre {a b : Mode L} (h : a ≠ b) {t : ℂ} (ht : t^2 = 1) :
    cre a * turn (rotor a b) t =
    turn (rotor a b) t * (halfRoot • (cre a + t • ann b)) := by
  obtain ⟨hc, hz⟩ := rotor_cre h
  obtain ⟨he, hw⟩ := rotor_ann h.symm
  rw [rotor_swap h, mnOp, nmOp] at he
  rw [rotor_swap h, nmOp, nmnOp] at hw
  exact turn_field hc (by rw [← neg_inj, he]; abel) hz hw ht

lemma rotor_adj (a b : Mode L) (x y : State L) :
    overlap (rotor a b x) y = -overlap x (rotor a b y) := by
  have hs (u v w : State L) : overlap (u-v) w = overlap u w - overlap v w := by
    rw [← ov_flip, ov_sub, star_sub, ov_flip, ov_flip]
  simp only [rotor, make, drop, LinearMap.sub_apply, mul_apply_eq_comp, hs, adj_cre, adj_ann,
    ov_sub, neg_sub]

lemma turn_unit {a b : Mode L} (h : a ≠ b) {t : ℂ} (ht : t^2 = 1) (hs : star t = t)
    (x y : State L) : overlap (turn (rotor a b) t x) (turn (rotor a b) t y) = overlap x y := by
  have hf : star halfRoot = halfRoot := by simp [halfRoot]
  have ha (u v w : State L) : overlap (u+v) w = overlap u w + overlap v w := by
    rw [← ov_flip, ov_add, star_add, ov_flip, ov_flip]
  have hadj (u v : State L) : overlap (turn (rotor a b) t u) v =
      overlap u (turn (rotor a b) (-t) v) := by
    simp only [turn, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
      mul_apply_eq_comp, ha, ov_add, ov_smul_left, ov_smul, rotor_adj, star_sub, star_one, star_mul,
      hs, hf]
    ring
  rw [hadj, ← mul_apply_eq_comp, turn_cancel (rotor_cube h) ht, one_apply_eq_self]

lemma charge_pair {a b : Mode L} (h : a ≠ b) :
    number a + number b - 1 = make a b * drop a b - drop a b * make a b := by
  rw [make_drop h, drop_make h, sub_mul, one_mul, mul_sub, mul_one]
  abel

lemma turn_potential {a b : Mode L} (h : a ≠ b) (t u : ℂ) :
    Commute (u • (make a b * drop a b) - (u/2) • (number a + number b)) (turn (rotor a b) t) := by
  have he : u • (make a b * drop a b) - (u/2) • (number a + number b) =
      (-(u/2)) • (1 + rotor a b * rotor a b) := by
    rw [eq_add_of_sub_eq (charge_pair h)]
    simp only [rotor, mul_sub, sub_mul, make_sq h, drop_sq h]
    module
  have hg : Commute (rotor a b) (turn (rotor a b) t) := by
    let hc := Commute.refl (rotor a b)
    exact ((Commute.one_right _).add_right ((hc.mul_right hc).smul_right _)).add_right
      (hc.smul_right _)
  rw [he]
  exact ((Commute.one_left _).add_left (hg.mul_left hg)).smul_left _

end Hubbard.GraphPair.Pseudospin

namespace Hubbard.GraphPair.Pseudospin
variable {L : Graph Δ}

def sign (i : Site L) : ℂ := checker i

lemma sign_sq (i : Site L) : sign i ^ 2 = 1 := by
  rw [sign, ← Complex.ofReal_pow, checker_sq, Complex.ofReal_one]

def siteTurn (i : Site L) : Op L := turn (rotor (i,0) (i,1)) (sign i)

def Away (T : Op L) (i : Site L) : Prop :=
  ∀ s : Spin, Commute (ann (i,s)) T ∧ Commute (cre (i,s)) T

lemma Away.mul {A B : Op L} {i : Site L} (ha : Away A i) (hb : Away B i) : Away (A*B) i :=
  fun s => ⟨(ha s).1.mul_right (hb s).1, (ha s).2.mul_right (hb s).2⟩

lemma comm_turn {A G : Op L} (t : ℂ) (h : Commute A G) : Commute A (turn G t) :=
  ((Commute.one_right _).add_right ((h.mul_right h).smul_right _)).add_right (h.smul_right _)

lemma two_swaps {A B C : Op L} (h : A*B = -(B*A)) (k : A*C = -(C*A)) :
    Commute A (B*C) := by
  change A * (B*C) = B*C*A
  rw [← mul_assoc, h, nmOp, mul_assoc, k, mnOp, neg_neg, mul_assoc]

lemma site_away {i j : Site L} (h : i ≠ j) : Away (siteTurn j) i := by
  intro s
  have hn (t : Spin) : (i,s) ≠ (j,t) := fun he => h (congrArg Prod.fst he)
  constructor
  · apply comm_turn
    exact (two_swaps (ann_cre _ _ (hn 0)) (ann_cre _ _ (hn 1))).sub_right
      (two_swaps (ann_ann _ _ (hn 1)) (ann_ann _ _ (hn 0)))
  · apply comm_turn
    exact (two_swaps (cre_cre _ _ (hn 0)) (cre_cre _ _ (hn 1))).sub_right
      (two_swaps (cre_ann _ _ (hn 1)) (cre_ann _ _ (hn 0)))

lemma Away.local_comm {T : Op L} {i : Site L} (h : Away T i) : Commute T (siteTurn i) := by
  apply comm_turn
  exact (((h 0).2.mul_left (h 1).2).sub_left ((h 1).1.mul_left (h 0).1)).symm

def Factors (R : Op L) (i : Site L) : Prop := ∃ T : Op L, Away T i ∧ R = siteTurn i * T

lemma site_product (S : Finset (Site L)) : ∃ R : Op L,
    (∀ x y, overlap (R x) (R y) = overlap x y) ∧ (∀ i ∈ S, Factors R i) ∧
    ∀ i ∉ S, Away R i := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, fun _ _ => rfl, by simp, fun _ _ _ => ⟨Commute.one_right _, Commute.one_right _⟩⟩
  | @insert i S hi ih =>
    obtain ⟨T, ht, hf, ha⟩ := ih
    refine ⟨siteTurn i * T, ?_, ?_, ?_⟩
    · intro x y
      have hs : star (sign i) = sign i := by simp [sign]
      rw [mul_apply_eq_comp, mul_apply_eq_comp, siteTurn,
        turn_unit (by simp) (sign_sq i) hs, ht]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨T, ha _ hi, rfl⟩
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      obtain ⟨U, hu, he⟩ := hf j hj
      refine ⟨siteTurn i * U, (site_away hji).mul hu, ?_⟩
      rw [he, ← mul_assoc, (site_away hji).local_comm.eq, mul_assoc]
    · intro j hj
      simp only [Finset.mem_insert, not_or] at hj
      exact (site_away hj.1).mul (ha _ hj.2)

lemma global_turn (L : Graph Δ) : ∃ R : Op L, (∀ x y, overlap (R x) (R y) = overlap x y) ∧
    ∀ i : Site L, Factors R i := by
  obtain ⟨R, hr, hf, _⟩ := site_product (Finset.univ : Finset (Site L))
  exact ⟨R, hr, fun i => hf i (Finset.mem_univ _)⟩

lemma lift_local {A B R : Op L} {i : Site L} (h : Factors R i)
    (he : A * siteTurn i = siteTurn i * B)
    (hc : ∀ T, Away T i → Commute B T) : A * R = R * B := by
  obtain ⟨T, ht, rfl⟩ := h
  rw [← mul_assoc, he, mul_assoc, (hc T ht).eq, mul_assoc]

variable {R : Op L} {i : Site L}

lemma Factors.potential (h : Factors R i) (u : ℂ) :
    Commute (u • (make (i,0) (i,1) * drop (i,0) (i,1)) -
        (u/2) • (number (i,0) + number (i,1))) R := by
  have hh := turn_potential (a := (i,0)) (b := (i,1)) (by simp) (sign i) u
  apply lift_local h hh.eq
  intro T ht
  have hd := ((ht 0).2.mul_left (ht 1).2).mul_left ((ht 1).1.mul_left (ht 0).1)
  have hn (s : Spin) : Commute (number (i,s)) T := (ht s).2.mul_left (ht s).1
  exact (hd.smul_left _).sub_left (((hn 0).add_left (hn 1)).smul_left _)

lemma Factors.up_ann (h : Factors R i) :
    ann (i,0) * R = R * (halfRoot • (ann (i,0) + sign i • cre (i,1))) := by
  apply lift_local h (turn_ann (by simp) (sign_sq i))
  intro T ht
  exact ((ht 0).1.add_left ((ht 1).2.smul_left _)).smul_left _

lemma Factors.up_cre (h : Factors R i) :
    cre (i,0) * R = R * (halfRoot • (cre (i,0) + sign i • ann (i,1))) := by
  apply lift_local h (turn_cre (by simp) (sign_sq i))
  intro T ht
  exact ((ht 0).2.add_left ((ht 1).1.smul_left _)).smul_left _

lemma Factors.down_ann (h : Factors R i) :
    ann (i,1) * R = R * (halfRoot • (ann (i,1) + (-sign i) • cre (i,0))) := by
  apply lift_local h
  · rw [siteTurn, ← turn_swap (by simp)]
    exact turn_ann (by simp) (by rw [neg_sq, sign_sq])
  · intro T ht
    exact ((ht 1).1.add_left ((ht 0).2.smul_left _)).smul_left _

lemma Factors.down_cre (h : Factors R i) :
    cre (i,1) * R = R * (halfRoot • (cre (i,1) + (-sign i) • ann (i,0))) := by
  apply lift_local h
  · rw [siteTurn, ← turn_swap (by simp)]
    exact turn_cre (by simp) (by rw [neg_sq, sign_sq])
  · intro T ht
    exact ((ht 1).2.add_left ((ht 0).1.smul_left _)).smul_left _

end Hubbard.GraphPair.Pseudospin

namespace Hubbard.GraphPair
open Finset
variable {L : Graph Δ}

namespace Pseudospin

def bond (i j : Site L) : Op L :=
  cre (i,0) * ann (j,0) + cre (j,1) * ann (i,1)

def bondW (i j : Site L) : ℂ := ↑(-hopping i j)

lemma bond_identity (A B C D : Op L) (t : ℂ) (ht : t^2 = 1)
    (hba : B * A = -(A * B)) (hcd : C * D = -(D * C))
    (hda : D * A = -(A * D)) (hbc : B * C = -(C * B)) :
    (halfRoot • (A + t • C)) * (halfRoot • (B + (-t) • D)) +
    (halfRoot • (D + t • B)) * (halfRoot • (C + (-t) • A)) = A * B + D * C := by
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, hba, hcd, hda, hbc]
  match_scalars <;> ring_nf
  all_goals rw [ht, halfRoot_sq]
  all_goals ring

lemma bond_comm {R : Op L} {i j : Site L} (hL : L.Bipartite)
    (hi : Factors R i) (hj : Factors R j) : Commute (bondW i j • bond i j) R := by
  by_cases h : hopping i j = 0
  · simp [bondW, h]
  have hij : i ≠ j := by
    intro he
    subst i
    exact h (by simp [hopping, show j ∉ L.adj j from fun hh => hL j j hh rfl])
  have he : sign j = -sign i := by
    rw [sign, sign, checker_edge hL h, Complex.ofReal_neg, neg_neg]
  have hn (s t : Spin) : (j,s) ≠ (i,t) := fun e => hij (congrArg Prod.fst e.symm)
  apply Commute.smul_left
  change bond i j * R = R * bond i j
  rw [bond, add_mul, mul_assoc, hj.up_ann, ← mul_assoc, hi.up_cre, mul_assoc,
    mul_assoc (cre (j,1)), hi.down_ann, ← mul_assoc (cre (j,1)), hj.down_cre,
    mul_assoc, ← mul_add, he, neg_neg]
  rw [bond_identity _ _ _ _ _ (sign_sq i) (ann_cre _ _ (hn 0 0)) (ann_cre _ _ (hn 1 1).symm)
    (cre_cre _ _ (hn 1 0)) (ann_ann _ _ (hn 0 1))]

lemma bond_symm (i j : Site L) : bondW i j = bondW j i := by
  unfold bondW
  rw [hopping_symm i j]

lemma edge_sum (U : ℝ) :
    (∑ p : HopIdx L, hWeight U (.inr p) • hTerm (.inr p)) =
    ∑ i : Site L, ∑ j : Site L, bondW i j • bond i j := by
  have hp (i : Site L) :
      (∑ p : Site L × Spin, hWeight U (.inr (i,p)) • hTerm (.inr (i,p))) =
      (∑ j : Site L, bondW i j • (cre (i,0) * ann (j,0))) +
      ∑ j : Site L, bondW i j • (cre (i,1) * ann (j,1)) := by
    rw [Fintype.sum_prod_type, ← sum_add_distrib]
    apply Fintype.sum_congr
    intro j
    rw [Fin.sum_univ_two]
    rfl
  rw [Fintype.sum_prod_type]
  simp only [hp, bond, smul_add, sum_add_distrib]
  congr 1
  rw [sum_comm]
  apply Fintype.sum_congr
  intro i
  apply Fintype.sum_congr
  intro j
  rw [bond_symm]

lemma comm_sum {ι : Type} [Fintype ι] {A : ι → Op L} {R : Op L}
    (h : ∀ i, Commute (A i) R) : Commute (∑ i, A i) R := by
  change (∑ i, A i) * R = R * (∑ i, A i)
  rw [sum_mul, mul_sum]
  exact Fintype.sum_congr _ _ fun i => (h i).eq

lemma global_comm {R : Op L} (h : ∀ i, Factors R i) (U : ℝ) (hL : L.Bipartite) :
    Commute R (grand U) := by
  apply Commute.symm
  have hN : totalN L = ∑ i : Site L, ∑ s : Spin, number (i,s) := by
    rw [totalN, Fintype.sum_prod_type]
  rw [grand, ham, Fintype.sum_sum_type, edge_sum, hN,
    Finset.smul_sum, add_sub_right_comm, ← sum_sub_distrib]
  apply Commute.add_left
  · apply comm_sum
    intro i
    rw [Fin.sum_univ_two, Complex.ofReal_div, Complex.ofReal_ofNat]
    exact (h i).potential U
  · exact comm_sum (fun i => comm_sum fun j => bond_comm hL (h i) (h j))

end Pseudospin

end Hubbard.GraphPair

/-! ## Norm bounds and finite-dimensional variational lemmas -/
namespace Hubbard.GraphPair
variable {L : Graph Δ} {U : ℝ}

lemma sector_orthogonal {N M : ℕ} {x y : State L} (hx : Sector N x) (hy : Sector M y)
    (h : N ≠ M) : dotR x y = 0 := by
  rw [dotR, overlap, Finset.sum_eq_zero]
  · rfl
  · intro S _
    by_cases hz : x S = 0
    · simp [hz]
    · have hzy : y S = 0 := by_contra fun hh => h ((hx S hz).symm.trans (hy S hh))
      simp [hzy]

end Hubbard.GraphPair

namespace Hubbard.GraphPair
variable {L : Graph Δ}

lemma overlap_bound_pair {x y : State L} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : dotR x x ≤ a ^ 2) (hy : dotR y y ≤ b ^ 2) : ‖overlap x y‖ ≤ a*b := by
  have hc : ‖overlap x y‖ ^ 2 ≤ (a*b) ^ 2 := by
    calc
      _ ≤ (∑ S, ‖star (x S) * y S‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ = (∑ S, ‖x S‖ * ‖y S‖) ^ 2 := by
        simp only [Complex.norm_mul, Complex.star_def, Complex.norm_conj]
      _ ≤ dotR x x * dotR y y := by
        rw [dotR_eq_sum, dotR_eq_sum]
        exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul hx hy (by rw [dotR_eq_sum]; positivity) (sq_nonneg _)
  exact le_of_sq_le_sq hc (mul_nonneg ha hb)

end Hubbard.GraphPair

namespace Hubbard.GraphPair
variable {L : Graph Δ}

def stateLength (x : State L) : ℝ := Real.sqrt (dotR x x)

lemma length_nonneg (x : State L) : 0 ≤ stateLength x := Real.sqrt_nonneg _

lemma length_sq (x : State L) : stateLength x ^ 2 = dotR x x := by
  apply Real.sq_sqrt
  rw [dotR_eq_sum]
  positivity

lemma length_one {x : State L} (h : overlap x x = 1) : stateLength x = 1 := by
  rw [stateLength, normalized_dot h, Real.sqrt_one]

lemma length_zero : stateLength (0 : State L) = 0 := by
  simp [stateLength,dotR,overlap]

lemma dot_le_length (x y : State L) : dotR x y ≤ stateLength x * stateLength y :=
  (Complex.re_le_norm _).trans (overlap_bound_pair (length_nonneg x) (length_nonneg y)
    (length_sq x).symm.le (length_sq y).symm.le)

lemma length_add (x y : State L) :
    stateLength (x+y) ≤ stateLength x + stateLength y := by
  apply le_of_sq_le_sq _ (add_nonneg (length_nonneg _) (length_nonneg _))
  rw [length_sq, dr_add_left, dotR_add, dotR_add, dotR_comm y x,add_sq,
    length_sq,length_sq]
  linarith only [dot_le_length x y]

lemma length_times_unit {x : State L} (h : x ≠ 0) : (stateLength x : ℂ) • unitState x = x := by
  have hp : stateLength x ≠ 0 := (Real.sqrt_pos.mpr (dotR_pos h)).ne'
  change (stateLength x : ℂ) • (((stateLength x)⁻¹:ℝ):ℂ) • x = x
  rw [smul_smul, ← Complex.ofReal_mul,mul_inv_cancel₀ hp,Complex.ofReal_one,one_smul]

end Hubbard.GraphPair

namespace Hubbard.GraphPair.Reflect
open Finset
variable {L : Graph Δ}

def spinScore (A B : Op L) (ε : ℝ) (z : State L) : ℝ :=
  dotR z (A z) + ε * ‖overlap z (B z)‖^2

def spinGenerator (A B B' : Op L) (ε : ℝ) (z : State L) : Op L :=
  -A - (ε:ℂ) • (star (overlap z (B z)) • B + overlap z (B z) • B')

theorem spin_maximizer (A B : Op L) (ε : ℝ) :
    ∃ z, overlap z z = 1 ∧ ∀ w, overlap w w = 1 → spinScore A B ε w ≤ spinScore A B ε z := by
  have hc : IsCompact {y : State L | overlap y y = 1} := by
    apply (isCompact_closedBall (0 : State L) 1).of_isClosed_subset
    · exact isClosed_eq (continuous_overlap_map continuous_id continuous_id) continuous_const
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro S
    have h := normalized_dot hy
    rw [dotR_eq_sum] at h
    have ht : ‖y S‖ ^ 2 ≤ 1 :=
      (single_le_sum (f := fun R => ‖y R‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ S)).trans h.le
    nlinarith
  have hcont : Continuous (spinScore A B ε) := by
    have h (T : Op L) : Continuous (fun z => overlap z (T z)) :=
      continuous_overlap_map continuous_id T.continuous_of_finiteDimensional
    exact (Complex.continuous_re.comp (h A)).add (continuous_const.mul ((h B).norm.pow 2))
  obtain ⟨x,hx⟩ := exists_ground 0 L
  obtain ⟨z,hz,hm⟩ := hc.exists_isMaxOn ⟨x,hx.1.1⟩ hcont.continuousOn
  exact ⟨z,hz,isMaxOn_iff.mp hm⟩

lemma generator_value {B B' : Op L}
    (hb : ∀ x y, overlap (B x) y = overlap x (B' y))
    (A : Op L) (ε : ℝ) (z x y : State L) :
    dotR x (spinGenerator A B B' ε z y) =
      -dotR x (A y) - ε * ((star (overlap z (B z)) * overlap x (B y)).re +
        (star (overlap z (B z)) * overlap y (B x)).re) := by
  have hn : dotR x (-(A y)) = -dotR x (A y) := by
    rw [← neg_one_smul ℂ (A y), dotR, ov_smul, neg_one_mul, Complex.neg_re, dotR]
  rw [spinGenerator, LinearMap.sub_apply, LinearMap.neg_apply, dr_sub, hn,
    LinearMap.smul_apply, dotR_rmul, LinearMap.add_apply, dotR_add,
    LinearMap.smul_apply, LinearMap.smul_apply]
  simp only [dotR, ov_smul, ← hb, ← ov_flip y (B x), Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

lemma generator_gap {A B B' : Op L} {ε : ℝ} {z : State L}
    (hb : ∀ x y, overlap (B x) y = overlap x (B' y))
    (hm : ∀ w, overlap w w = 1 → spinScore A B ε w ≤ spinScore A B ε z)
    {w : State L} (hw : overlap w w = 1) :
    ε * ‖overlap w ((B - overlap z (B z) • (1 : Op L)) w)‖^2 ≤
      dotR w (spinGenerator A B B' ε z w) - dotR z (spinGenerator A B B' ε z z) := by
  have h := hm w hw
  rw [generator_value hb, generator_value hb, LinearMap.sub_apply,
    LinearMap.smul_apply, one_apply_eq_self, ov_sub, ov_smul, hw, mul_one]
  simp only [spinScore, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im] at h ⊢
  linarith only [h]

lemma homogeneous_gap {D C : Op L} {ε : ℝ}
    (h : ∀ w, overlap w w = 1 → ε * ‖overlap w (C w)‖^2 ≤ dotR w (D w))
    (w : State L) : ε * ‖overlap w (C w)‖^2 ≤ dotR w w * dotR w (D w) := by
  by_cases hw : w = 0
  · simp [hw, dotR, overlap]
  have hu := unit_overlap (dotR_pos hw)
  have hh := mul_le_mul_of_nonneg_left (h _ hu) (show 0 ≤ stateLength w ^ 4 by positivity)
  rw [← length_times_unit hw, map_smul, map_smul, ov_smul, ov_smul_left, dr_left, dr_left,
    dotR_rmul, dotR_rmul, normalized_dot hu, Complex.star_def, Complex.conj_ofReal,
    norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (length_nonneg _)]
  linarith only [hh]

lemma null_of_minimum {D : Op L} {z : State L}
    (hd : ∀ x y, dotR x (D y) = dotR y (D x))
    (hm : ∀ w, 0 ≤ dotR w (D w)) (hz : dotR z (D z) = 0) : D z = 0 := by
  let v := D z
  let b := dotR v (D z)
  let c := dotR v (D v)
  have hn (r : ℝ) : 0 ≤ c + r * (2*b) := by
    have h := hm (v + (r:ℂ) • z)
    simp only [map_add, map_smul, dotR_add, dr_add_left, dr_left, dotR_rmul,
      hz, hd z v] at h
    unfold c b
    linarith only [h]
  by_contra he
  have hb : 0 < b := dotR_pos he
  have h := hn ((-c - 1) / (2*b))
  rw [div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hb.ne')] at h
  linarith only [h]

/-- The maximizing state is an exact ground vector of its tangent operator.
The homogeneous estimate also controls the change in the complex mean. -/
theorem spin_tangent {A B B' : Op L} {ε : ℝ} {z : State L} (he : 0 < ε)
    (ha : ∀ x y, dotR x (A y) = dotR y (A x))
    (hb : ∀ x y, overlap (B x) y = overlap x (B' y))
    (hz : overlap z z = 1)
    (hm : ∀ w, overlap w w = 1 → spinScore A B ε w ≤ spinScore A B ε z) :
    let T := spinGenerator A B B' ε z
    let D := T - (dotR z (T z) : ℂ) • (1 : Op L)
    let C := B - overlap z (B z) • (1 : Op L)
    (∀ x y, dotR x (D y) = dotR y (D x)) ∧ D z = 0 ∧
      (∀ w, 0 ≤ dotR w (D w)) ∧
      ∀ w, ε * ‖overlap w (C w)‖^2 ≤ dotR w w * dotR w (D w) := by
  let T := spinGenerator A B B' ε z
  let D := T - (dotR z (T z) : ℂ) • (1 : Op L)
  let C := B - overlap z (B z) • (1 : Op L)
  have ht (x y : State L) : dotR x (T y) = dotR y (T x) := by
    unfold T
    rw [generator_value hb, generator_value hb, ha x y, add_comm]
  have hD (x y : State L) : dotR x (D y) =
      dotR x (T y) - dotR z (T z) * dotR x y := by
    unfold D
    rw [LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, dr_sub, dotR_rmul]
  have hd (x y : State L) : dotR x (D y) = dotR y (D x) := by
    rw [hD, hD, ht x y, dotR_comm x y]
  have hgap (w : State L) (hw : overlap w w = 1) :
      ε * ‖overlap w (C w)‖^2 ≤ dotR w (D w) := by
    rw [hD, normalized_dot hw, mul_one]
    exact generator_gap hb hm hw
  have hg := homogeneous_gap hgap
  have hn (w : State L) : 0 ≤ dotR w (D w) := by
    by_cases hw : w = 0
    · simp [hw, dotR, overlap]
    exact nonneg_of_mul_nonneg_right ((mul_nonneg he.le (sq_nonneg _)).trans (hg w)) (dotR_pos hw)
  have hzero : D z = 0 := null_of_minimum hd hn (by rw [hD, normalized_dot hz, mul_one, sub_self])
  exact ⟨hd,hzero,hn,hg⟩

end Hubbard.GraphPair.Reflect

namespace Hubbard.GraphPair
variable {L : Graph Δ} {a B K C E t : ℝ} {G A : Op L}

def shifted (G : Op L) (E : ℝ) : Op L := G - (E:ℂ) • 1

lemma shifted_apply (x : State L) : shifted G E x = G x - (E:ℂ) • x := by
  rw [shifted,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self]

lemma shifted_bracket_eq (G A : Op L) (E : ℝ) :
    bracket (shifted G E) A = bracket G A := by
  apply LinearMap.ext
  intro x
  simp only [bracket,LinearMap.sub_apply,mul_apply_eq_comp,shifted_apply,map_sub,map_smul]
  abel

end Hubbard.GraphPair

namespace Hubbard.GraphPair
open Finset
variable {L : Graph Δ}

def OpBound (A : Op L) (a : ℝ) : Prop :=
  ∀ x : State L, stateLength (A x) ≤ a * stateLength x

namespace OpBound
variable {A B : Op L} {a b : ℝ}

lemma mono (h : OpBound A a) (hab : a ≤ b) : OpBound A b :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right hab (length_nonneg _))

lemma mul (h : OpBound A a) (k : OpBound B b) (ha : 0 ≤ a) : OpBound (A*B) (a*b) := by
  intro x
  rw [mul_apply_eq_comp, mul_assoc]
  exact (h _).trans (mul_le_mul_of_nonneg_left (k _) ha)

lemma add (h : OpBound A a) (k : OpBound B b) : OpBound (A+B) (a+b) := by
  intro x
  rw [LinearMap.add_apply, add_mul]
  exact (length_add _ _).trans (add_le_add (h x) (k x))

lemma sub (h : OpBound A a) (k : OpBound B b) : OpBound (A-B) (a+b) := by
  intro x
  have he (z : State L) : stateLength (-z) = stateLength z := by
    simp [stateLength, dotR, overlap]
  rw [LinearMap.sub_apply, sub_eq_add_neg, add_mul]
  refine (length_add _ _).trans (add_le_add (h x) ?_)
  rw [he]
  exact k x

lemma smul (h : OpBound A a) (z : ℂ) : OpBound (z • A) (‖z‖ * a) := by
  intro x
  have he (v : State L) : stateLength (z • v) = ‖z‖ * stateLength v := by
    unfold stateLength
    simp only [dotR_eq_sum, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_sum,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  rw [LinearMap.smul_apply, he, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

lemma sum {ι : Type} {s : Finset ι} {T : ι → Op L} {D : ι → ℝ}
    (h : ∀ i ∈ s, OpBound (T i) (D i)) : OpBound (∑ i ∈ s, T i) (∑ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [OpBound, length_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

end OpBound

end Hubbard.GraphPair
