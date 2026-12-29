/-
Adapted from Benedikt Fauseweh, FullDensity.lean, 2026, Zenodo
https://doi.org/10.5281/zenodo.25394137 (CC BY 4.0)
https://creativecommons.org/licenses/by/4.0/
Changes by manybody-lab: split modules, expose intermediate lemmas and
port to Lean/mathlib 4.37.1 for reuse. See PROVENANCE.md.
-/
module

public import NoGo.Original.Polar

@[expose] public section

variable {Δ : ℕ}
noncomputable section

/-! ## A cyclic order with successive vertices at most three edges apart

We give a recursive construction. At a root x, explore one neighbor y in the
remaining graph. Explore x again after removing the component of y. Joining
the x list to the reversed y list gives a new order starting at x and ending
at a neighbor of x. The join uses at most three edges. -/
namespace Hubbard.GraphPair
variable {L : Graph Δ}

theorem Near.refl (r : ℕ) (i : Site L) : Near r i i := by
  cases r
  · exact rfl
  · exact Or.inl rfl

theorem Near.edge {i j : Site L} (h : j ∈ L.adj i) : Near 1 i j :=
  Or.inr ⟨j,h,rfl⟩

theorem Near.mono {r s : ℕ} {i j : Site L} (h : Near r i j) (hrs : r ≤ s) : Near s i j := by
  induction r generalizing i s with
  | zero =>
    change i = j at h
    exact h ▸ Near.refl _ _
  | succ r ih =>
    cases s with
    | zero => omega
    | succ s =>
      rcases h with rfl | ⟨k,hk,h⟩
      · exact Near.refl _ _
      · exact Or.inr ⟨k,hk,ih h (by omega)⟩

theorem Near.trans {r s : ℕ} {i j k : Site L} (h : Near r i j) (h' : Near s j k) :
    Near (r+s) i k := by
  induction r generalizing i with
  | zero =>
    change i = j at h
    rw [zero_add,h]
    exact h'
  | succ r ih =>
    rw [Nat.succ_add]
    rcases h with rfl | ⟨p,hp,h⟩
    · exact h'.mono (by omega)
    · exact Or.inr ⟨p,hp,ih h⟩

theorem Near.symm {r : ℕ} {i j : Site L} (h : Near r i j) : Near r j i := by
  induction r generalizing i with
  | zero =>
    change i = j at h
    exact h.symm
  | succ r ih =>
    rcases h with rfl | ⟨p,hp,h⟩
    · exact Near.refl _ _
    · exact (ih h).trans (Near.edge ((L.symm _ _).mp hp))

theorem visit (S : Finset (Site L)) (x : Site L) (hx : x ∈ S) :
    ∃ a : List (Site L), a.head? = some x ∧
      (∀ z ∈ a.getLast?, Near 1 z x) ∧ a.Nodup ∧ a.IsChain (Near 3) ∧
      (∀ z ∈ a, z ∈ S) ∧ (∀ z ∈ a, ∀ w ∈ S, w ∈ L.adj z → w ∈ a) := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    by_cases h : ∃ y ∈ S.erase x, y ∈ L.adj x
    · obtain ⟨y,hy,he⟩ := h
      obtain ⟨b,hb,hb',hbn,hbc,hbs,hbo⟩ := ih _ (Finset.erase_ssubset hx) y hy
      have hyb : y ∈ b := List.mem_of_mem_head? hb
      have hbs' : b.toFinset ⊆ S := by
        intro z hz
        exact (Finset.mem_erase.mp (hbs z (List.mem_toFinset.mp hz))).2
      have hx' : x ∈ S \ b.toFinset := by
        refine Finset.mem_sdiff.mpr ⟨hx,fun h => ?_⟩
        exact (Finset.mem_erase.mp (hbs x (List.mem_toFinset.mp h))).1 rfl
      obtain ⟨a,ha,ha',han,hac,has,hao⟩ :=
        ih _ (Finset.sdiff_ssubset hbs' ⟨y,List.mem_toFinset.mpr hyb⟩) x hx'
      refine ⟨a ++ b.reverse,?_,?_,?_,?_,?_,?_⟩
      · rw [List.head?_append_of_ne_nil _ (by rintro rfl; simp at ha),ha]
      · rw [List.getLast?_append_of_ne_nil _ (by simpa using List.ne_nil_of_mem hyb),
            List.getLast?_reverse,hb]
        intro z hz
        have hzy : z = y := (Option.mem_some_iff.mp hz).symm
        rw [hzy]
        exact (Near.edge he).symm
      · refine List.nodup_append.mpr ⟨han,List.nodup_reverse.mpr hbn,?_⟩
        intro z hz w hw hzw
        subst w
        exact (Finset.mem_sdiff.mp (has z hz)).2
          (List.mem_toFinset.mpr (List.mem_reverse.mp hw))
      · apply hac.append (List.isChain_reverse.mpr (hbc.imp (fun _ _ h => h.symm)))
        rw [List.head?_reverse]
        intro z hz w hw
        exact ((ha' z hz).trans (Near.edge he)).trans (hb' w hw).symm
      · intro z hz
        rcases List.mem_append.mp hz with hz|hz
        · exact (Finset.mem_sdiff.mp (has z hz)).1
        · exact hbs' (List.mem_toFinset.mpr (List.mem_reverse.mp hz))
      · intro z hz w hw hwz
        rw [List.mem_append,List.mem_reverse] at hz ⊢
        rcases hz with hz|hz
        · by_cases hw' : w ∈ b
          · exact Or.inr hw'
          · exact Or.inl (hao z hz w
              (Finset.mem_sdiff.mpr ⟨hw,mt List.mem_toFinset.mp hw'⟩) hwz)
        · by_cases hw' : w = x
          · exact Or.inl (hw' ▸ List.mem_of_mem_head? ha)
          · exact Or.inr (hbo z hz w (Finset.mem_erase.mpr ⟨hw',hw⟩) hwz)
    · refine ⟨[x],rfl,?_,List.nodup_singleton _,List.isChain_singleton _,?_,?_⟩
      · simpa using Near.refl 1 x
      · simpa using hx
      · intro z hz w hw hwz
        obtain rfl := List.mem_singleton.mp hz
        exact List.mem_singleton.mpr (by
          by_contra hn
          exact h ⟨w,Finset.mem_erase.mpr ⟨hn,hw⟩,hwz⟩)

section
local instance (G : Graph Δ) : NeZero G.n := NeZero.of_pos G.pos
open scoped Fin.CommRing

theorem cyclic_order (L : Graph Δ) :
    ∃ e : Fin L.n ≃ Site L, ∀ k : Fin L.n, Near 3 (e k) (e (k + 1)) := by
  let x : Site L := ⟨0,L.pos⟩
  obtain ⟨a,ha,ha',han,hac,_,hao⟩ := visit Finset.univ x (Finset.mem_univ _)
  have hall (z : Site L) : z ∈ a := by
    induction L.connected x z with
    | refl => exact List.mem_of_mem_head? ha
    | tail _ h ih => exact hao _ ih _ (Finset.mem_univ _) h
  have hn : a.length = L.n := by
    have hu : a.toFinset = Finset.univ := Finset.eq_univ_of_forall (fun z =>
      List.mem_toFinset.mpr (hall z))
    rw [← List.toFinset_card_of_nodup han,hu,Finset.card_univ,Fintype.card_fin]
  let f (k : Fin L.n) := a.get (Fin.cast hn.symm k)
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      have h' := congrArg Fin.val (han.get_inj_iff.mp h)
      exact Fin.ext h'
    · intro z
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp (hall z)
      exact ⟨Fin.cast hn i,hi⟩
  refine ⟨Equiv.ofBijective f hf,fun k => ?_⟩
  have hv : (k + 1).val = (k.val + 1) % L.n := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have hkv : (k + 1).val < a.length := hn.symm ▸ (k+1).isLt
  change Near 3 (a[k.val]'(by omega)) (a[(k+1).val]'(by omega))
  by_cases hk : k.val + 1 < L.n
  · rw [Nat.mod_eq_of_lt hk] at hv
    simpa only [hv] using hac.getElem k.val (by omega)
  · have hh : k.val + 1 = L.n := by omega
    rw [hh,Nat.mod_self] at hv
    have hs : a[(k+1).val]'(by omega) = x := by
      rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at ha
      simpa only [hv] using Option.some.inj ha
    have he : a[k.val]'(by omega) ∈ a.getLast? := by
      rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
      exact Option.mem_some_iff.mpr (by congr; omega)
    rw [hs]
    exact (ha' _ he).mono (by decide)

def visitOrder (L : Graph Δ) : Fin L.n ≃ Site L := (cyclic_order L).choose

/-- Move k positions forward in a cyclic order on the vertices. -/
def lineSite (i : Site L) (k : ℕ) : Site L :=
  visitOrder L ((visitOrder L).symm i + (k : Fin L.n))

theorem lineSite_add (i : Site L) (a b : ℕ) :
    lineSite i (b + a) = lineSite (lineSite i a) b := by
  simp only [lineSite,Equiv.symm_apply_apply,Nat.cast_add]
  rw [← add_assoc,add_right_comm]

theorem lineSite_perm (k : ℕ) : Function.Bijective (fun i : Site L => lineSite i k) :=
  (visitOrder L).bijective.comp ((Equiv.addRight (k : Fin L.n)).bijective.comp (visitOrder L).symm.bijective)

theorem lineSite_inj {m : ℕ} (hm : m ≤ L.n) (i : Site L) :
    Function.Injective (fun k : Fin m => lineSite i k) := by
  intro a b h
  have he : (a.val : Fin L.n) = (b.val : Fin L.n) :=
    add_left_cancel ((visitOrder L).injective h)
  have he' := congrArg Fin.val he
  rw [Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : a.val < L.n),
    Nat.mod_eq_of_lt (by omega : b.val < L.n)] at he'
  exact Fin.ext he'

theorem lineSite_reach (i : Site L) (k : ℕ) : Near (3*k) i (lineSite i k) := by
  induction k with
  | zero =>
    simp only [lineSite,Nat.cast_zero,add_zero,Equiv.apply_symm_apply]
    exact Near.refl _ _
  | succ k ih =>
    have h : Near 3 (lineSite i k) (lineSite i (k+1)) := by
      simp only [lineSite,Nat.cast_add,Nat.cast_one,← add_assoc]
      exact (cyclic_order L).choose_spec _
    rw [Nat.mul_succ]
    exact ih.trans h

theorem lineSite_close {m : ℕ} (i : Site L) (k l : Fin m) :
    Near (3*(m-1)) (lineSite i k) (lineSite i l) := by
  have forward (u v : Fin m) (h : u.val ≤ v.val) :
      Near (3*(m-1)) (lineSite i u) (lineSite i v) := by
    have hh := lineSite_reach (lineSite i u) (v.val - u.val)
    rw [← lineSite_add, Nat.sub_add_cancel h] at hh
    exact hh.mono (by omega)
  rcases le_total k.val l.val with h | h
  · exact forward k l h
  · exact (forward l k h).symm

end
end Hubbard.GraphPair

/-! ## Uniform bounds for hopping on graphs of degree at most Δ -/
namespace Hubbard.GraphPair.Reflect
open Matrix SpinBasis
variable {L : Graph Δ}

lemma row_bound {ι α : Type} [Fintype ι] [Fintype α]
    (a : α → ℝ) (A : α → Mat ι) (X : Mat ι)
    (ha : (∑ i, |a i|) ≤ (Δ:ℝ)) (hA : ∀ i, ip (A i) (A i) ≤ ip X X) :
    let Y := ∑ i, (a i:ℂ) • A i
    ip Y Y ≤ (Δ:ℝ)^2 * ip X X := by
  intro Y
  let B := Real.sqrt (ip Y Y * ip X X)
  have hb : 0 ≤ B := Real.sqrt_nonneg _
  have h (i : α) : a i * ip Y (A i) ≤ |a i| * B := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact (ip_cauchy _ _).trans (mul_le_mul_of_nonneg_left (hA i) (ip_nonneg _))
  have he : ip Y Y = ∑ i, a i * ip Y (A i) := by
    conv_lhs => rhs; unfold Y
    rw [ip_sum]
    simp only [ip_smul]
  have hc : ip Y Y ≤ (Δ:ℝ) * B := by
    rw [he]
    apply (Finset.sum_le_sum (fun i _ => h i)).trans
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right ha hb
  rcases (ip_nonneg Y).eq_or_lt with hzero | hy
  · rw [← hzero]
    exact mul_nonneg (sq_nonneg _) (ip_nonneg _)
  have hh := pow_le_pow_left₀ hy.le hc 2
  rw [mul_pow, show B^2 = ip Y Y * ip X X from
    Real.sq_sqrt (mul_nonneg hy.le (ip_nonneg _))] at hh
  apply (mul_le_mul_iff_right₀ hy).mp
  linarith only [hh]

lemma kinetic_bound (U E : ℝ) (i j : Site L) (X : Mat (SpinSet L)) :
    let M := (centered L U E * link i j - link i j * centered L U E) * X
    ip M M ≤ (4 * (Δ:ℝ)^2) * ip X X := by
  intro M
  let A := ∑ k, ((-hopping k i : ℝ):ℂ) • (link k j * X)
  let B := ∑ k, ((-hopping j k : ℝ):ℂ) • (link i k * X)
  have he : M = A - B := by
    unfold M
    rw [centered_link]
    simp only [A, B, Matrix.sub_mul, Matrix.sum_mul, smul_mul_assoc]
  have ha : ip A A ≤ (Δ:ℝ)^2 * ip X X := by
    apply row_bound (fun k => -hopping k i) (fun k => link k j * X) X _
      (fun k => link_left k j X)
    simpa only [abs_neg, hopping_symm _ i] using hop_row i
  have hb : ip B B ≤ (Δ:ℝ)^2 * ip X X := by
    apply row_bound (fun k => -hopping j k) (fun k => link i k * X) X _
      (fun k => link_left i k X)
    simpa only [abs_neg] using hop_row j
  have hp := ip_nonneg (A+B)
  rw [he]
  simp only [ip_add_left, ip_add_right, ip_sub_left, ip_sub_right] at hp ⊢
  linarith only [ha,hb,hp]

lemma movement_left (U E : ℝ) (i j : Site L) (X : Mat (Doubling L)) :
    ip (movement U E i j * X) (movement U E i j * X) ≤ (4 * (Δ:ℝ)^2) * ip X X := by
  rw [movement, dblK, dblLink, dup_mul, dup_mul, dup_sub]
  exact dup_bound (kinetic_bound U E i j) X

theorem acts_link {L : ℕ → Graph Δ} (i j : ∀ n, Site (L n)) :
    Acts (fun n => dblLink (i n) (j n)) := by
  rintro X ⟨B,hB⟩
  refine ⟨⟨B,fun n => (dblLink_left _ _ _).trans (hB n)⟩,⟨B,?_⟩⟩
  intro n
  dsimp only
  rw [dblLink_adj]
  exact (dblLink_left _ _ _).trans (hB n)

theorem acts_movement {L : ℕ → Graph Δ} (U : ℝ) (E : ℕ → ℝ) (i j : ∀ n, Site (L n)) :
    Acts (fun n => movement U (E n) (i n) (j n)) := by
  rintro X ⟨B,hB⟩
  have hh (n : ℕ) (u v : Site (L n)) :
      ip (movement U (E n) u v * X n) (movement U (E n) u v * X n) ≤ (4 * (Δ:ℝ)^2)*B :=
    (movement_left _ _ _ _ _).trans (mul_le_mul_of_nonneg_left (hB n) (by positivity))
  refine ⟨⟨(4 * (Δ:ℝ)^2)*B,fun n => hh n _ _⟩,⟨(4 * (Δ:ℝ)^2)*B,?_⟩⟩
  intro n
  have he (A : Mat (Doubling (L n))) : ip (-A) (-A) = ip A A := by
    simp [ip]
  dsimp only
  rw [movement_adj, Matrix.neg_mul, he]
  exact hh n _ _

end Hubbard.GraphPair.Reflect

namespace Hubbard.GraphPair.Reflect
open Matrix
variable {L : Graph Δ}

lemma dblLink_diff (p q i : Site L) :
    dup (occ i) * dblLink p q - dblLink p q * dup (occ i) =
      (diffSign p q i : ℂ) • dblLink p q := by
  rw [dblLink, dup_mul, dup_mul, dup_sub, ← link_self, link_bracket]
  by_cases hp : i = p
  · subst p
    by_cases hq : i = q
    · subst q
      simp [diffSign,dup]
    simp [diffSign,hq,Ne.symm hq]
  by_cases hq : i = q
  · subst q
    simp [diffSign,hp,dup]
    ext a b
    cases a <;> cases b <;> simp
  simp [diffSign,hp,hq,Ne.symm hq,dup]

theorem moving_link {L : ℕ → Graph Δ} (U : ℝ) (E : ℕ → ℝ) (i j : ∀ n, Site (L n)) :
    Moving (fun n => dblK (L n) U (E n)) (fun n => dblLink (i n) (j n))
      (fun n a => dup (occ (L:=L n) a)) i j :=
  ⟨acts_link i j, acts_movement U E i j, fun n a => dblLink_diff (i n) (j n) a⟩

end Hubbard.GraphPair.Reflect

/-! ## Decomposing the commutator along the edges of a bounded-degree graph -/
namespace Hubbard.GraphPair.Reflect
open Matrix Finset
variable {L : Graph Δ}

/-- Enumerate a vertex's neighbors, padding the row with zero coefficients. -/
def neighbor (i : Site L) (a : Fin Δ) : Site L :=
  if h : a.val < (L.adj i).card then (L.adj i).orderEmbOfFin rfl ⟨a.val,h⟩ else i

def active (i : Site L) (a : Fin Δ) : ℝ :=
  if a.val < (L.adj i).card then 1 else 0

lemma active_le (i : Site L) (a : Fin Δ) : |active i a| ≤ 1 := by
  unfold active
  split <;> norm_num

lemma pad_sum {ι : Type} (i : Site L) (g : Site L → Mat ι) :
    (∑ j, (hopping i j : ℂ) • g j) =
      ∑ a : Fin Δ, (active i a : ℂ) • g (neighbor i a) := by
  simp only [hopping, active, apply_ite Complex.ofReal, Complex.ofReal_zero,
    Complex.ofReal_one, ite_smul, one_smul, zero_smul, ← sum_filter]
  rw [show univ.filter (fun j => j ∈ L.adj i) = L.adj i by ext; simp]
  symm
  have he (a : Fin Δ) (h : a.val < (L.adj i).card) :
      neighbor i a = (L.adj i).orderEmbOfFin rfl ⟨a.val,h⟩ := dite_eq_left h
  refine sum_bij (fun a _ => neighbor i a) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    rw [he a (mem_filter.mp ha).2]
    exact orderEmbOfFin_mem _ _ _
  · intro a ha b hb hab
    rw [he a (mem_filter.mp ha).2, he b (mem_filter.mp hb).2] at hab
    have h := ((L.adj i).orderEmbOfFin rfl).injective hab
    exact Fin.ext (congrArg (fun t : Fin (L.adj i).card => t.val) h)
  · intro j hj
    have hh : j ∈ Set.range ((L.adj i).orderEmbOfFin rfl) := by
      rwa [range_orderEmbOfFin]
    obtain ⟨a,rfl⟩ := hh
    refine ⟨a.castLE (L.degree i), mem_filter.mpr ⟨mem_univ _,a.isLt⟩, ?_⟩
    exact he _ a.isLt

lemma dup_pad {ι : Type} (f : Fin Δ → Mat ι) (c : Fin Δ → ℝ) :
    dup (∑ a, (c a:ℂ) • f a) = ∑ a, (c a:ℂ) • dup (f a) := by
  ext i j
  cases i <;> cases j <;> simp [dup, Matrix.sum_apply]

lemma movement_decomp (U E : ℝ) (i j : Site L) :
    movement U E i j =
      (∑ a : Fin Δ, (active j a:ℂ) • dblLink i (neighbor j a)) -
      ∑ a : Fin Δ, (active i a:ℂ) • dblLink (neighbor i a) j := by
  rw [movement, dblK, dblLink, dup_mul, dup_mul, dup_sub, centered_link]
  simp only [hopping_symm _ i, Complex.ofReal_neg, neg_smul, Finset.sum_neg_distrib, neg_sub_neg]
  rw [pad_sum j (fun k => link i k), pad_sum i (fun k => link k j), ← dup_sub, dup_pad, dup_pad]
  rfl

section
variable {J S : ℕ → Type} [∀ n, Fintype (J n)]
  {K A : Track J} {w : ℕ → ℝ}

lemma Acts.weight (ha : Acts A) (hw : ∀ n, |w n| ≤ 1) :
    Acts (fun n => (w n:ℂ) • A n) := by
  intro X hx
  simp only [Matrix.smul_mul, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  exact ⟨(ha.left hx).scale hw,(ha.adj.left hx).scale hw⟩

variable [∀ n, DecidableEq (S n)] {N : ∀ n, S n → Mat (J n)} {p q : ∀ n, S n}

lemma Moving.weight (h : Moving K A N p q) (hw : ∀ n, |w n| ≤ 1) :
    Moving K (fun n => (w n:ℂ) • A n) N p q := by
  refine ⟨h.1.weight hw, ?_, ?_⟩
  · simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
    exact h.2.1.weight hw
  · intro n i
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, h.2.2 n i, smul_comm]
end

lemma movement_short {L : ℕ → Graph Δ}
    (U : ℝ) (E : ℕ → ℝ) (i j : ∀ n, Site (L n)) :
    Short (fun n => dblK (L n) U (E n)) (fun n => movement U (E n) (i n) (j n))
      (fun n a => dup (occ (L:=L n) a)) := by
  refine ⟨Δ,
    fun a n => (active (j n) a:ℂ) • dblLink (i n) (neighbor (j n) a),
    fun a n => (active (i n) a:ℂ) • dblLink (neighbor (i n) a) (j n),
    ?_, ?_, fun _ => movement_decomp _ _ _ _⟩
  · intro a
    exact ⟨_,_,(moving_link U E i (fun n => neighbor (j n) a)).weight (fun n => active_le _ _)⟩
  · intro a
    exact ⟨_,_,(moving_link U E (fun n => neighbor (i n) a) j).weight (fun n => active_le _ _)⟩

end Hubbard.GraphPair.Reflect

/-! ## Propagation along paths of bounded length -/
namespace Hubbard.GraphPair.Reflect
open Matrix Filter
open scoped Topology ComplexOrder
variable {L : ℕ → Graph Δ}

lemma dblOcc_self (i : ∀ n, Site (L n)) (n : ℕ) :
    dblOcc (L n) (i n) = dblLink (i n) (i n) := by rw [dblLink,link_self]

lemma dblOcc_acts (i : ∀ n, Site (L n)) : Acts (fun n => dblOcc (L n) (i n)) := by
  simp only [dblOcc_self i]
  exact acts_link i i

lemma dblOcc_sq (L : Graph Δ) (i : Site L) : dblOcc L i * dblOcc L i = dblOcc L i := by
  rw [dblOcc,dup_mul,occ_sq]

lemma null_choice {J : ℕ → Type} [∀ n, Fintype (J n)] {X Y A B C : Track J}
    (ha : Null X Y A) (hb : Null X Y B) (hc : ∀ n, C n = A n ∨ C n = B n) :
    Null X Y C := by
  unfold Null at ha hb ⊢
  rw [Metric.tendsto_nhds] at ha hb ⊢
  intro ε hε
  filter_upwards [ha ε hε,hb ε hε] with n hn hm
  rcases hc n with h|h
  · rwa [h]
  · rwa [h]

variable {E : ℕ → ℝ} {U : ℝ}
  {P Q : Track (fun n => Doubling (L n))}

lemma resolvent_start (hu : 0 < U) (hp : ∀ n, Positive (dblH U (E n) (L n)))
    (hx : Approx (fun n => dblH U (E n) (L n)) P)
    (hy : Approx (fun n => dblH U (E n) (L n)) Q) (h0 : Null P Q (fun _ => 1))
    (j : ∀ n, Site (L n)) : Null P Q (fun n => dblLink (j n) (j n)) := by
  have hr : Stable (fun n => dblH U (E n) (L n)) (fun _ => 1) := by
    intro Z hZ
    simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, sub_self]
    exact ⟨0,fun _ => by simp [ip]⟩
  have h := resolvent_project hu (fun _ => dblK_hermitian _ _ _)
    (fun _ i => dup_hermitian (occ_hermitian i)) (fun n i => dblOcc_sq (L n) i)
    hp hx hy h0 acts_one hr j (dblOcc_acts j)
  simpa only [Matrix.mul_one, dblLink, link_self] using h

lemma resolvent_step
    (hu : 0 < U) (hp : ∀ n, Positive (dblH U (E n) (L n)))
    (hx : Approx (fun n => dblH U (E n) (L n)) P)
    (hy : Approx (fun n => dblH U (E n) (L n)) Q)
    (i j k : ∀ n, Site (L n)) (ha : Null P Q (fun n => dblLink (i n) (j n)))
    (hstart : Null P Q (fun n => dblLink (j n) (j n)))
    (hk : ∀ n, k n = j n ∨ (k n ≠ i n ∧ hopping (k n) (i n) = 1)) :
    Null P Q (fun n => dblLink (k n) (j n)) := by
  let T := fun n => dblK (L n) U (E n)
  let N := fun n => dblOcc (L n)
  let H := fun n => dblH U (E n) (L n)
  let M := fun n => movement U (E n) (i n) (j n)
  have ht : ∀ n, (T n).IsHermitian := fun _ => dblK_hermitian _ _ _
  have hn : ∀ n a, (N n a).IsHermitian := fun _ a => dup_hermitian (occ_hermitian a)
  have hs : ∀ n a, N n a * N n a = N n a := fun _ => dblOcc_sq _
  have hc : ∀ a : ∀ n, Site (L n), Acts (fun n => N n (a n)) := dblOcc_acts
  have hm : Short T M N := movement_short U E i j
  have hM : Null P Q M := move_approx hu ht hn hs hc hp hx hy ha (moving_link U E i j) hm
  have hact : Acts M := acts_movement U E i j
  have hlft := resolvent_project hu ht hn hs hp hx hy hM hact (hm.stable ht hn hc) k (hc k)
  have hreg : Stable H (fun n => (N n (k n) * M n)ᴴ) := by
    have hr : Stable H (fun n => N n (k n)) := by
      have hmk : Moving T (fun n => N n (k n)) N k k := by
        simp only [N,dblOcc_self k]
        exact moving_link U E k k
      exact fun _ h => commutator_pair ht hn hc hmk hmk h U
    simp only [conjTranspose_mul, (hn _ _).eq]
    exact ((hm.adj ht hn).stable ht hn hc).mul hr hact.adj (hc k)
  have hrgt := project_right hu ht hn hs hp hx hy hlft ((hc k).mul hact) hreg k (hc k)
  have hsub := sub_approx hx hy hrgt hlft
  refine null_choice hstart hsub ?_
  intro n
  by_cases hj : k n = j n
  · exact Or.inl (by rw [hj])
  · obtain ⟨hki,he⟩ := (hk n).resolve_left hj
    right
    simpa only [N,M,dblOcc_self k] using edge_identity U (E n) (i n) (j n) (k n) hki he hj

/-- A fixed upper bound on the number of edges suffices. Paths, endpoints
and lengths may all change along the sequence of graphs. -/
theorem resolvent_link_radius {r : ℕ}
    (hu : 0 < U) (he : ∀ n, (L n).Bipartite)
    (hp : ∀ n, Positive (dblH U (E n) (L n)))
    (hx : Approx (fun n => dblH U (E n) (L n)) P)
    (hy : Approx (fun n => dblH U (E n) (L n)) Q) (h0 : Null P Q (fun _ => 1))
    (i j : ∀ n, Site (L n)) (hd : ∀ n, Near r (i n) (j n)) :
    Null P Q (fun n => dblLink (i n) (j n)) := by
  have hj := resolvent_start hu hp hx hy h0 j
  induction r generalizing i with
  | zero =>
    have h : i = j := funext (fun n => by simpa only [Near] using hd n)
    rwa [h]
  | succ r ih =>
    have prev (n : ℕ) : ∃ k : Site (L n), Near r k (j n) ∧
        (i n = j n ∨ (i n ≠ k ∧ hopping (i n) k = 1)) := by
      have h := hd n
      rw [Near] at h
      rcases h with hij | ⟨k,hk,hkj⟩
      · exact ⟨j n,by cases r <;> simp [Near],Or.inl hij⟩
      · refine ⟨k,hkj,Or.inr ⟨?_,ite_eq_left hk⟩⟩
        intro hik
        exact he n _ _ hk (congrArg (L n).color hik)
    choose k hkj hik using prev
    exact resolvent_step hu hp hx hy k j i (ih k hkj) hj hik

end Hubbard.GraphPair.Reflect

namespace Hubbard.GraphPair.Reflect
open Matrix SpinBasis Filter
open scoped Topology ComplexOrder
variable {U : ℝ}
section
variable {S : ℕ → Graph Δ} {u w : ∀ n, State (S n)} {P Q : Track (fun n => SpinSet (S n))}

theorem polar_link {r : ℕ} (hu : 0 < U)
    (he : ∀ n, (S n).Bipartite) (hg : ∀ n, GroundState U (u n))
    (h : ∀ n, SpinPolar U (u n) (w n) (P n) (Q n))
    (ht : Tendsto (fun n => excess U (u n) (w n)) atTop (𝓝 0))
    (i j : ∀ n, Site (S n)) (hd : ∀ n, Near r (i n) (j n)) :
    Null (fun n => blockPlus (w n) (P n) (Q n)) (fun n => blockMinus (w n) (P n) (Q n))
      (fun n => dblLink (i n) (j n)) := by
  let E := fun n => dotR (u n) (grand U (u n))
  let H := fun n => dblH U (E n) (S n)
  have hp (n : ℕ) : Positive (H n) := dup_positive (gen_positive (he n) hu (hg n))
  have app (Z : Track (fun n => Doubling (S n))) (hz : ∀ n, (Z n).PosSemidef)
      (hm : ∀ n, ip (Z n) (Z n) = 4)
      (hd : ∀ n, ip (Z n) (H n (Z n)) ≤ 4 * excess U (u n) (w n)) : Approx H Z := by
    refine ⟨hz, hm, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => (hp n).2 _) hd
    simpa using ht.const_mul (4:ℝ)
  refine resolvent_link_radius (E:=E) hu he hp
    (app _ (fun n => (h n).hx) (fun n => (h n).hx1) (fun n => (h n).hxe))
    (app _ (fun n => (h n).hy) (fun n => (h n).hy1) (fun n => (h n).hye)) ?_ i j hd
  have hz (n : ℕ) : tau (blockPlus (w n) (P n) (Q n)) (blockMinus (w n) (P n) (Q n)) 1 1 = 0 := by
    rw [tau, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, ip,
      (h n).hx.isHermitian.eq, (h n).h0, trace_zero, Complex.zero_re]
  simp only [Null, hz]
  exact tendsto_const_nhds
end

end Hubbard.GraphPair.Reflect

/-! ## Window averages of the pair and spin operators -/
namespace Hubbard.GraphPair.Reflect
open Matrix SpinBasis
variable {L : Graph Δ}

def magT (i : Site L) : Op L := (checker i:ℂ) • (cre (i,0) * ann (i,1))

def lineOp (T : Site L → Op L) (m : ℕ) (i : Site L) : Op L :=
  (m:ℂ)⁻¹ • ∑ k : Fin m, T (lineSite i k)

def lineB (m : ℕ) (i : Site L) := lineOp magOp m i
def lineBt (m : ℕ) (i : Site L) := lineOp magT m i

def magAt (i : Site L) (C : Mat (SpinSet L)) := oneAnn i * C * (oneAnn i)ᴴ

end Hubbard.GraphPair.Reflect
namespace Hubbard.GraphPair.Reflect
open Finset
variable {L : Graph Δ} {m : ℕ}

lemma lineOp_dot (T : Site L → Op L) (m : ℕ) (i : Site L) (x : State L) :
    dotR x (lineOp T m i x) = (m:ℝ)⁻¹ * ∑ k : Fin m,
      dotR x (T (lineSite i k) x) := by
  rw [lineOp, LinearMap.smul_apply, LinearMap.sum_apply,
    show (m:ℂ)⁻¹ = ((m:ℝ)⁻¹ : ℝ) by simp, dotR_rmul, dotR_sum]

lemma lineB_adj (m : ℕ) (i : Site L) (x y : State L) :
    overlap (lineB m i x) y = overlap x (lineBt m i y) := by
  have ha (j : Site L) : overlap (magOp j x) y = overlap x (magT j y) := by
    simp only [magOp, magT, LinearMap.smul_apply, mul_apply_eq_comp, ov_smul_left,
      ov_smul, adj_cre, adj_ann, Complex.star_def, Complex.conj_ofReal]
  simp only [lineB, lineBt, lineOp, LinearMap.smul_apply, LinearMap.sum_apply, ov_smul_left,
    ov_smul, ov_sum, ov_sum_left, ha]
  simp

end Hubbard.GraphPair.Reflect
/-! ## Local commutators of the spin average -/
namespace Hubbard.GraphPair.Reflect.SpinBound
open Finset
variable {L : Graph Δ} {m : ℕ}

def left (A : Op L) : Op L →ₗ[ℂ] Op L := LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A
def right (A : Op L) : Op L →ₗ[ℂ] Op L := LinearMap.mulRight ℂ A - LinearMap.mulLeft ℂ A

lemma unit {T : Op L} (ht : Contract T) : OpBound T 1 := by
  intro x
  rw [one_mul]
  exact Real.sqrt_le_sqrt (ht x)

lemma comm {A B : Op L} {a b : ℝ} (ha : OpBound A a) (hb : OpBound B b)
    (hna : 0 ≤ a) (hnb : 0 ≤ b) : OpBound (bracket A B) (2*a*b) :=
  ((ha.mul hb hna).sub (hb.mul ha hnb)).mono (by linarith)

lemma half {A B : Op L} {a : ℝ} (ha : OpBound A a) (hb : OpBound B a) :
    OpBound ((2:ℂ)⁻¹ • (A+B)) a := by
  refine ((ha.add hb).smul _).mono ?_
  rw [norm_inv, Complex.norm_ofNat]
  linarith

lemma scale {A : Op L} {a : ℝ} (ha : OpBound A a) (c : ℂ) (hc : ‖c‖ = 1) :
    OpBound (c • A) a := by
  simpa only [hc,one_mul] using ha.smul c

lemma checker_norm (i : Site L) : ‖(checker i:ℂ)‖ = 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact (Real.sqrt_sq_eq_abs _).symm.trans (by rw [checker_sq,Real.sqrt_one])

lemma line_on {F : Op L →ₗ[ℂ] Op L} {T : Site L → Op L} {a : ℝ}
    (hm : 0 < m) (i : Site L) (h : ∀ k : Fin m, OpBound (F (T (lineSite i k))) a) :
    OpBound (F (lineOp T m i)) a := by
  rw [lineOp, map_smul,map_sum]
  refine ((OpBound.sum (D := fun _ => a) (fun k _ => h k)).smul _).mono ?_
  simp only [norm_inv,Complex.norm_natCast,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (by positivity : (m:ℝ) ≠ 0)]

lemma line {F : Op L →ₗ[ℂ] Op L} {T : Site L → Op L} {a : ℝ}
    (hm : 0 < m) (i : Site L) (h : ∀ j, OpBound (F (T j)) a) :
    OpBound (F (lineOp T m i)) a :=
  line_on hm i (fun _ => h _)

def flip (s t : Spin) (i : Site L) : Op L := (checker i:ℂ) • (cre (i,s) * ann (i,t))

lemma flip_bound (s t : Spin) (i : Site L) : OpBound (flip s t i) 1 :=
  scale (unit ((cre_contract _).mul (ann_contract _))) _ (checker_norm _)

lemma line_bound (s t : Spin) (hm : 0 < m) (i : Site L) :
    OpBound (lineOp (flip s t) m i) 1 :=
  line (F := LinearMap.id) hm i (flip_bound s t)

end Hubbard.GraphPair.Reflect.SpinBound

namespace Hubbard.GraphPair.Reflect.SpinBound
variable {L : Graph Δ} {m : ℕ}

lemma minus {T : Op L} {a : ℝ} (ht : OpBound T a) : OpBound (-T) a := by
  intro x
  have he (v : State L) : stateLength (-v) = stateLength v := by
    simp [stateLength, dotR, overlap]
  rw [LinearMap.neg_apply, he]
  exact ht _

end Hubbard.GraphPair.Reflect.SpinBound

namespace Hubbard.GraphPair
open Finset
variable {L : Graph Δ}

def density (g : Site L → ℝ) : Op L := ∑ a : Mode L, (g a.1 : ℂ) • number a

def adLeft (A : Op L) : Op L →ₗ[ℂ] Op L :=
  LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A

def adRight (A : Op L) : Op L →ₗ[ℂ] Op L :=
  LinearMap.mulRight ℂ A - LinearMap.mulLeft ℂ A

lemma adLeft_apply (A B : Op L) : adLeft A B = bracket A B := rfl
lemma adRight_apply (A B : Op L) : adRight A B = bracket B A := rfl

lemma op_neg_smul (t : ℂ) (A : Op L) : (-t) • A = -(t • A) := neg_smul t A

lemma density_ann (g : Site L → ℝ) (a : Mode L) :
    bracket (density g) (ann a) = (-(g a.1 : ℂ)) • ann a := by
  have he : bracket (ann a) (density g) = (g a.1 : ℂ) • ann a := by
    rw [← adLeft_apply, density, map_sum]
    simp [map_smul, adLeft_apply, number, ann_bilinear]
  rw [op_neg_smul, ← he, bracket, bracket, neg_sub]

lemma number_cre (a b : Mode L) :
    bracket (number b) (cre a) = if a = b then cre a else 0 := by
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl, bracket, number, mul_assoc, eq_sub_of_add_eq (car_same a),
      mul_sub, mul_one, ← mul_assoc, cre_nil, zero_mul, sub_zero, sub_zero]
  · rw [ite_eq_right h]
    exact sub_eq_zero.mpr (cre_number_comm a b h).symm.eq

lemma density_cre (g : Site L → ℝ) (a : Mode L) :
    bracket (density g) (cre a) = (g a.1 : ℂ) • cre a := by
  rw [← adRight_apply, density, map_sum]
  simp [map_smul, adRight_apply, number_cre]

lemma bracket_deriv (A B C : Op L) :
    bracket A (B * C) = bracket A B * C + B * bracket A C := by
  simp only [bracket, sub_mul, mul_sub, mul_assoc]
  abel

lemma density_bilinear (g : Site L → ℝ) (a b : Mode L) :
    bracket (density g) (cre a * ann b) = ((g a.1 - g b.1 : ℝ) : ℂ) • (cre a * ann b) := by
  rw [bracket_deriv, density_cre, density_ann, smul_mul_assoc, mul_smul_comm,
    ← add_smul, Complex.ofReal_sub, sub_eq_add_neg]

end Hubbard.GraphPair

/-! ## Positive square roots and the two measurement outcomes -/
namespace Hubbard.GraphPair.Reflect
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {L : Graph Δ}

lemma root_overlap (X : Op L)
    (hx : ∀ x y, dotR x (X y) = dotR y (X x)) (x y : State L) :
    star (overlap y (X x)) = overlap x (X y) := by
  apply Complex.ext
  · rw [Complex.star_def, Complex.conj_re]
    exact hx y x
  · have hi := hx x (Complex.I • y)
    simp only [dotR, map_smul, ov_smul, ov_smul_left, Complex.star_def, Complex.conj_I,
      Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at hi
    rw [Complex.star_def, Complex.conj_im]
    linarith

lemma root_shift (X : Op L) (hx : ∀ x y, dotR x (X y) = dotR y (X x))
    (h : Contract X) : 0 ≤ 1 + LinearMap.toMatrix' X := by
  have hm : (LinearMap.toMatrix' X).IsHermitian := by
    apply Matrix.ext
    intro i j
    rw [conjTranspose_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
    have hv (k : Finset (Mode L)) (x : State L) :
        overlap (Pi.single k 1) x = x k := by
      simp [overlap, Pi.single_apply, ite_mul]
    simpa only [hv] using root_overlap X hx (Pi.single i 1) (Pi.single j 1)
  refine (posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_one.add hm, ?_⟩).nonneg
  intro x
  rw [add_mulVec, one_mulVec, LinearMap.toMatrix'_mulVec]
  change 0 ≤ overlap x (x + X x)
  apply Complex.nonneg_iff.mpr
  constructor
  · change 0 ≤ dotR x (x + X x)
    have hn : 0 ≤ dotR (x + X x) (x + X x) := by
      rw [dotR_eq_sum]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [dr_add_left, dotR_add, dotR_add, dotR_comm (X x) x] at hn
    rw [dotR_add]
    linarith only [hn, h x]
  · have hi := congrArg Complex.im (root_overlap X hx x x)
    rw [Complex.star_def, Complex.conj_im] at hi
    rw [ov_add, ov_self, Complex.add_im, Complex.ofReal_im]
    linarith

/-- The positive root of the effect `I/2 + X/4` is bounded below by `I/2`.
Applying the same result to `-X` gives the other outcome. -/
theorem measure_root (X : Op L) (hx : ∀ x y, dotR x (X y) = dotR y (X x))
    (h : Contract X) :
    ∃ K : Op L, (∀ x y, dotR x (K y) = dotR y (K x)) ∧
      (∀ x, dotR x x / 2 ≤ dotR x (K x)) ∧
      ∀ x, K (K x) = (2:ℂ)⁻¹ • x + (4:ℂ)⁻¹ • X x := by
  let A := 1 + (1 + LinearMap.toMatrix' X)
  have ha : 1 ≤ A := le_add_of_nonneg_right (root_shift X hx h)
  let R := CFC.sqrt A
  have hr : 1 ≤ R := by
    simpa only [CFC.sqrt_one] using CFC.sqrt_le_sqrt 1 A ha
  have hh : R.IsHermitian := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have hs : R * R = A := CFC.sqrt_mul_sqrt_self A (zero_le_one.trans ha)
  have h2 : (2:ℂ)⁻¹ = ((2:ℝ)⁻¹ : ℝ) := by norm_num
  refine ⟨(2:ℂ)⁻¹ • R.toLin', ?_, ?_, ?_⟩
  · intro x y
    have he := hh.star_dotProduct_mulVec_comm x y
    change star (overlap x (R *ᵥ y)) = overlap y (R *ᵥ x) at he
    simp only [LinearMap.smul_apply, toLin'_apply, h2, dotR_rmul]
    rw [dotR, dotR, ← he, Complex.star_def, Complex.conj_re]
  · intro x
    have hb := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp hr).dotProduct_mulVec_nonneg x)).1
    rw [sub_mulVec, one_mulVec] at hb
    change 0 ≤ dotR x (R *ᵥ x - x) at hb
    rw [dr_sub] at hb
    rw [LinearMap.smul_apply, toLin'_apply, h2, dotR_rmul]
    linarith
  · intro x
    simp only [LinearMap.smul_apply, toLin'_apply, mulVec_smul, mulVec_mulVec, hs,
      A, add_mulVec, one_mulVec, LinearMap.toMatrix'_mulVec, smul_add, smul_smul]
    rw [← add_assoc, ← add_smul]
    norm_num

end Hubbard.GraphPair.Reflect

namespace Hubbard.GraphPair.Reflect
namespace Measurement
variable {L : Graph Δ} {X K A : Op L} {z : State L}

lemma neg_dot (x y : State L) : dotR x (-y) = -dotR x y := by
  rw [← neg_one_smul ℂ, dotR, ov_smul, neg_one_mul, Complex.neg_re]
  rfl

lemma neg_contract (h : Contract X) : Contract (-X) := by
  intro x
  rw [LinearMap.neg_apply, neg_dot, dotR_comm, neg_dot, neg_neg]
  exact h x

lemma neg_symm (h : ∀ x y, dotR x (X y) = dotR y (X x)) (x y : State L) :
    dotR x ((-X) y) = dotR y ((-X) x) := by
  rw [LinearMap.neg_apply,LinearMap.neg_apply,neg_dot,neg_dot,h]

lemma double_neg (X A : Op L) :
    bracket (-X) (bracket (-X) A) = bracket X (bracket X A) := by
  have h {R : Type} [Ring R] (P Q : R) :
      -P * (-P * Q - Q * -P) - (-P * Q - Q * -P) * -P =
      P * (P * Q - Q * P) - (P * Q - Q * P) * P := by
    rw [neg_mul P Q, mul_neg Q P, neg_sub_neg, ← neg_sub (P*Q) (Q*P),
      neg_mul_neg, neg_mul_neg]
  exact h X A

lemma symm_apply (hk : ∀ x y, dotR x (K y) = dotR y (K x)) (x y : State L) :
    dotR x (K y) = dotR (K x) y := (hk _ _).trans (dotR_comm _ _)

lemma root_identity (hz : overlap z z = 1)
    (hk : ∀ x y, dotR x (K y) = dotR y (K x))
    (hs : ∀ x, K (K x) = (2:ℂ)⁻¹ • x + (4:ℂ)⁻¹ • X x) :
    dotR (K z) (K z) = 1/2 + dotR z (X z)/4 := by
  rw [← symm_apply hk,hs,dotR_add,show (2:ℂ)⁻¹ = ((2:ℝ)⁻¹:ℝ) by norm_num,
    show (4:ℂ)⁻¹ = ((4:ℝ)⁻¹:ℝ) by norm_num,dotR_rmul,dotR_rmul,normalized_dot hz]
  ring

lemma root_trial (hk : ∀ x y, dotR x (K y) = dotR y (K x))
    (hs : ∀ x, K (K x) = (2:ℂ)⁻¹ • x + (4:ℂ)⁻¹ • X x)
    (ha : ∀ x y, dotR x (A y) = dotR y (A x))
    (hp : 0 < dotR (K z) (K z)) :
    dotR z (bracket K (bracket K A) z) = dotR z (A z) + dotR (A z) (X z)/2 -
      2 * (dotR (K z) (K z) * dotR (unitState (K z)) (A (unitState (K z)))) := by
  rw [unit_scale A hp,mul_div_cancel₀ _ hp.ne']
  simp only [bracket, LinearMap.sub_apply, mul_apply_eq_comp, map_sub,dr_sub]
  rw [symm_apply hk z (K _), hk (K z) (A z), symm_apply hk z, ha z (K _),
    dotR_comm (K (K z)) (A z), hs]
  simp only [dotR_add,show (2:ℂ)⁻¹ = ((2:ℝ)⁻¹:ℝ) by norm_num,
    show (4:ℂ)⁻¹ = ((4:ℝ)⁻¹:ℝ) by norm_num, dotR_rmul, dotR_comm (A z) z]
  ring

end Measurement
end Hubbard.GraphPair.Reflect

namespace Hubbard.GraphPair.Reflect
variable {L : Graph Δ} {K W : Op L} {a : ℝ}

def syl (K W : Op L) : Op L := K * W + W * K

lemma syl_neg_dot (x y : State L) : dotR x (-y) = -dotR x y := by
  rw [← neg_one_smul ℂ y, dotR, ov_smul, neg_one_mul, Complex.neg_re, dotR]

lemma syl_symm (hk : ∀ x y, dotR x (K y) = dotR y (K x))
    (hw : ∀ x y, dotR x (W y) = dotR y (W x)) (x y : State L) :
    dotR x (syl K W y) = dotR y (syl K W x) := by
  simp only [syl, LinearMap.add_apply, mul_apply_eq_comp, dotR_add]
  rw [hk x, hw x, hk y, hw y, dotR_comm (W y) (K x), dotR_comm (K y) (W x), add_comm]

/-- At a maximizing eigenvector of W the anticommutator has expectation
twice the largest eigenvalue times the expectation of K. -/
lemma syl_top (ha : 0 ≤ a) (hk : ∀ x y, dotR x (K y) = dotR y (K x))
    (hpos : ∀ x, dotR x x / 2 ≤ dotR x (K x))
    (hw : ∀ x y, dotR x (W y) = dotR y (W x))
    (hb : ∀ y, overlap y y = 1 → dotR y (syl K W y) ≤ a)
    (z : State L) (hz : overlap z z = 1) : dotR z (W z) ≤ a := by
  obtain ⟨y,hy,hm⟩ := spin_maximizer W 0 1
  have hmax : dotR z (W z) ≤ dotR y (W y) := by
    simpa [spinScore, overlap] using hm z hz
  refine hmax.trans ?_
  by_cases hn : dotR y (W y) ≤ 0
  · exact hn.trans ha
  have hzero (x y : State L) : overlap ((0 : Op L) x) y = overlap x ((0 : Op L) y) := by
    simp [overlap]
  have he := (spin_tangent zero_lt_one hw hzero hy hm).2.1
  have heig : W y = (dotR y (W y) : ℂ) • y := by
    simpa only [spinGenerator, smul_zero, add_zero, sub_zero, LinearMap.sub_apply,
      LinearMap.neg_apply, LinearMap.smul_apply, one_apply_eq_self, syl_neg_dot,
      Complex.ofReal_neg, neg_smul, sub_eq_zero, neg_inj] using he
  have h := hb y hy
  simp only [syl, LinearMap.add_apply, mul_apply_eq_comp, dotR_add] at h
  rw [hk y, hw y, dotR_comm (W y) (K y), heig, dotR_rmul, dotR_comm (K y) y] at h
  have hh := hpos y
  rw [normalized_dot hy] at hh
  linarith only [h, mul_le_mul_of_nonneg_left hh (not_le.mp hn).le]

lemma syl_bound (ha : 0 ≤ a) (hk : ∀ x y, dotR x (K y) = dotR y (K x))
    (hpos : ∀ x, dotR x x / 2 ≤ dotR x (K x))
    (hw : ∀ x y, dotR x (W y) = dotR y (W x))
    (hb : ∀ y, overlap y y = 1 → |dotR y (syl K W y)| ≤ a)
    (z : State L) (hz : overlap z z = 1) : |dotR z (W z)| ≤ a := by
  have hn (x y : State L) : dotR x ((-W) y) = dotR y ((-W) x) := by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, syl_neg_dot, syl_neg_dot, hw]
  have hneg (y : State L) (hy : overlap y y = 1) : dotR y (syl K (-W) y) ≤ a := by
    have he : syl K (-W) y = -(syl K W y) := by
      simp only [syl, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.neg_apply, map_neg, neg_add]
    rw [he, syl_neg_dot]
    exact (neg_le_abs _).trans (hb y hy)
  have hl := syl_top ha hk hpos hn hneg z hz
  rw [LinearMap.neg_apply, syl_neg_dot] at hl
  exact abs_le.mpr ⟨by linarith only [hl],
    syl_top ha hk hpos hw (fun y hy => (le_abs_self _).trans (hb y hy)) z hz⟩

/-- For a Hermitian operator a bound on unit-vector expectations is a
bound on the operator norm. Polarization gives the mixed estimate. -/
lemma opBound_of_means (ha : 0 ≤ a)
    (hw : ∀ x y, dotR x (W y) = dotR y (W x))
    (h : ∀ z, overlap z z = 1 → |dotR z (W z)| ≤ a) : OpBound W a := by
  have hq (z : State L) : |dotR z (W z)| ≤ a * dotR z z := by
    by_cases hz : z = 0
    · simp [hz,dotR,overlap]
    have hp := dotR_pos hz
    have ht := h _ (unit_overlap hp)
    rwa [unit_scale W hp,abs_div,abs_of_pos hp,div_le_iff₀ hp] at ht
  have mixed (x y : State L) (hx : overlap x x = 1) (hy : overlap y y = 1) :
      dotR y (W x) ≤ a := by
    have h₁ := (abs_le.mp (hq (x+y))).2
    have h₂ := (abs_le.mp (hq (x-y))).1
    simp only [map_add,map_sub,dr_add_left,dotR_add,dot_sub_l,dr_sub,
      normalized_dot hx,normalized_dot hy,hw x y] at h₁ h₂
    linarith only [h₁,h₂]
  intro x
  by_cases hx : x = 0
  · simp [hx,length_zero]
  by_cases hy : W x = 0
  · rw [hy,length_zero]
    exact mul_nonneg ha (length_nonneg _)
  have hy' := unit_overlap (dotR_pos hy)
  have hm := mul_le_mul_of_nonneg_left (mixed _ _ (unit_overlap (dotR_pos hx)) hy')
    (length_nonneg x)
  rw [← dotR_rmul,← map_smul,length_times_unit hx,mul_comm] at hm
  have ht : dotR (unitState (W x)) (W x) = stateLength (W x) := by
    calc
      _ = dotR (unitState (W x)) ((stateLength (W x) : ℂ) • unitState (W x)) := by
        rw [length_times_unit hy]
      _ = _ := by rw [dotR_rmul,normalized_dot hy',mul_one]
  rwa [ht] at hm

lemma mean_of_opBound (h : OpBound W a) (y : State L) (hy : overlap y y = 1) :
    |dotR y (W y)| ≤ a := by
  apply (Complex.abs_re_le_norm _).trans
  refine (overlap_bound_pair (length_nonneg y) (length_nonneg _)
    (length_sq y).symm.le (length_sq _).symm.le).trans ?_
  rw [length_one hy, one_mul]
  exact (h y).trans_eq (by rw [length_one hy, mul_one])

/-- Lemma H1. Transfer the double commutator estimate for X to the positive
measurement operator K with K² = I/2 + X/4 and K ≥ I/2. -/
theorem root_bound {K X A : Op L} {a : ℝ} (ha : 0 ≤ a)
    (hk : ∀ x y, dotR x (K y) = dotR y (K x))
    (hpos : ∀ x, dotR x x / 2 ≤ dotR x (K x))
    (hsq : ∀ x, K (K x) = ((2:ℂ)⁻¹) • x + ((4:ℂ)⁻¹) • X x)
    (hA : ∀ x y, dotR x (A y) = dotR y (A x))
    (h : OpBound (bracket X (bracket X A)) a) :
    OpBound (bracket K (bracket K A)) (a/16) := by
  have hk' (x y : State L) : dotR (K x) y = dotR x (K y) := by rw [dotR_comm, hk]
  have ha' (x y : State L) : dotR (A x) y = dotR x (A y) := by rw [dotR_comm, hA]
  let D := bracket K (bracket K A)
  have hd (x y : State L) : dotR x (D y) = dotR y (D x) :=
    (bracket_symmetric K _ hk' (bracket_skew K A hk' ha') x y).symm.trans (dotR_comm _ _)
  have h16 : 0 ≤ a/16 := by positivity
  apply opBound_of_means h16 hd
  intro z hz
  refine syl_bound h16 hk hpos hd (syl_bound h16 hk hpos (syl_symm hk hd) ?_) z hz
  have hs : K*K = (2:ℂ)⁻¹ • (1 : Op L) + (4:ℂ)⁻¹ • X := by
    apply LinearMap.ext
    exact hsq
  have hc (T : Op L) : bracket (K*K) T = (4:ℂ)⁻¹ • bracket X T := by
    simp only [bracket, hs, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, add_sub_add_left_eq_sub, smul_sub]
  have hsqD : syl K (syl K D) = bracket (K*K) (bracket (K*K) A) := by
    apply LinearMap.ext
    intro x
    simp only [D, syl, bracket, LinearMap.add_apply, LinearMap.sub_apply,
      mul_apply_eq_comp, map_sub, map_add]
    abel
  have hb : OpBound (syl K (syl K D)) (a/16) := by
    have ht (T : Op L) : bracket X ((4:ℂ)⁻¹ • T) = (4:ℂ)⁻¹ • bracket X T := by
      simp only [bracket, smul_sub, mul_smul_comm, smul_mul_assoc]
    rw [hsqD, hc, hc, ht]
    refine ((h.smul _).smul _).mono ?_
    norm_num
    linarith
  exact mean_of_opBound hb

end Hubbard.GraphPair.Reflect

/-! ## Real and imaginary parts of the spin average -/
namespace Hubbard.GraphPair.Reflect
variable {L : Graph Δ} {m : ℕ}

/-- The two choices of component are the real (false) and imaginary (true) parts. -/
def axis (b : Bool) (m : ℕ) (i : Site L) : Op L :=
  if b then ((2:ℂ)⁻¹) • ((-Complex.I) • lineB m i + Complex.I • lineBt m i)
  else ((2:ℂ)⁻¹) • (lineB m i + lineBt m i)

lemma axis_symm (b : Bool) (m : ℕ) (i : Site L) (x y : State L) :
    dotR x (axis b m i y) = dotR y (axis b m i x) := by
  have h (u v : State L) : overlap u (lineBt m i v) = star (overlap v (lineB m i u)) := by
    rw [← lineB_adj, ov_flip]
  cases b <;>
    simp only [axis, ite_true, Bool.false_eq_true, ite_false, dotR, LinearMap.smul_apply, LinearMap.add_apply, ov_smul, ov_add, h] <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

lemma axis_mean (b : Bool) (m : ℕ) (i : Site L) (z : State L) :
    dotR z (axis b m i z) =
      if b then (overlap z (lineB m i z)).im else (overlap z (lineB m i z)).re := by
  have h : overlap z (lineBt m i z) = star (overlap z (lineB m i z)) := by
    rw [← lineB_adj, ov_flip]
  cases b <;>
    simp only [axis, ite_true, Bool.false_eq_true, ite_false, dotR, LinearMap.smul_apply, LinearMap.add_apply, ov_smul, ov_add, h] <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

end Hubbard.GraphPair.Reflect

namespace Hubbard.GraphPair.Reflect
variable {L : Graph Δ} {m : ℕ}

def axisVar (A : Op L) (z : State L) : ℝ :=
  dotR (A z) (A z) - dotR z (A z)^2

end Hubbard.GraphPair.Reflect

namespace Hubbard.GraphPair.Reflect.Measurement
variable {L : Graph Δ} {X A : Op L} {z : State L}

/-- The state conditional on the plus outcome for X. The minus outcome
is the same construction for −X. Here K is the positive square root. -/
def Conditional (X : Op L) (z u : State L) : Prop :=
  ∃ K : Op L, (∀ x y, dotR x (K y) = dotR y (K x)) ∧
    (∀ x, dotR x x / 2 ≤ dotR x (K x)) ∧
    (∀ x, K (K x) = (2:ℂ)⁻¹ • x + (4:ℂ)⁻¹ • X x) ∧ u = unitState (K z)

theorem branch (hx : ∀ x y, dotR x (X y) = dotR y (X x))
    (hc : Contract X) (hz : overlap z z = 1) (hb : |dotR z (X z)| ≤ 1) :
    ∃ (p : ℝ) (u : State L), 1/4 ≤ p ∧ overlap u u = 1 ∧
      Conditional X z u ∧ p = 1/2 + dotR z (X z)/4 ∧
      ∀ (A : Op L) (a : ℝ), 0 ≤ a → (∀ x y, dotR x (A y) = dotR y (A x)) →
        OpBound (bracket X (bracket X A)) a →
        |dotR z (A z) + dotR (A z) (X z)/2 - 2 * (p * dotR u (A u))| ≤ a/16 := by
  obtain ⟨K,hk,hpos,hs⟩ := measure_root X hx hc
  have he := root_identity hz hk hs
  have hb' : 1/4 ≤ dotR (K z) (K z) := by linarith only [he,(abs_le.mp hb).1]
  have hp : 0 < dotR (K z) (K z) := lt_of_lt_of_le (by norm_num) hb'
  refine ⟨_,_,hb',unit_overlap hp,⟨K,hk,hpos,hs,rfl⟩,he,?_⟩
  intro A a ha hA h
  rw [← root_trial hk hs hA hp]
  exact mean_of_opBound (root_bound ha hk hpos hs hA h) z hz

/-- The state and probabilities of each outcome are independent of the
observable to be tested after the measurement. -/
theorem outcomes (hx : ∀ x y, dotR x (X y) = dotR y (X x))
    (hc : Contract X) (hz : overlap z z = 1) (hb : |dotR z (X z)| ≤ 1) :
    ∃ (p q : ℝ) (u v : State L), 1/4 ≤ p ∧ 1/4 ≤ q ∧ p+q = 1 ∧
      overlap u u = 1 ∧ overlap v v = 1 ∧
      Conditional X z u ∧ Conditional (-X) z v ∧
      p*(dotR u (X u) - dotR z (X z)) = axisVar X z / 4 ∧
      q*(dotR v (X v) - dotR z (X z)) = -axisVar X z / 4 ∧
      ∀ (A : Op L) (a : ℝ), 0 ≤ a → (∀ x y, dotR x (A y) = dotR y (A x)) →
        OpBound (bracket X (bracket X A)) a →
        |p*dotR u (A u) + q*dotR v (A v) - dotR z (A z)| ≤ a/16 := by
  obtain ⟨p,u,hp,hu,huK,hp',h₁⟩ := branch hx hc hz hb
  have hb' : |dotR z ((-X) z)| ≤ 1 := by rw [LinearMap.neg_apply,neg_dot,abs_neg]; exact hb
  obtain ⟨q,v,hq,hv,hvK,hq',h₂⟩ := branch (neg_symm hx) (neg_contract hc) hz hb'
  rw [LinearMap.neg_apply,neg_dot] at hq'
  have two (A : Op L) (a : ℝ) (ha : 0 ≤ a) (hA : ∀ x y, dotR x (A y) = dotR y (A x))
      (h : OpBound (bracket X (bracket X A)) a) :
      |dotR z (A z) - dotR (A z) (X z)/2 - 2 * (q * dotR v (A v))| ≤ a/16 := by
    have hh := h₂ A a ha hA (by rw [double_neg]; exact h)
    rwa [LinearMap.neg_apply,neg_dot,neg_div,← sub_eq_add_neg] at hh
  have h0 : OpBound (bracket X (bracket X X)) 0 := by
    intro y
    simp [bracket,length_zero]
  have h₃ := abs_nonpos_iff.mp (by simpa only [zero_div] using h₁ X 0 le_rfl hx h0 :
    |dotR z (X z) + dotR (X z) (X z)/2 - 2 * (p * dotR u (X u))| ≤ 0)
  have h₄ := abs_nonpos_iff.mp (by simpa only [zero_div] using two X 0 le_rfl hx h0 :
    |dotR z (X z) - dotR (X z) (X z)/2 - 2 * (q * dotR v (X v))| ≤ 0)
  refine ⟨p,q,u,v,hp,hq,by linarith only [hp',hq'],hu,hv,huK,hvK,?_,?_,?_⟩
  · unfold axisVar
    linarith only [h₃,congrArg (fun r : ℝ => r*dotR z (X z)) hp']
  · unfold axisVar
    linarith only [h₄,congrArg (fun r : ℝ => r*dotR z (X z)) hq']
  · intro A a ha hA h
    obtain ⟨h₃,h₄⟩ := abs_le.mp (h₁ A a ha hA h)
    obtain ⟨h₅,h₆⟩ := abs_le.mp (two A a ha hA h)
    rw [abs_le]
    constructor <;> linarith only [h₃,h₄,h₅,h₆]

end Hubbard.GraphPair.Reflect.Measurement
namespace Hubbard.GraphPair.Reflect
open Matrix
open scoped ComplexOrder
variable {ι : Type} [Fintype ι]

def MatContract (A : Mat ι) : Prop :=
  ∀ W : Mat ι, ip (A * W) (A * W) ≤ ip W W ∧ ip (Aᴴ * W) (Aᴴ * W) ≤ ip W W

lemma ip_adj_both (C D : Mat ι) : ip Cᴴ Dᴴ = ip C D := by
  rw [ip, conjTranspose_conjTranspose, trace_mul_comm]
  exact ip_comm D C

lemma ip_mirror (C A B : Mat ι) :
    ip Cᴴ (B * (-Cᴴ) * Aᴴ) = ip C (A * (-C) * Bᴴ) := by
  rw [← ip_adj_both C (A * (-C) * Bᴴ), conjTranspose_mul, conjTranspose_mul,
    conjTranspose_neg, conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma tau_dup (P Q C A : Mat ι) :
    tau (fromBlocks P C Cᴴ Q) (fromBlocks P (-C) (-Cᴴ) Q) (dup A) (dup A) =
      tau P P A A + tau Q Q A A - 2 * ip C (A*C*Aᴴ) := by
  simp only [tau, dup, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, ip_blocks]
  rw [ip_mirror]
  simp only [Matrix.mul_neg, Matrix.neg_mul, show ∀ D : Mat ι, ip C (-D) = -ip C D by
    intro D; simp [ip]]
  ring

end Hubbard.GraphPair.Reflect

namespace Hubbard.GraphPair.Reflect
lemma magnetic_phase (w : ℂ) : ∃ z : ℂ, ‖z‖ = 1 ∧ (star z * w).re = ‖w‖ := by
  by_cases h : w = 0
  · exact ⟨1, norm_one, by simp [h]⟩
  refine ⟨star ((‖w‖:ℂ)/w), ?_, ?_⟩
  · rw [norm_star, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h)]
  rw [star_star, div_mul_cancel₀ _ h, Complex.ofReal_re]

end Hubbard.GraphPair.Reflect

/-! ## The gain in the squared spin expectation -/
namespace Hubbard.GraphPair.Reflect.Measurement
variable {L : Graph Δ} {m : ℕ} {a b e p q U : ℝ} {x z u v : State L}

/-- Exact mean squared displacement of the measured component. -/
lemma weighted_variance {x y w d : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : p+q = 1)
    (hy : p*(y-x) = d/4) (hw : q*(w-x) = -d/4) :
    p*(y-x)^2 + q*(w-x)^2 = d^2 / (16*p*q) ∧
    d^2/4 ≤ p*(y-x)^2 + q*(w-x)^2 := by
  have heq : p*(y-x)^2 + q*(w-x)^2 = d^2 / (16*p*q) := by
    apply (eq_div_iff (by positivity : 16*p*q ≠ 0)).mpr
    calc
      _ = 16*q*(p*(y-x))^2 + 16*p*(q*(w-x))^2 := by ring
      _ = _ := by
        rw [hy,hw]
        linarith only [congrArg (fun r : ℝ => r*d^2) hs]
  refine ⟨heq,?_⟩
  rw [heq]
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  nlinarith only [sq_nonneg (p-q),congrArg (fun r : ℝ => r^2) hs]

lemma gain_square {x y w : ℝ} (hs : p+q = 1)
    (hx : |x| ≤ 1) (hm : |p*y + q*w - x| ≤ e) :
    x^2 + (p*(y-x)^2 + q*(w-x)^2) - 2*e ≤ p*y^2+q*w^2 := by
  have hr : -e ≤ x*(p*y+q*w-x) :=
    (abs_le.mp (show |x*(p*y+q*w-x)| ≤ e by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans hm)).1
  have h := congrArg (fun r : ℝ => r*x^2) hs
  linarith only [hr,h]

lemma gain_energy (hu : 0 < U) (he : L.Bipartite) (hg : GroundState U x)
    (hu' : overlap u u = 1) (hv' : overlap v v = 1)
    (hp : 1/4 ≤ p) (hq : 1/4 ≤ q) (hs : p+q = 1)
    (hc : |p*dotR u (grand U u) + q*dotR v (grand U v) - dotR z (grand U z)| ≤ e) :
    excess U x u ≤ 4*(excess U x z + e) ∧ excess U x v ≤ 4*(excess U x z + e) := by
  have hb : p*excess U x u + q*excess U x v ≤ excess U x z + e := by
    have h := congrArg (fun r : ℝ => r*dotR x (grand U x)) hs
    unfold excess
    linarith only [h,(abs_le.mp hc).2]
  have h₁ := excess_nonneg hu he hg hu'
  have h₂ := excess_nonneg hu he hg hv'
  constructor <;> linarith only [hb,h₁,h₂,mul_le_mul_of_nonneg_right hp h₁,
    mul_le_mul_of_nonneg_right hq h₂]

end Hubbard.GraphPair.Reflect.Measurement

/-! ## Physical spin rotations and the four spin channels -/
namespace Hubbard.GraphPair
open Pseudospin
variable {L : Graph Δ}

namespace SpinTurn

def toggle (b : Mode L) : Op L := ann b + cre b

lemma toggle_unit (b : Mode L) (x y : State L) :
    overlap (toggle b x) (toggle b y) = overlap x y := by
  have ha (u v w : State L) : overlap (u+v) w = overlap u w + overlap v w := by
    rw [← ov_flip, ov_add, star_add, ov_flip, ov_flip]
  have hi : toggle b * toggle b = 1 := by
    simp only [toggle, add_mul, mul_add, ann_nil, cre_nil, zero_add, add_zero]
    rw [add_comm, car_same]
  have hadj (u v : State L) : overlap (toggle b u) v = overlap u (toggle b v) := by
    simp only [toggle, LinearMap.add_apply, ha, adj_ann, adj_cre, ov_add, add_comm]
  rw [hadj, ← mul_apply_eq_comp, hi, one_apply_eq_self]

lemma off_toggle {a b : Mode L} (h : a ≠ b) :
    ann a * toggle b = -(toggle b * ann a) := by
  rw [toggle, mul_add, add_mul, ann_ann _ _ h, ann_cre _ _ h, neg_add]

lemma through {a b : Mode L} (h : a ≠ b) (x : State L) :
    ann a (toggle b x) = -(toggle b (ann a x)) := by
  rw [← mul_apply_eq_comp, off_toggle h, LinearMap.neg_apply, mul_apply_eq_comp]

lemma toggle_ann (b : Mode L) (x : State L) :
    ann b (toggle b x) = toggle b (cre b x) := by
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, toggle, mul_add, add_mul, ann_nil, cre_nil,
    zero_add, add_zero]

lemma toggle_cre (b : Mode L) (x : State L) :
    cre b (toggle b x) = toggle b (ann b x) := by
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, toggle, mul_add, add_mul, ann_nil, cre_nil,
    zero_add, add_zero]

def localSpin (a b : Mode L) : Op L := toggle b * (turn (rotor a b) (-1) * toggle b)

lemma local_unit {a b : Mode L} (h : a ≠ b) (x y : State L) :
    overlap (localSpin a b x) (localSpin a b y) = overlap x y := by
  simp only [localSpin, mul_apply_eq_comp, toggle_unit,
    turn_unit h (show (-1:ℂ)^2 = 1 by norm_num) (by simp)]

lemma local_up {a b : Mode L} (h : a ≠ b) (x : State L) :
    ann a (localSpin a b x) = halfRoot • localSpin a b (ann a x + ann b x) := by
  have he (y : State L) : ann a (turn (rotor a b) (-1) y) =
      halfRoot • turn (rotor a b) (-1) (ann a y - cre b y) := by
    rw [← mul_apply_eq_comp, turn_ann h (show (-1:ℂ)^2 = 1 by norm_num)]
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.add_apply, neg_smul,
      one_smul, map_smul, sub_eq_add_neg]
  simp only [localSpin, mul_apply_eq_comp, through h, he, toggle_cre, map_add, map_sub,
    map_smul, map_neg]
  rw [← smul_neg, neg_sub, sub_neg_eq_add, add_comm]

lemma local_down {a b : Mode L} (h : a ≠ b) (x : State L) :
    ann b (localSpin a b x) = halfRoot • localSpin a b (ann b x - ann a x) := by
  have he (y : State L) : cre b (turn (rotor a b) (-1) y) =
      halfRoot • turn (rotor a b) (-1) (cre b y + ann a y) := by
    rw [← mul_apply_eq_comp, ← turn_swap h, neg_neg,
      turn_cre h.symm (show (1:ℂ)^2 = 1 by norm_num)]
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.add_apply, one_smul, map_smul]
  simp only [localSpin, mul_apply_eq_comp, toggle_ann, he, through h, toggle_cre, map_add,
    map_smul, map_neg, sub_eq_add_neg]

lemma two_signs {A B C : Op L} (h : A*B = -(B*A)) (k : A*C = -(C*A)) :
    Commute A (B*C) := by
  change A * (B*C) = B*C*A
  rw [← mul_assoc, h, nmOp, mul_assoc, k, mnOp, neg_neg, mul_assoc]

lemma local_remote {a b c : Mode L} (ha : c ≠ a) (hb : c ≠ b) :
    Commute (ann c) (localSpin a b) := by
  have hh : Commute (ann c) (rotor a b) :=
    (two_signs (ann_cre _ _ ha) (ann_cre _ _ hb)).sub_right
      (two_signs (ann_ann _ _ hb) (ann_ann _ _ ha))
  have hk : Commute (ann c) (turn (rotor a b) (-1)) :=
    ((Commute.one_right _).add_right ((hh.mul_right hh).smul_right _)).add_right (hh.smul_right _)
  apply two_signs (off_toggle hb)
  rw [← mul_assoc, hk.eq, mul_assoc, off_toggle hb, mnOp, mul_assoc]

def Spins (R : Op L) (i : Site L) : Prop :=
  ∀ x : State L, ann (i,0) (R x) = halfRoot • R (ann (i,0) x + ann (i,1) x) ∧
    ann (i,1) (R x) = halfRoot • R (ann (i,1) x - ann (i,0) x)

def Clear (R : Op L) (i : Site L) : Prop :=
  ∀ (s : Spin) (x : State L), ann (i,s) (R x) = R (ann (i,s) x)

lemma clear_local {i j : Site L} (h : j ≠ i) : Clear (localSpin (i,0) (i,1)) j := by
  intro s x
  have hn (t : Spin) : (j,s) ≠ (i,t) := fun he => h (congrArg Prod.fst he)
  rw [← mul_apply_eq_comp, (local_remote (hn 0) (hn 1)).eq, mul_apply_eq_comp]

lemma product (S : Finset (Site L)) : ∃ R : Op L,
    (∀ x y, overlap (R x) (R y) = overlap x y) ∧ (∀ i ∈ S, Spins R i) ∧
    ∀ i ∉ S, Clear R i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, fun _ _ => rfl, by simp, fun _ _ _ _ => rfl⟩
  | @insert i S hi ih =>
    obtain ⟨R,hr,hs,hc⟩ := ih
    refine ⟨localSpin (i,0) (i,1) * R, ?_, ?_, ?_⟩
    · intro x y
      rw [mul_apply_eq_comp, mul_apply_eq_comp, local_unit (by simp), hr]
    · intro j hj x
      rcases Finset.mem_insert.mp hj with rfl | hj
      · constructor
        · rw [mul_apply_eq_comp, local_up (by simp), hc j hi 0, hc j hi 1, ← map_add, mul_apply_eq_comp]
        · rw [mul_apply_eq_comp, local_down (by simp), hc j hi 0, hc j hi 1, ← map_sub, mul_apply_eq_comp]
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      constructor
      · rw [mul_apply_eq_comp, clear_local hji 0, (hs j hj x).1, map_smul, mul_apply_eq_comp]
      · rw [mul_apply_eq_comp, clear_local hji 1, (hs j hj x).2, map_smul, mul_apply_eq_comp]
    · intro j hj s x
      simp only [Finset.mem_insert, not_or] at hj
      rw [mul_apply_eq_comp, clear_local hj.1, hc _ hj.2, mul_apply_eq_comp]

variable {R : Op L}

lemma rotated_pair (h : ∀ i, Spins R i) (x : State L) (i j : Site L) :
    ann (j,1) (ann (i,0) (R x)) =
      (1/2:ℂ) • R ((ann (j,1) - ann (j,0)) ((ann (i,0) + ann (i,1)) x)) := by
  rw [(h i x).1, map_smul, (h j _).2, smul_smul, ← pow_two, halfRoot_sq]
  rfl

lemma same_site (h : ∀ i, Spins R i) (x : State L) (i : Site L) :
    ann (i,1) (ann (i,0) (R x)) = R (ann (i,1) (ann (i,0) x)) := by
  have he : (ann (i,1) - ann (i,0)) * (ann (i,0) + ann (i,1)) =
      ann (i,1) * ann (i,0) + ann (i,1) * ann (i,0) := by
    rw [sub_mul, mul_add, mul_add, ann_nil, ann_nil, add_zero, zero_add,
      ann_ann (i,0) (i,1) (by simp), sub_neg_eq_add]
  have hact : (ann (i,1) - ann (i,0)) ((ann (i,0) + ann (i,1)) x) =
      (ann (i,1) * ann (i,0) + ann (i,1) * ann (i,0)) x :=
    congrArg (fun A : Op L => A x) he
  rw [rotated_pair h, hact, LinearMap.add_apply, map_add,
    ← two_smul ℂ, smul_smul, show (1/2:ℂ) * 2 = 1 by norm_num, one_smul,
    mul_apply_eq_comp]

lemma trace_rotation (u v w z : State L) :
    dotR (halfRoot • (u+v)) (halfRoot • (w+z)) +
      dotR (halfRoot • (v-u)) (halfRoot • (z-w)) = dotR u w + dotR v z := by
  have hsub (x y t : State L) : dotR (x-y) t = dotR x t - dotR y t := by
    rw [dotR_comm, dr_sub, dotR_comm t x, dotR_comm t y]
  simp only [halfRoot, dr_left, dotR_rmul, dr_add_left, dotR_add, hsub, dr_sub]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

lemma spin_trace (hr : ∀ u v, overlap (R u) (R v) = overlap u v)
    (h : ∀ i, Spins R i) (x : State L) (i j : Site L) :
    (∑ s : Spin, dotR (ann (i,s) (R x)) (ann (j,s) (R x))) =
      ∑ s : Spin, dotR (ann (i,s) x) (ann (j,s) x) := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two, (h i x).1, (h j x).1, (h i x).2, (h j x).2,
    map_add, map_add, map_sub, map_sub, trace_rotation]
  simp only [dotR, hr]

lemma spin_energy (hr : ∀ u v, overlap (R u) (R v) = overlap u v)
    (h : ∀ i, Spins R i) (x : State L) (U : ℝ) :
    energy U (R x) = energy U x := by
  have hd (i : Site L) : doubleOccupancy (R x) i = doubleOccupancy x i := by
    simp only [doubleOccupancy, ← ann_apply, same_site h, hr]
  have hk (i j : Site L) :
      (∑ s : Spin, hopping i j *
        (overlap (annihilate (i,s) (R x)) (annihilate (j,s) (R x))).re) =
      (∑ s : Spin, hopping i j *
        (overlap (annihilate (i,s) x) (annihilate (j,s) x)).re) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact congrArg (hopping i j * ·) (spin_trace hr h x i j)
  simp only [energy, hd, hk]

lemma spin_number (hr : ∀ u v, overlap (R u) (R v) = overlap u v)
    (h : ∀ i, Spins R i) (x : State L) :
    dotR (R x) (totalN L (R x)) = dotR x (totalN L x) := by
  have he (y : State L) : dotR y (totalN L y) =
      ∑ i : Site L, ∑ s : Spin, dotR (ann (i,s) y) (ann (i,s) y) := by
    rw [totalN, Fintype.sum_prod_type, LinearMap.sum_apply, dotR_sum]
    apply Fintype.sum_congr
    intro i
    rw [LinearMap.sum_apply, dotR_sum]
    exact Fintype.sum_congr _ _ fun s => congrArg Complex.re (adj_ann (i,s) y (ann (i,s) y)).symm
  rw [he, he]
  exact Fintype.sum_congr _ _ fun i => spin_trace hr h x i i

end SpinTurn

open SpinTurn

end Hubbard.GraphPair

namespace Hubbard.GraphPair
open Finset
variable {L : Graph Δ}

def EnergyEquivalent (x y : State L) : Prop :=
  overlap y y = overlap x x ∧ ∀ U μ : ℝ,
    energy U y - μ * dotR y (totalN L y) = energy U x - μ * dotR x (totalN L x)

def phaseDown (z : ℂ) (x : State L) : State L :=
  fun S => (∏ a ∈ S, z ^ a.2.val) * x S

lemma phaseDown_ann (z : ℂ) (x : State L) (a : Mode L) :
    ann a (phaseDown z x) = z ^ a.2.val • phaseDown z (ann a x) := by
  funext S
  by_cases h : a ∈ S
  · simp [ann_apply, annihilate, h, phaseDown]
  simp only [ann_apply, annihilate, h, ite_false, phaseDown, prod_insert h, Pi.smul_apply,
    smul_eq_mul]
  ring

lemma phaseDown_ov {z : ℂ} (hz : ‖z‖ = 1) (x y : State L) :
    overlap (phaseDown z x) (phaseDown z y) = overlap x y := by
  apply Fintype.sum_congr
  intro S
  let c := ∏ a ∈ S, z ^ a.2.val
  have hc : ‖c‖ = 1 := by simp [c, norm_prod, hz]
  have he : star c * c = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    simp
  change star (c * x S) * (c * y S) = _
  rw [star_mul, mul_assoc, ← mul_assoc (star c), he, one_mul]

lemma phaseDown_equiv {z : ℂ} (hz : ‖z‖ = 1) (x : State L) :
    EnergyEquivalent x (phaseDown z x) := by
  have hp (s : Spin) : star (z ^ s.val) * z ^ s.val = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hz]
    simp
  have ht : totalN L (phaseDown z x) = phaseDown z (totalN L x) := by
    funext S
    simp only [totalN_apply, phaseDown]
    exact mul_left_comm _ _ _
  have ho (s : Spin) (v w : State L) :
      overlap (z ^ s.val • phaseDown z v) (z ^ s.val • phaseDown z w) = overlap v w := by
    rw [ov_smul_left, ov_smul, ← mul_assoc, hp, one_mul, phaseDown_ov hz]
  refine ⟨phaseDown_ov hz x x, fun U μ => ?_⟩
  rw [← ham_energy, ← ham_energy U x, ham_form, ham_form, ht]
  simp only [phaseDown_ann, dotR, Fin.val_zero, pow_zero, one_smul, ho,
    phaseDown_ov hz]

end Hubbard.GraphPair
/-! ## From transition amplitudes to arbitrary complex coefficients -/
namespace Hubbard.GraphPair
open Finset
variable {L : Graph Δ} {U C ε : ℝ}

lemma unit_amp_sq (y : State L) (hp : 0 < dotR y y) :
    ‖overlap (unitState y) y‖^2 = dotR y y := by
  have h : dotR (unitState y) y = Real.sqrt (dotR y y) := by
    rw [unitState,dr_left,← Real.sq_sqrt hp.le]
    rw [Real.sqrt_sq (Real.sqrt_nonneg _),sq,← mul_assoc,inv_mul_cancel₀
      (Real.sqrt_pos.mpr hp).ne',one_mul]
  have hu := normalized_dot (unit_overlap hp)
  apply le_antisymm
  · have hh := overlap_bound_pair (show (0:ℝ) ≤ 1 by norm_num) (Real.sqrt_nonneg (dotR y y))
      (show dotR (unitState y) (unitState y) ≤ 1^2 by rw [hu,one_pow])
      (Real.sq_sqrt hp.le).symm.le
    rw [one_mul] at hh
    exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (Real.sq_sqrt hp.le)
  · have hh := h.symm.trans_le (Complex.re_le_norm _)
    exact (Real.sq_sqrt hp.le).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2)

end Hubbard.GraphPair

namespace Hubbard.GraphPair
open Matrix Finset
open scoped ComplexOrder
variable {L : Graph Δ} {U ε : ℝ}

/-- The two maps R and R† in Lemma A1. Pair coefficients use the sum
of squared moduli, and many-body states use the overlap inner product. -/
def pairMap (x : State L) : (PairIndex L → ℂ) →ₗ[ℂ] State L where
  toFun := combination x
  map_add' a b := by simp [combination,add_smul,sum_add_distrib]
  map_smul' c a := by simp [combination,mul_smul,smul_sum]

def pairAdjoint (x : State L) : State L →ₗ[ℂ] (PairIndex L → ℂ) where
  toFun v p := overlap (removePair x p) v
  map_add' v w := by ext p; simp [ov_add]
  map_smul' c v := by ext p; simp [ov_smul]

lemma pairMap_adjoint (x v : State L) (a : PairIndex L → ℂ) :
    overlap (pairMap x a) v = star a ⬝ᵥ pairAdjoint x v := by
  change overlap (combination x a) v = ∑ p, star (a p) * overlap (removePair x p) v
  simp only [combination,ov_sum_left,ov_smul_left]

lemma fullPairGram_apply (x : State L) (a : PairIndex L → ℂ) :
    fullPairGram x *ᵥ a = pairAdjoint x (pairMap x a) := by
  funext p
  change _ = overlap (removePair x p) (combination x a)
  simp only [combination,ov_sum,ov_smul,mulVec,dotProduct,fullPairGram,of_apply]
  exact Fintype.sum_congr _ _ fun q => mul_comm _ _

lemma fullPairGram_bilinear (x : State L) (a b : PairIndex L → ℂ) :
    star a ⬝ᵥ (fullPairGram x *ᵥ b) = overlap (combination x a) (combination x b) := by
  rw [fullPairGram_apply,← pairMap_adjoint]
  rfl

lemma fullPairGram_form (x : State L) (a : PairIndex L → ℂ) :
    star a ⬝ᵥ (fullPairGram x *ᵥ a) =
      overlap (combination x a) (combination x a) :=
  fullPairGram_bilinear x a a

lemma fullPairGram_psd (x : State L) : (fullPairGram x).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨fullPairGram_hermitian x, ?_⟩
  intro a
  rw [fullPairGram_form, ov_self, ← length_sq, Complex.nonneg_iff, Complex.ofReal_re,
    Complex.ofReal_im]
  exact ⟨sq_nonneg _, rfl⟩

lemma largestFullEigenvalue_nonneg (x : State L) :
    0 ≤ largestFullEigenvalue x := by
  unfold largestFullEigenvalue
  obtain ⟨p,hp⟩ := pairIndex_nonempty L
  exact ((fullPairGram_psd x).eigenvalues_nonneg p).trans
    (le_sup' (fullPairGram_hermitian x).eigenvalues hp)

/-- Appendix A, Eq. (3). The Gram form is bounded by the largest eigenvalue
times the squared norm of the coefficients. -/
theorem fullPairGram_rayleigh (x : State L) (a : PairIndex L → ℂ) :
    dotR (combination x a) (combination x a) ≤ largestFullEigenvalue x * ∑ p, ‖a p‖^2 := by
  let H := fullPairGram_hermitian x
  let r := largestFullEigenvalue x
  have hp : ((r : ℂ) • (1 : Matrix (PairIndex L) (PairIndex L) ℂ) -
      fullPairGram x).PosSemidef := by
    let V := Unitary.conjStarAlgAut ℂ _ H.eigenvectorUnitary
    have hd : ((r : ℂ) • (1 : Matrix (PairIndex L) (PairIndex L) ℂ) -
        diagonal (RCLike.ofReal ∘ H.eigenvalues)).PosSemidef := by
      rw [← diagonal_one, ← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
      intro p
      simp only [Pi.smul_apply, smul_eq_mul, mul_one, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal, sub_nonneg, Complex.real_le_real]
      exact le_sup' H.eigenvalues (mem_univ p)
    have h := hd.mul_mul_conjTranspose_same (H.eigenvectorUnitary : Matrix (PairIndex L) (PairIndex L) ℂ)
    change (V _).PosSemidef at h
    rw [map_sub, map_smul, map_one, show V _ = fullPairGram x from H.spectral_theorem.symm] at h
    exact h
  have h := (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg a)).1
  have hnorm : star a ⬝ᵥ a = ((∑ p, ‖a p‖^2 : ℝ) : ℂ) := by
    simp [dotProduct, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    fullPairGram_form, hnorm, smul_eq_mul, ← Complex.ofReal_mul,
    Complex.sub_re, Complex.ofReal_re, sub_nonneg] at h
  exact h

theorem fullPairGram_max (x : State L) :
    IsGreatest {y : ℝ | ∃ a : PairIndex L → ℂ, (∑ p, ‖a p‖^2) = 1 ∧
        dotR (combination x a) (combination x a) = y} (largestFullEigenvalue x) := by
  constructor
  · let H := fullPairGram_hermitian x
    obtain ⟨p,_,hp⟩ := Finset.exists_mem_eq_sup' (pairIndex_nonempty L) H.eigenvalues
    refine ⟨⇑(H.eigenvectorBasis p),?_,?_⟩
    · rw [← PiLp.norm_sq_eq_of_L2, H.eigenvectorBasis.orthonormal.1 p, one_pow]
    · unfold largestFullEigenvalue
      rw [hp,H.eigenvalues_eq p,fullPairGram_form]
      rfl
  · rintro _ ⟨a,ha,rfl⟩
    simpa only [ha,mul_one] using fullPairGram_rayleigh x a

def transitionWeight (x v : State L) : ℝ :=
  ∑ p, ‖overlap v (removePair x p)‖^2

lemma transitionWeight_le (x v : State L) (hv : dotR v v ≤ 1) :
    transitionWeight x v ≤ largestFullEigenvalue x := by
  let a := pairAdjoint x v
  have ha' (p : PairIndex L) : a p = star (overlap v (removePair x p)) :=
    (ov_flip _ _).symm
  have ha : ∑ p, ‖a p‖^2 = transitionWeight x v := by
    simp only [ha',norm_star,transitionWeight]
  have hid : dotR v (combination x a) = transitionWeight x v := by
    rw [combination,dotR_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [dotR,ov_smul]
    simp only [ha',Complex.star_def,← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have h := (dot_le_length v (combination x a)).trans
    (mul_le_of_le_one_left (length_nonneg _) ((Real.sqrt_le_sqrt hv).trans_eq Real.sqrt_one))
  rw [hid] at h
  have h0 : 0 ≤ transitionWeight x v := by unfold transitionWeight; positivity
  rcases h0.eq_or_lt with hzero | hp
  · exact hzero.symm.trans_le (largestFullEigenvalue_nonneg x)
  have hh := pow_le_pow_left₀ h0 h 2
  rw [length_sq,sq] at hh
  have hb := fullPairGram_rayleigh x a
  rw [ha] at hb
  exact le_of_mul_le_mul_right (hh.trans hb) hp

/-- Appendix A, Eq. (7). The full pair occupation equals the maximum
transition weight for a single normalized final state. -/
theorem fullPairGram_dual (x : State L) :
    IsGreatest {y : ℝ | ∃ v : State L, overlap v v = 1 ∧ transitionWeight x v = y}
      (largestFullEigenvalue x) := by
  refine ⟨?_,?_⟩
  · obtain ⟨a,ha,he⟩ := (fullPairGram_max x).1
    rcases (largestFullEigenvalue_nonneg x).eq_or_lt with hzero | hpos
    · let v : State L := Pi.single ∅ 1
      have hv : overlap v v = 1 := by simp [v,overlap,Pi.single_apply]
      refine ⟨v,hv,le_antisymm (transitionWeight_le x v (normalized_dot hv).le) ?_⟩
      rw [← hzero]
      unfold transitionWeight
      positivity
    have hp := he.trans_gt hpos
    let v := unitState (combination x a)
    have hv : overlap v v = 1 := unit_overlap hp
    refine ⟨v,hv,le_antisymm (transitionWeight_le x v (normalized_dot hv).le) ?_⟩
    rw [← he, ← unit_amp_sq _ hp]
    change ‖overlap v (combination x a)‖ ^ 2 ≤ _
    simp only [combination,ov_sum,ov_smul]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simp only [Complex.norm_mul]
    have h := sum_mul_sq_le_sq_mul_sq univ (fun p => ‖a p‖)
      (fun p => ‖overlap v (removePair x p)‖)
    rw [ha,one_mul] at h
    exact h
  · rintro _ ⟨v,hv,rfl⟩
    exact transitionWeight_le x v (normalized_dot hv).le

end Hubbard.GraphPair

namespace Hubbard.GraphPair
open Matrix Finset
variable {L : Graph Δ} {N : ℕ} {x : State L}

lemma remove_count (h : Sector N x) :
    (∑ a : Mode L, overlap (ann a x) (ann a x)) = (N:ℂ) * overlap x x := by
  rw [← ov_smul, ← totalN_sector h, totalN, LinearMap.sum_apply, ov_sum]
  exact sum_congr rfl fun a _ => adj_ann a x (ann a x)

/-- The ordered-pair normalization on a canonical N-particle vector. -/
lemma fullPairGram_trace (h : Sector N x) (hx : overlap x x = 1) :
    (fullPairGram x).trace = (N:ℂ) * ((N-1 : ℕ):ℂ) := by
  rw [Matrix.trace, Fintype.sum_prod_type (α₁:=Mode L) (α₂:=Mode L)]
  simp only [Matrix.diag_apply, fullPairGram, Matrix.of_apply, removePair]
  have hc (a : Mode L) := remove_count (ann_sector a h)
  simp only [hc, ← mul_sum, remove_count h, hx, mul_one]
  rw [mul_comm]

end Hubbard.GraphPair

/-! ## Pair signals and three staggered spin components -/

namespace Hubbard.GraphPair
open Finset Reflect
variable {L : Graph Δ}

def packet (f : Site L → ℂ) (t : Spin) : Op L := ∑ j, f j • ann (j,t)

abbrev Family (L : Graph Δ) := Site L → Site L → ℂ

def pairOp (f : Family L) (s t : Spin) (i : Site L) : Op L :=
  packet (f i) t * ann (i,s)

def signalOp (f : Family L) (s t : Spin) (m : ℕ) (i : Site L) : Op L :=
  lineOp (pairOp f s t) m i

def signal (f : Family L) (s t : Spin) (m : ℕ) (i : Site L) (z : State L) : ℝ :=
  dotR z (signalOp f s t m i z)

def persistent (Δ : ℕ) (U : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ m M : ℕ, 0 < m →
    ∃ (L : Graph Δ) (x z : State L) (i : Site L) (f : Family L) (s t : Spin),
      M ≤ L.n ∧ 4 ≤ L.n ∧ L.Bipartite ∧ GroundState U x ∧ overlap z z = 1 ∧
      excess U x z ≤ 1 / ((M:ℝ)+1) ∧ (∀ i, ∑ j, ‖f i j‖^2 ≤ 1) ∧ c ≤ signal f s t m i z

def longitudinal (m : ℕ) (i : Site L) : Op L :=
  (2:ℂ)⁻¹ • (lineOp (SpinBound.flip 0 0) m i - lineOp (SpinBound.flip 1 1) m i)

def component (b : Option Bool) (m : ℕ) (i : Site L) : Op L :=
  match b with
  | none => longitudinal m i
  | some c => axis c m i

def ForcesVariance (Δ : ℕ) (U : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ b : ℝ, 0 < b ∧ ∀ m : ℕ, 0 < m → ∃ ε : ℝ, 0 < ε ∧
    ∀ {L : Graph Δ} (x z : State L) (i : Site L) (f : Family L) (s t : Spin),
      m ≤ L.n → L.Bipartite → GroundState U x → overlap z z = 1 →
      excess U x z ≤ ε → (∀ j : Fin m, ∑ k, ‖f (lineSite i j) k‖^2 ≤ 1) →
      c ≤ signal f s t m i z →
      ∃ j : Option Bool, b ≤ axisVar (component j m i) z

end Hubbard.GraphPair

/-! ## Smeared annihilators and the CAR -/

namespace Hubbard.GraphPair

open Finset
variable {L : Graph Δ} {ι : Type} [Fintype ι]

def lower (e : ι → Mode L) (f : ι → ℂ) : Op L := ∑ i, f i • ann (e i)

def upper (e : ι → Mode L) (f : ι → ℂ) : Op L := ∑ i, star (f i) • cre (e i)

lemma lower_adj (e : ι → Mode L) (f : ι → ℂ) (x y : State L) :
    overlap (lower e f x) y = overlap x (upper e f y) := by
  simp only [lower, upper, LinearMap.sum_apply, LinearMap.smul_apply, ov_sum_left,
    ov_sum, ov_smul_left, ov_smul, adj_ann]

lemma upper_adj (e : ι → Mode L) (f : ι → ℂ) (x y : State L) :
    overlap (upper e f x) y = overlap x (lower e f y) := by
  rw [← ov_flip, ← lower_adj, ov_flip]

lemma lower_car {e : ι → Mode L} (he : Function.Injective e) (f : ι → ℂ) :
    lower e f * upper e f + upper e f * lower e f =
      ((∑ i, ‖f i‖ ^ 2 : ℝ) : ℂ) • (1 : Op L) := by
  classical
  have h (i j : ι) :
      f i • ann (e i) * (star (f j) • cre (e j)) +
      star (f j) • cre (e j) * (f i • ann (e i)) =
      if i = j then (↑(‖f i‖^2 : ℝ) : ℂ) • (1 : Op L) else 0 := by
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      smul_smul, smul_smul, mul_comm (star _), ← smul_add]
    by_cases hij : i = j
    · subst j
      rw [car_same, ite_eq_left rfl, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · rw [ann_cre _ _ (he.ne hij), neg_add_cancel, smul_zero, ite_eq_right hij]
  unfold lower upper
  rw [sum_mul, mul_sum, ← sum_add_distrib]
  simp only [sum_mul, mul_sum, ← sum_add_distrib, h, sum_ite_eq, mem_univ, ite_true,
    Complex.ofReal_sum, sum_smul]

lemma lower_norm {e : ι → Mode L} (he : Function.Injective e) (f : ι → ℂ) (x : State L) :
    dotR (lower e f x) (lower e f x) + dotR (upper e f x) (upper e f x) =
      (∑ i, ‖f i‖ ^ 2) * dotR x x := by
  have h := congrArg (fun A : Op L => dotR x (A x)) (lower_car he f)
  simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self,
    dotR_add, dotR_rmul] at h
  rw [add_comm, dotR, dotR, upper_adj, lower_adj]
  exact h

lemma dot_nonneg (x : State L) : 0 ≤ dotR x x := by
  rw [dotR_eq_sum]; exact sum_nonneg fun _ _ => sq_nonneg _

lemma lower_contract {e : ι → Mode L} (he : Function.Injective e) {f : ι → ℂ}
    (hf : ∑ i, ‖f i‖ ^ 2 ≤ 1) : Contract (lower e f) := by
  intro x
  exact (le_add_of_nonneg_right (dot_nonneg _)).trans ((lower_norm he f x).le.trans
    (mul_le_of_le_one_left (dot_nonneg _) hf))

lemma packet_contract {f : Site L → ℂ} (hf : ∑ j, ‖f j‖^2 ≤ 1) (t : Spin) :
    Contract (packet f t) :=
  lower_contract (e:=fun i => (i,t)) (fun _ _ h => congrArg Prod.fst h) hf

lemma upper_contract {e : ι → Mode L} (he : Function.Injective e) {f : ι → ℂ}
    (hf : ∑ i, ‖f i‖ ^ 2 ≤ 1) : Contract (upper e f) := by
  intro x
  exact (le_add_of_nonneg_left (dot_nonneg _)).trans ((lower_norm he f x).le.trans
    (mul_le_of_le_one_left (dot_nonneg _) hf))

end Hubbard.GraphPair
/-! ## Local commutator estimates for all components of the staggered spin -/

namespace Hubbard.GraphPair.Cost
open Finset Reflect Reflect.SpinBound
variable {L : Graph Δ} {m : ℕ}

lemma twice {R : Type} [Ring R] {a b c : R} (h : a*b = -(b*a))
    (h' : a*c = -(c*a)) : Commute a (b*c) := by
  change a*(b*c) = b*c*a
  rw [← mul_assoc,h,neg_mul,mul_assoc,h',mul_neg,neg_neg,mul_assoc]

lemma fields {i j : Site L} (h : i ≠ j) (r s t : Spin) :
    Commute (ann (i,r)) (SpinBound.flip s t j) ∧ Commute (cre (i,r)) (SpinBound.flip s t j) := by
  have hs : (i,r) ≠ (j,s) := by simp [h]
  have ht : (i,r) ≠ (j,t) := by simp [h]
  constructor
  · apply Commute.smul_right
    exact sub_eq_zero.mp ((ann_bilinear _ _ _).trans (ite_eq_right hs))
  · apply Commute.smul_right
    exact twice (cre_cre _ _ hs) (cre_ann _ _ ht)

lemma component_map {F : Op L →ₗ[ℂ] Op L} {a : ℝ} (j : Option Bool)
    (i : Site L) (h : ∀ s t, OpBound (F (lineOp (SpinBound.flip s t) m i)) a) :
    OpBound (F (component j m i)) a := by
  cases j with
  | none =>
    rw [component, longitudinal, map_smul, map_sub, sub_eq_add_neg]
    exact half (h 0 0) (minus (h 1 1))
  | some c =>
    cases c <;> simp only [component,axis,ite_true,Bool.false_eq_true,ite_false,map_smul,map_add]
    · exact half (h 1 0) (h 0 1)
    · exact half (scale (h 1 0) _ (by simp)) (scale (h 0 1) _ (by simp))

lemma component_bound (j : Option Bool) (hm : 0 < m) (i : Site L) :
    OpBound (component j m i) 1 :=
  component_map (F := LinearMap.id) j i (fun s t => line_bound s t hm i)

lemma component_contract (j : Option Bool) (hm : 0 < m) (i : Site L) :
    Contract (component j m i) := by
  intro z
  rw [← length_sq, ← length_sq]
  exact pow_le_pow_left₀ (length_nonneg _) ((component_bound j hm i z).trans_eq (one_mul _)) _

lemma component_symm (j : Option Bool) (m : ℕ) (i : Site L) (x y : State L) :
    dotR x (component j m i y) = dotR y (component j m i x) := by
  cases j with
  | some c => exact axis_symm c m i x y
  | none =>
    have h (s : Spin) (k : Site L) :
        dotR x (SpinBound.flip s s k y) = dotR y (SpinBound.flip s s k x) := by
      change dotR x ((checker k : ℂ) • number (k,s) y) = dotR y ((checker k : ℂ) • number (k,s) x)
      rw [dotR_rmul, dotR_rmul, dotR_comm y, dotR, dotR, adj_number]
    simp only [component, longitudinal, lineOp, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.sum_apply, show (2:ℂ)⁻¹ = ((2:ℝ)⁻¹:ℝ) by norm_num,
      show (m:ℂ)⁻¹ = ((m:ℝ)⁻¹:ℝ) by simp, dotR_rmul, dr_sub, dotR_sum, h]

lemma reverse {A B : Op L} {a : ℝ} (h : OpBound (bracket A B) a) :
    OpBound (bracket B A) a := by
  rw [show bracket B A = -bracket A B from (neg_sub _ _).symm]
  exact minus h

end Hubbard.GraphPair.Cost
