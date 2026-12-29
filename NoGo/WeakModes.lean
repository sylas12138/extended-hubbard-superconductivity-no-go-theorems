module
public import NoGo.WeakAugment

@[expose] public section

/-!
# Uniform cost of the exact diagonal profile

The three sidebands of the real cosine envelope may overlap each other.
Each band separately is orthogonal. The estimates use the full augmented
Gram matrix and keep the smaller, physical gradient for the pair cost.
-/

noncomputable section
namespace Hubbard.Ward.Weak
open Finset Torus
variable {L n u v : ℕ} [NeZero L] {γ : ℝ}

def freqSide (L n : ℕ) (k : Side) (i : Index u v) := carrier L i + offset L n k

def coeffSide (L n : ℕ) (i : Index u v) (k : Side) : ℂ :=
  (mult L n i : ℂ) * sideCoeff i.1 k

omit [NeZero L] in
theorem liftSide (hn : n ≤ u) (k : Side) (i : Index u v) (b : Bool) :
    ∃ t : ℤ, (if b then (freqSide L n k i).2 else (freqSide L n k i).1) = (t:ZMod L) ∧
    |t| ≤ 2*(↑(2 * rad i.1:ℕ):ℤ) := by
  have hny : n ≤ rad i.1 := hn.trans (rad_lo i.1)
  have hiy : i.1.2.2.2.val < rad i.1 := i.1.2.2.2.isLt
  let m := vert i.1.2.2.1 (rad i.1) (i.1.2.2.2.val+1)
  have hm : m ≤ 2 * rad i.1 := (vert_range _ (Nat.succ_pos _) hiy).2
  cases b
  · refine ⟨signed (xsign i.1.2.1 i.1.2.2.1) (rad i.1), ?_, ?_⟩
    · cases k <;> simp [freqSide,offset,carrier,pxy]
    · rw [signed_abs]; omega
  · cases k with
    | none =>
      refine ⟨signed i.2 m, by simp [freqSide,offset,carrier,pxy,m],?_⟩
      rw [signed_abs]
      omega
    | some s =>
      refine ⟨signed i.2 m + signed s n,by simp [freqSide,offset,carrier,pxy,m],?_⟩
      apply (abs_add_le _ _).trans
      rw [signed_abs,signed_abs]
      omega

theorem coeffSide_bound (hu : 1 ≤ u) (hv : 8*v ≤ L) (hn : n ≤ u)
    (i : Index u v) (k : Side) : ‖coeffSide L n i k‖ ≤ amp (rad i.1) := by
  rw [coeffSide,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (mult_bound hu hv hn i)).trans
    (sideCoeff_bound i.1 k)

theorem mode_expand (n : ℕ) (i : Index u v) (z : Cell L) :
    mode n i z = ∑ k : Side, coeffSide L n i k * wave (freqSide L n k i) z := by
  have hw0 : wave (offset L n none) z = 1 := by simp [offset,wave]
  have hw1 : wave (offset L n (some true)) z = wave ((0:ZMod L),n) z := by
    simp [offset,signed]
  have hw2 : wave (offset L n (some false)) z = star (wave ((0:ZMod L),n) z) := by
    rw [← wave_neg]
    simp [offset,signed]
  simp only [Side,Fintype.sum_option,Fintype.sum_bool,freqSide,wave_add_l,hw0,hw1,hw2]
  unfold mode envelope coeffSide sideCoeff cosine
  cases i.1.2.1 <;> simp only [Bool.false_eq_true,ite_false,ite_true,Complex.ofReal_mul] <;> ring

def component (L n : ℕ) [NeZero L] (γ : ℝ) (k : Side) (i : Index u v) :=
  augWave γ (freqSide L n k i) (coeffSide L n i k)

theorem aug_expand (γ : ℝ) (n : ℕ) (i : Index u v) :
    aug (L:=L) γ (mode n i) = fun e => ∑ k : Side, component L n γ k i e := by
  funext ⟨z,d⟩
  cases d <;> simp only [component,← aug_eq,aug,Links.d,mode_expand,
    Finset.sum_sub_distrib,Finset.mul_sum]

theorem component_orth (hu : 1 ≤ u) (hv : 8*v ≤ L) (n : ℕ) (γ : ℝ) (k : Side) :
    Orth (component (u:=u) (v:=v) L n γ k) := by
  refine aug_orth _ _ _ (fun i j h => carrier_inj hu hv ?_)
  exact add_right_cancel h

theorem component_norm (hu : 1 ≤ u) (hv : 8*v ≤ L) (hn : n ≤ u)
    (hg : 0 ≤ γ) (hg' : γ*L ≤ 2*u) (k : Side) (i : Index u v) :
    sqL (component L n γ k i) ≤ cap / rad i.1 :=
  aug_bound (hu.trans (rad_lo i.1)) hg
    (hg'.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast rad_lo i.1) (by norm_num))) (liftSide hn k i) (coeffSide_bound hu hv hn i k)

theorem profile_hs (hu : 1 ≤ u) (hv : 8*v ≤ L) (hn : n ≤ u)
    (hg : 0 ≤ γ) (hg' : γ*L ≤ 2*u) :
    hs (fun i : Index u v => aug (L:=L) γ (mode n i)) ≤
      648 * cap^2 * harmonicBand u v := by
  simp_rw [aug_expand]
  have h := sideband_hs (component_orth hu hv n γ) (component_norm hu hv hn hg hg')
  have he : (∑ i : Index u v, (cap / rad i.1)^2) =
      2 * (cap^2 * (4 * harmonicBand u v)) := by
    rw [← wave_sq hu, Fintype.sum_prod_type, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool,div_pow]
    ring
  apply h.trans
  rw [he]
  norm_num [Side]
  exact le_of_eq (by ring)

theorem cross_double {A : ℝ} (ha : 0 ≤ A) (hu : 1 ≤ u) :
    (∑ i : Index u v, ∑ j : Index u v, crossMin A (rad i.1) (rad j.1)) ≤
    128 * A * harmonicBand u v := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib]
  linarith only [cross_sum (v:=v) ha hu]

theorem profile_cost (hu : 1 ≤ u) (hv : 8*v ≤ L) (hn : n ≤ u)
    (hg : 0 ≤ γ) (hg' : γ*L ≤ 2*u) :
    (square L).pairCost (mode (u:=u) (v:=v) n) (fun i => amp (rad i.1)) ≤
      1152 * cap * harmonicBand u v := by
  have h (i : Index u v) : sqL ((square L).d (mode n i)) ≤ (9 * cap) / rad i.1 := by
    apply (sq_d_le γ _).trans
    rw [aug_expand]
    have hb := sideband_grad (v:=fun k => component L n γ k i)
      (fun k => component_norm hu hv hn hg hg' k i)
    apply hb.trans
    norm_num [Side]
    exact le_of_eq (by ring)
  apply le_trans _ ((cross_double (v:=v) (mul_nonneg (by norm_num : (0:ℝ) ≤ 9) cap_nonneg) hu).trans
    (le_of_eq (by ring)))
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    min_le_min (mul_le_mul_of_nonneg_left (h j) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (h i) (sq_nonneg _))

#print axioms profile_hs
#print axioms profile_cost
end Hubbard.Ward.Weak
