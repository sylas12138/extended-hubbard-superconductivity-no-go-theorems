module
public import NoGo.Invariant
@[expose] public section

/-! # A bounded spanning theorem for arbitrary even spin tensors

All constants below depend on the fixed number of legs alone. We choose a
linear section of the finite-dimensional pairing map. It need not give
unique coordinates or be optimal in norm.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended
open Finset Equiv
variable {p : ℕ}

abbrev PairPerm (p : ℕ) := Perm (Fin (2*p))

def matchingMap (p : ℕ) : (PairPerm p → ℂ) →ₗ[ℂ] (Spins (2*p) → ℂ) where
  toFun a i := ∑ π, a π * matched π i
  map_add' a b := by funext i; simp [add_mul,sum_add_distrib]
  map_smul' z a := by funext i; simp [mul_assoc,Finset.mul_sum]

def matchSpace (p : ℕ) := LinearMap.range (matchingMap p)

lemma matched_mem (π : PairPerm p) : matched π ∈ matchSpace p := by
  refine ⟨fun μ => if μ = π then 1 else 0,?_⟩
  funext i
  simp [matchingMap,ite_mul]

lemma matching_sum {J : Type} [Fintype J] (a : J → ℂ) (π : J → PairPerm p) :
    (fun i => ∑ j, a j * matched (π j) i) ∈ matchSpace p := by
  have hm : (∑ j, a j • matched (π j)) ∈ matchSpace p :=
    (matchSpace p).sum_mem (fun j _ => (matchSpace p).smul_mem _ (matched_mem _))
  convert hm using 1
  funext i
  simp [Finset.sum_apply]

lemma matching_permute {c : Spins (2*p) → ℂ} (hc : c ∈ matchSpace p) (π : PairPerm p) :
    (fun i => c (i ∘ π)) ∈ matchSpace p := by
  obtain ⟨a,rfl⟩ := hc
  exact matching_sum a (fun μ => π * μ)

lemma matching_extend {c : Spins (2*p) → ℂ} (hc : c ∈ matchSpace p) :
    (fun i => eps (i 0) (i 1) * c (backSpins i)) ∈ matchSpace (p+1) := by
  obtain ⟨a,rfl⟩ := hc
  have hm := matching_sum (p:=p+1) a (fun μ => keepFirst (keepFirst μ))
  convert hm using 1
  funext i
  simp only [matchingMap,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum,matched_extend]
  exact sum_congr rfl (fun μ _ => by ring)


lemma matching_descent {c : Spins (2*(p+1)) → ℂ} (hc : SpinInvariant c)
    (ih : ∀ d : Spins (2*p) → ℂ, SpinInvariant d → d ∈ matchSpace p)
    (π : PairPerm (p+1)) :
    (fun i => c i - c (i ∘ π)) ∈ matchSpace (p+1) := by
  induction π using Perm.swap_induction_on with
  | one =>
    convert (matchSpace (p+1)).zero_mem using 1
    funext i
    change c i - c i = 0
    rw [sub_self]
  | swap_mul π a b hab hπ =>
    obtain ⟨σ,ha,hb⟩ := choose_front (n:=2*p) hab
    have hfront := matching_extend (ih _ (hc.permute σ.symm).contract)
    have hf := matching_permute hfront σ
    have hp := matching_permute hπ (swap a b)
    convert (matchSpace (p+1)).add_mem hf hp using 1
    funext i
    rw [Pi.add_apply]
    rw [← front_antisym,swap_front,ha,hb]
    have he : (i ∘ σ) ∘ σ.symm = i := by funext k; simp
    rw [he,sub_add_sub_cancel]
    rfl

theorem SpinInvariant.match_mem {c : Spins (2*p) → ℂ} (hc : SpinInvariant c) :
    c ∈ matchSpace p := by
  induction p with
  | zero =>
    convert (matchSpace 0).smul_mem (c (fun _ => 0)) (matched_mem 1) using 1
    funext i
    have hi : i = fun _ => 0 := by funext k; exact Fin.elim0 k
    rw [hi,Pi.smul_apply,smul_eq_mul,matched,matching,mul_one]
  | succ p ih =>
    have hd : (∑ π : PairPerm (p+1), (fun i => c i - c (i ∘ π))) ∈ matchSpace (p+1) :=
      (matchSpace _).sum_mem (fun π _ => matching_descent hc (fun _ h => ih h) π)
    have hcard : (Fintype.card (PairPerm (p+1)):ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    convert (matchSpace _).smul_mem (Fintype.card (PairPerm (p+1)):ℂ)⁻¹ hd using 1
    funext i
    rw [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,sum_sub_distrib,
      hc.sum_zero (by omega),sub_zero,sum_const,card_univ,nsmul_eq_mul,
      inv_mul_cancel_left₀ hcard]

/-- Every SU(2)-invariant coefficient tensor, with no imposed permutation
symmetry, has uniformly bounded coordinates in the list of epsilon pairings. -/
theorem bound_match (p : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ c : Spins (2*p) → ℂ,
    SpinInvariant c → (∀ i, ‖c i‖ ≤ 1) →
    ∃ a : PairPerm p → ℂ, (∀ π, ‖a π‖ ≤ C) ∧ ∀ i, c i = ∑ π, a π * matched π i := by
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective (matchingMap p).rangeRestrict
    (matchingMap p).range_rangeRestrict
  let g := LinearMap.toContinuousLinearMap s
  refine ⟨‖g‖+1,by positivity,?_⟩
  intro c hc hnorm
  let y : (matchingMap p).range := ⟨c,hc.match_mem⟩
  have hy : ‖y‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr hnorm
  refine ⟨s y,?_,?_⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mp ?_
    change ‖g y‖ ≤ ‖g‖ + 1
    exact (g.le_opNorm _).trans (by nlinarith [norm_nonneg g])
  · have he : (matchingMap p) (s y) = c := congrArg Subtype.val (DFunLike.congr_fun hs y)
    exact fun i => congrFun he.symm i

end Hubbard.GraphPair.Reflect.Extended
