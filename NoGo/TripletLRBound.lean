module
public import NoGo.TripletLRHam
@[expose] public section

/-!
# Finite propagation with only the test support counted

The effect may have arbitrarily large support. We first conjugate the
commutator as a whole by negative time. This lets us apply the proved
Lieb–Robinson estimate with the small support in the second slot. Empty
supports are allowed. The constants and buffer are chosen before a graph,
a state, or any spectral discretization is given.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet.LR
open Matrix Finset Hubbard.Ward
open Hubbard.Ward.Locality (LocalAlgebra LocalHam MetricGraph heis heis_of_commute
  heis_add heis_zero heis_norm heis_cmt norm_cmt_le cmt_commute)
open scoped Matrix.Norms.L2Operator

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
variable {D : MetricGraph V} {LA : LocalAlgebra V ι} {L : LocalHam LA}
variable {R K m b : ℕ} {J T δ : ℝ} {A B H : Mat ι} {X Y : Finset V}

lemma static_bound (hL : L.UniformBound D R K J)
    (hA : A ∈ LA.alg Y) (hna : ‖A‖ ≤ 1) (hm : Y.card ≤ m) :
    ‖Cmt L.HFull A‖ ≤ m*J := by
  classical
  let U := univ.filter (fun i => ¬ Disjoint (L.supp i) Y)
  have he : Cmt L.HFull A = ∑ i ∈ U, Cmt (L.h i) A := by
    simp only [LocalHam.HFull,LocalHam.HSub,Cmt,Finset.sum_mul,Finset.mul_sum,
      ← sum_sub_distrib]
    symm
    refine sum_subset (subset_univ U) ?_
    intro i _ hi
    have hd : Disjoint (L.supp i) Y := by
      by_contra hn
      exact hi (mem_filter.mpr ⟨mem_univ _,hn⟩)
    exact cmt_commute (LA.disjoint_comm hd _ (L.local_mem i) _ hA)
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ ((LocalHam.touch_strength_le hL univ Y).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hL.posJ))
  exact sum_le_sum (fun i _ => (norm_cmt_le _ _).trans
    (mul_le_of_le_one_right (by positivity) hna))

lemma switch_time (hH : H.IsHermitian) (A B : Mat ι) (t : ℝ) :
    ‖Cmt (heis H t B) A‖ = ‖Cmt (heis H (-t) A) B‖ := by
  rw [← heis_norm hH (-t),heis_cmt,heis_add,neg_add_cancel,heis_zero]
  exact norm_sub_rev _ _

def envelope (R K m : ℕ) (J T : ℝ) :=
  2 * (m:ℝ) * Real.exp (LocalHam.lrVel R K J 1 * T)

lemma envelope_nonneg (R K m : ℕ) (J T : ℝ) : 0 ≤ envelope R K m J T := by
  unfold envelope; positivity

lemma envelope_small (R K m : ℕ) (J T : ℝ) (hδ : 0 < δ) :
    ∃ b : ℕ, envelope R K m J T * Real.exp (-(b:ℝ)) ≤ δ := by
  obtain ⟨b,hb⟩ := exists_nat_gt (envelope R K m J T / δ)
  refine ⟨b,?_⟩
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm δ]
  exact (div_le_iff₀ hδ).mp (hb.le.trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))

/-- Evolve the possibly extensive effect in the first slot. -/
lemma remote_first (hL : L.UniformBound D R K J) (hm : Y.card ≤ m)
    (hd : Disjoint X Y) (hsep : ∀ x ∈ X, ∀ y ∈ Y, b ≤ D.dist x y)
    (hA : A ∈ LA.alg X) (hB : B ∈ LA.alg Y)
    (hna : ‖A‖ ≤ 1) (hnb : ‖B‖ ≤ 1) {t : ℝ} (ht : |t| ≤ T) :
    ‖Cmt (heis L.HFull t A) B‖ ≤ envelope R K m J T * Real.exp (-(b:ℝ)) := by
  have hn : 0 ≤ envelope R K m J T * Real.exp (-(b:ℝ)) :=
    mul_nonneg (envelope_nonneg _ _ _ _ _) (Real.exp_pos _).le
  have h0 : Commute A B := LA.disjoint_comm hd _ hA _ hB
  rcases X.eq_empty_or_nonempty with hx|hx
  · have h : Commute L.HFull A :=
      L.HSub_commute hA (fun _ _ => by rw [hx]; exact disjoint_empty_right _)
    rw [heis_of_commute h,cmt_commute h0,norm_zero]
    exact hn
  rcases Y.eq_empty_or_nonempty with hy|hy
  · have h : Commute L.HFull B :=
      L.HSub_commute hB (fun _ _ => by rw [hy]; exact disjoint_empty_right _)
    rw [switch_time L.HFull_herm,heis_of_commute h,cmt_commute h0.symm,norm_zero]
    exact hn
  have hd' : b ≤ D.distSet X Y := by
    obtain ⟨x,hx',y,hy',hxy⟩ := D.exists_mem_distSet hx hy
    exact (hsep x hx' y hy').trans_eq hxy
  have hv := LocalHam.lrVel_nonneg (R:=R) (K:=K) (μ:=1) hL.posJ
  have hrem := LocalHam.lieb_robinson_disjoint hL zero_le_one univ hx hd hA hB t
  refine hrem.trans ?_
  rw [neg_one_mul]
  have he : Real.exp (LocalHam.lrVel R K J 1 * |t|) - 1 ≤
      Real.exp (LocalHam.lrVel R K J 1 * T) :=
    (sub_le_self _ zero_le_one).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hv))
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hd')))
    (Real.exp_pos _).le (envelope_nonneg _ _ _ _ _)
  refine le_trans (mul_le_mul_of_nonneg_left he (by positivity)) ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hprod : 2 * ‖A‖ * ‖B‖ ≤ 2 :=
    (mul_le_of_le_one_right (by positivity) hnb).trans
      (mul_le_of_le_one_right zero_le_two hna)
  exact mul_le_mul hprod (Nat.cast_le.mpr hm) (Nat.cast_nonneg _) zero_le_two

lemma remote_second (hL : L.UniformBound D R K J) (hm : Y.card ≤ m)
    (hd : Disjoint X Y) (hsep : ∀ x ∈ X, ∀ y ∈ Y, b ≤ D.dist x y)
    (hA : A ∈ LA.alg X) (hB : B ∈ LA.alg Y)
    (hna : ‖A‖ ≤ 1) (hnb : ‖B‖ ≤ 1) {t : ℝ} (ht : |t| ≤ T) :
    ‖Cmt (heis L.HFull t B) A‖ ≤ envelope R K m J T * Real.exp (-(b:ℝ)) := by
  rw [switch_time L.HFull_herm]
  exact remote_first hL hm hd hsep hA hB hna hnb (by rw [abs_neg]; exact ht)

#print axioms static_bound
#print axioms remote_second
end Hubbard.GraphPair.Reflect.Extended.Triplet.LR
