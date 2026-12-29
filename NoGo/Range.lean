module
public import NoGo.Support
@[expose] public section

/-! # Exact finite-range bounds for the physical Hamiltonian

Each row of the Hamiltonian is supported in a ball of radius R+1 and
has operator norm bounded independently of volume. We only sacrifice
inessential constants in the estimates. -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended
open Finset SpinBound
variable {Δ p r R : ℕ} {G : Graph Δ} {A B : Op G} {s t : Finset (Site G)}
variable {l u b w : ℝ}

lemma opZero {a : ℝ} (ha : 0 ≤ a) : OpBound (0 : Op G) a := by
  intro x
  rw [LinearMap.zero_apply,length_zero]
  exact mul_nonneg ha (length_nonneg _)

lemma finite_sum_bound {ι : Type} [Fintype ι] (f : ι → Op G) (s : Finset ι)
    {d : ℕ} (hd : s.card ≤ d) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i, OpBound (f i) a) (hz : ∀ i ∉ s, f i = 0) :
    OpBound (∑ i, f i) ((d:ℝ)*a) := by
  rw [← sum_subset (subset_univ s) (fun i _ hi => hz i hi)]
  refine (OpBound.sum (D:=fun _ => a) (T:=f) (s:=s) (fun i _ => h i)).mono ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) ha

def hRow (C : Couplings G l u b w R) (i j : Site G) :=
  C.K i j • (cre (i,0) * ann (j,0)) + C.K i j • (cre (i,1) * ann (j,1)) +
  ((C.W i j/2:ℝ):ℂ) • (centeredCharge i * centeredCharge j)

def siteH (C : Couplings G l u b w R) (i : Site G) := ∑ j, hRow C i j
def rowNorm (Δ R : ℕ) (u w : ℝ) : ℝ :=
  (ballBound Δ (R+1):ℝ) * (2*|u| + 9*|w|)

lemma rowNorm_nonneg (Δ R : ℕ) (u w : ℝ) : 0 ≤ rowNorm Δ R u w := by
  unfold rowNorm; positivity

lemma sum_H (C : Couplings G l u b w R) : phys C.K C.K C.W = ∑ i, siteH C i := by
  simp only [siteH,hRow,sum_add_distrib,phys]

lemma row_zero (C : Couplings G l u b w R) (i j : Site G) (h : j ∉ ball (R+1) i) :
    hRow C i j = 0 := by
  have hn := mt mem_ball.mpr h
  have hk := C.kzero i j (fun hij => hn ((Near.edge hij).mono (by omega)))
  have hw := C.wzero i j (fun hij => hn (hij.mono (by omega)))
  simp only [hRow,hk,hw,zero_div,Complex.ofReal_zero,zero_smul,add_zero]

lemma centered_local {i : Site G} (hi : i ∈ s) : EvenAt s (centeredCharge i) :=
  (((OddAt.create hi 0).join (OddAt.destroy hi 0)).add
    ((OddAt.create hi 1).join (OddAt.destroy hi 1))).sub .one

lemma siteH_local (C : Couplings G l u b w R) (i : Site G) :
    EvenAt (ball (R+1) i) (siteH C i) := by
  apply EvenAt.sum
  intro j
  by_cases hj : j ∈ ball (R+1) i
  · have hi : i ∈ ball (R+1) i := mem_ball.mpr (Near.refl _ _)
    exact ((((OddAt.create hi 0).join (OddAt.destroy hj 0)).scale _).add
      (((OddAt.create hi 1).join (OddAt.destroy hj 1)).scale _)).add
      (((centered_local hi).mul (centered_local hj)).scale _)
  rw [row_zero C i j hj]
  exact .zero

lemma centered_bound (i : Site G) : OpBound (centeredCharge i) 3 := by
  have h (σ : Spin) : OpBound (number (i,σ)) 1 :=
    unit ((cre_contract _).mul (ann_contract _))
  exact (((h 0).add (h 1)).sub (show OpBound (1:Op G) 1 from fun _ => by simp)).mono
    (by norm_num)

lemma row_bound (C : Couplings G l u b w R) (i j : Site G) :
    OpBound (hRow C i j) (2*|u| + 9*|w|) := by
  have hk (σ : Spin) : OpBound (C.K i j • (cre (i,σ) * ann (j,σ))) |u| :=
    ((unit ((cre_contract _).mul (ann_contract _))).smul _).mono
      (by rw [mul_one]; exact (C.kmax _ _).trans (le_abs_self u))
  have hw := (((centered_bound i).mul (centered_bound j) (by norm_num)).smul ((C.W i j/2:ℝ):ℂ))
  refine (((hk 0).add (hk 1)).add hw).mono ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [width C i j,le_abs_self w,abs_nonneg w]

lemma siteH_bound (C : Couplings G l u b w R) (i : Site G) :
    OpBound (siteH C i) (rowNorm Δ R u w) :=
  finite_sum_bound _ _ (ball_card (R+1) i) (by positivity) (row_bound C i) (row_zero C i)

lemma grow {a d : ℕ} {i j : Site G} (h : Near a i j) :
    ball d j ⊆ ball (a+d) i :=
  fun _ hk => mem_ball.mpr (h.trans (mem_ball.mp hk))

lemma grow_self {a d : ℕ} {i : Site G} (h : d ≤ a) :
    ball d i ⊆ ball a i :=
  fun _ hk => mem_ball.mpr ((mem_ball.mp hk).mono h)

def firstNorm (Δ R r : ℕ) (u w : ℝ) : ℝ :=
  (ballBound Δ (r+(R+1)):ℝ) * (2 * 1 * rowNorm Δ R u w)

lemma firstNorm_nonneg (Δ R r : ℕ) (u w : ℝ) : 0 ≤ firstNorm Δ R r u w := by
  have h := rowNorm_nonneg Δ R u w
  unfold firstNorm; positivity

lemma local_H_first (C : Couplings G l u b w R) (i : Site G) (ha : LocalUnit i r A) :
    EvenAt (ball (r+(R+1)+(R+1)) i) (bracket A (phys C.K C.K C.W)) ∧
    OpBound (bracket A (phys C.K C.K C.W)) (firstNorm Δ R r u w) := by
  have he : bracket A (phys C.K C.K C.W) = ∑ j, bracket A (siteH C j) := by
    rw [sum_H]
    simp only [bracket,Finset.sum_mul,Finset.mul_sum,sum_sub_distrib]
  have hz (j : Site G) (hj : j ∉ ball (r+(R+1)) i) : bracket A (siteH C j) = 0 :=
    sub_eq_zero.mpr (ha.loc.disjoint (siteH_local C j) (mt mem_ball.mpr hj)).eq
  rw [he]
  constructor
  · apply EvenAt.sum
    intro j
    by_cases hj : j ∈ ball (r+(R+1)) i
    · have hi := ha.loc.mono (grow_self (a:=r+(R+1)+(R+1)) (by omega))
      have hk := (siteH_local C j).mono (grow (mem_ball.mp hj))
      exact (hi.mul hk).sub (hk.mul hi)
    rw [hz j hj]
    exact .zero
  · exact finite_sum_bound _ _ (ball_card (r+(R+1)) i)
      (mul_nonneg (by norm_num) (rowNorm_nonneg _ _ _ _))
      (fun j => comm ha.bnd (siteH_bound C j) zero_le_one (rowNorm_nonneg _ _ _ _)) hz

end Hubbard.GraphPair.Reflect.Extended