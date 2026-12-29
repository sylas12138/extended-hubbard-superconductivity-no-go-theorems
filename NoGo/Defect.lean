module
public import NoGo.Geometry
public import NoGo.Reflection
@[expose] public section

/-! # Uniform decomposition of the defect for general finite-range W

For each fixed pair of local polynomials, the number of summands needed to
describe the interaction part of [ℒ,(M ↦ A M B†)] is independent of the volume.
This fact is used twice, first for boundedness and then for passing to the
limit in its matrix element. -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended
open Matrix Filter Finset
open scoped Topology ComplexOrder
variable {Δ R : ℕ} {t u b w : ℝ}

section Finite
variable {G : Graph Δ}
def pairBudget (Δ R d : ℕ) : ℕ := d * (d * ballBound Δ R) + (d * ballBound Δ R) * d

lemma width (C : Couplings G t u b w R) (i j : Site G) : |C.W i j| ≤ w :=
  (single_le_sum (f:=fun k => |C.W i k|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
    (C.wrow i)

theorem paddedW (C : Couplings G t u b w R) {s : Finset (Site G)} {d : ℕ} (hs : s.card ≤ d) :
    ∃ (i j : Fin (pairBudget Δ R d) → Site G) (c : Fin (pairBudget Δ R d) → ℝ),
      (∀ a, |c a| ≤ w) ∧
      ∀ (f : Site G → Site G → Mat (Doubling G)),
        (∀ i j, i ∉ s → j ∉ s → f i j = 0) →
        (∑ i, ∑ j, (C.W i j : ℂ) • f i j) = ∑ a, (c a : ℂ) • f (i a) (j a) := by
  let z : Site G := ⟨0,G.pos⟩
  obtain ⟨p,c,hc,hp⟩ := padded (z,z) (touching R s) (touching_card R hs)
  refine ⟨fun a => (p a).1,fun a => (p a).2,fun a => c a * C.W (p a).1 (p a).2,
    fun a => ?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc a)).trans (width C _ _)
  intro f hf
  let g := fun a : Site G × Site G => (C.W a.1 a.2 : ℂ) • f a.1 a.2
  have h : (∑ a, g a) = ∑ a ∈ touching R s, g a := by
    symm
    refine sum_subset (subset_univ _) ?_
    rintro ⟨i,j⟩ _ h
    dsimp only [g]
    by_cases hN : Near R i j
    · have hn := mt (touching_mem (s:=s) hN) h
      rw [hf i j (not_or.mp hn).1 (not_or.mp hn).2,smul_zero]
    · rw [C.wzero i j hN,Complex.ofReal_zero,zero_smul]
  rw [← Fintype.sum_prod_type' (f:=fun i j => (C.W i j : ℂ) • f i j)]
  change (∑ a, g a) = _
  rw [h,hp]
  simp only [g,smul_smul,Complex.ofReal_mul]
  rfl

variable {ι α : Type} [Fintype ι] [Fintype α]

def diff (T A : Mat ι) := T * A - A * T

def crossTerm (A B X M N : Mat ι) :=
  M * A * X * (N * B)ᴴ - A * M * X * (B * N)ᴴ

lemma factor_defect (T : Mat ι) (N : α → Mat ι) (W : Matrix α α ℝ)
    (ht : T.IsHermitian) (A B X : Mat ι) :
    wgen T N W (A * X * Bᴴ) - A * wgen T N W X * Bᴴ =
    diff T A * X * Bᴴ + A * X * (diff T B)ᴴ -
      ∑ i, ∑ j, (W i j : ℂ) • crossTerm A B X (N i) (N j) := by
  simp only [wgen_apply,diff,crossTerm,conjTranspose_sub,conjTranspose_mul,ht.eq,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sum,
    Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul,smul_sub,sum_sub_distrib,Matrix.mul_assoc]
  abel

lemma crossTerm_zero {A B M N : Mat ι} (X : Mat ι)
    (h : Commute M A) (h' : Commute N B) : crossTerm A B X M N = 0 := by
  rw [crossTerm,h.eq,h'.eq,sub_self]
end Finite


abbrev Sequence (L : ℕ → Graph Δ) (t u b w : ℝ) (R : ℕ) :=
  ∀ n, Couplings (L n) t u b w R

variable {L : ℕ → Graph Δ}
variable (C : Sequence L t u b w R) (e : ℕ → ℝ)

def T : Blocks L := fun n => dup (wT (C n).K (C n).W (e n))
def H : Generators L := fun n => wgen (T C e n) (dblOcc (L n)) (C n).W

lemma T_herm (hb : 0 < b) (n : ℕ) : (T C e n).IsHermitian :=
  dup_hermitian (wT_hermitian (C n).kHerm (psd_of_gap hb.le (C n).wGap).isHermitian _)

def motion (A : Blocks L) : Blocks L := fun n => diff (T C e n) (A n)

def interaction (A B X : Blocks L) : Blocks L := fun n =>
  ∑ i, ∑ j, ((C n).W i j : ℂ) • crossTerm (A n) (B n) (X n)
    (dblOcc (L n) i) (dblOcc (L n) j)

theorem defect_eq (hb : 0 < b) (A B X : Blocks L) (n : ℕ) :
    H C e n (A n * X n * (B n)ᴴ) - A n * H C e n (X n) * (B n)ᴴ =
    motion C e A n * X n * (B n)ᴴ + A n * X n * (motion C e B n)ᴴ -
      interaction C A B X n :=
  factor_defect _ _ _ (T_herm C e hb n) _ _ _

variable {A B X Y : Blocks L}

theorem decomp (ha : Local L A) (hb : Local L B) :
    ∃ (d : ℕ) (i j : Fin d → Profiles L) (c : Fin d → ℕ → ℝ),
      (∀ a n, |c a n| ≤ w) ∧ ∀ X n, interaction C A B X n =
        ∑ a, (c a n : ℂ) • crossTerm (A n) (B n) (X n) (N (i a) n) (N (j a) n) := by
  obtain ⟨d,s,hs,hA⟩ := ha.support
  obtain ⟨d',s',hs',hB⟩ := hb.support
  have h (n : ℕ) : (s n ∪ s' n).card ≤ d+d' :=
    (card_union_le _ _).trans (Nat.add_le_add (hs n) (hs' n))
  choose i j c hc hp using fun n => paddedW (C n) (h n)
  refine ⟨_, fun a n => i n a,fun a n => j n a,fun a n => c n a,
    fun a n => hc n a,?_⟩
  intro X n
  simp only [interaction,N_eq]
  apply hp n
  intro k l hk hl
  exact crossTerm_zero _ (hA n k (fun h' => hk (mem_union_left _ h')))
    (hB n l (fun h' => hl (mem_union_right _ h')))

lemma interaction_bounded (ha : Local L A) (hb : Local L B) (hz : Bounded X) :
    Bounded (interaction C A B X) := by
  obtain ⟨d,i,j,c,hc,hp⟩ := decomp C ha hb
  change Bounded (fun n => interaction C A B X n)
  simp only [hp]
  apply Bounded.sum
  intro a
  apply Bounded.scale (r:=c a) (M:=w) _ (hc a)
  have hi := (Local.num (i a)).acts
  have hj := (Local.num (j a)).acts
  exact ((hi.mul ha.acts).sand (hj.mul hb.acts) hz).sub
    ((ha.acts.mul hi).sand (hb.acts.mul hj) hz)

lemma comm_bounds (hb : 0 < b) (ha : Local L A) (hb' : Local L B)
    (hma : Local L (motion C e A)) (hmb : Local L (motion C e B)) (hz : Bounded X) :
    Bounded (fun n => H C e n (A n * X n * (B n)ᴴ) -
      A n * H C e n (X n) * (B n)ᴴ) := by
  simp only [defect_eq C e hb A B X]
  exact ((hma.acts.sand hb'.acts hz).add (ha.acts.sand hmb.acts hz)).sub
    (interaction_bounded C ha hb' hz)


lemma variable_coeff_zero {f c : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (hc : ∀ n, |c n| ≤ w) : Tendsto (fun n => c n * f n) atTop (𝓝 0) := by
  have ha := hf.abs.const_mul w
  rw [abs_zero,mul_zero] at ha
  have hn := ha.neg
  rw [neg_zero] at hn
  have h (n : ℕ) : |c n * f n| ≤ w * |f n| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hc n) (abs_nonneg _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hn ha
    (fun n => (abs_le.mp (h n)).1) (fun n => (abs_le.mp (h n)).2)

lemma interaction_test (hx : Approx (H C e) X) (hy : Approx (H C e) Y)
    (ha : Local L A) (hb : Local L B)
    (hl : ∀ i : Profiles L, Null X Y (fun n => N i n * A n))
    (hr : ∀ i : Profiles L, Null X Y (fun n => A n * N i n)) :
    Tendsto (fun n => ip (X n) (interaction C A B Y n)) atTop (𝓝 0) := by
  obtain ⟨d,i,j,c,hc,hp⟩ := decomp C ha hb
  simp only [hp,ip_sum,ip_smul,crossTerm,ip_sub_right]
  have aux (a : Fin d) := variable_coeff_zero (w:=w)
    (f:=fun n => tau (X n) (Y n) (N (i a) n * A n) (N (j a) n * B n) -
        tau (X n) (Y n) (A n * N (i a) n) (B n * N (j a) n))
    (by
      have h₁ := (hl (i a)).test hx hy ((Local.num (j a)).acts.mul hb.acts)
      have h₂ := (hr (i a)).test hx hy (hb.acts.mul (Local.num (j a)).acts)
      simpa only [sub_zero] using h₁.sub h₂)
    (hc a)
  simpa only [sum_const_zero,tau] using
    tendsto_finsetSum (a:=fun _ : Fin d => (0:ℝ)) univ (fun a _ => aux a)

end Hubbard.GraphPair.Reflect.Extended
