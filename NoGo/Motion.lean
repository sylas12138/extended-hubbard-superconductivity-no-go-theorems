module
public import NoGo.Defect
@[expose] public section
/-! # Locality of [T,A] and oriented edge extraction for arbitrary Peierls phases -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended
open Matrix Finset
open scoped ComplexOrder
variable {Δ R : ℕ} {t u b w : ℝ}

section Finite
variable {ι α : Type} [Fintype α]

lemma dup_sum (f : α → Mat ι) : dup (∑ i, f i) = ∑ i, dup (f i) := by
  ext i j
  cases i <;> cases j <;> simp [dup,Matrix.sum_apply]

lemma dup_smul (c : ℂ) (A : Mat ι) : dup (c • A) = c • dup A := by
  ext i j
  cases i <;> cases j <;> simp [dup]

lemma dup_add (A B : Mat ι) : dup (A+B) = dup A + dup B := by
  ext i j
  cases i <;> cases j <;> simp [dup]

lemma dup_one [DecidableEq ι] : dup (1 : Mat ι) = 1 := by
  ext i j
  cases i <;> cases j <;> simp [dup, Matrix.one_apply]

variable {G : Graph Δ}
def kinetic (K : Mat (Site G)) : Mat (Doubling G) := ∑ i, ∑ j, K i j • dblLink i j

def density (W : Matrix (Site G) (Site G) ℝ) : Mat (Doubling G) :=
  ∑ i, ∑ j, (W i j : ℂ) • ((1/2:ℂ) • (dblOcc G i * dblOcc G j))

lemma dup_wT (K : Mat (Site G)) (W : Matrix (Site G) (Site G) ℝ) (e : ℝ) :
    dup (wT K W e) = kinetic K + density W - ((e/2:ℝ):ℂ) • (1 : Mat (Doubling G)) := by
  unfold wT kinetic density dblLink dblOcc
  simp only [← dup_sub,dup_add,dup_sum,dup_smul,dup_one,← dup_mul,smul_smul,Complex.ofReal_mul,Complex.ofReal_inv,
    Complex.ofReal_ofNat, div_eq_mul_inv,one_mul]

lemma diff_split (K : Mat (Site G)) (W : Matrix (Site G) (Site G) ℝ)
    (e : ℝ) (A : Mat (Doubling G)) :
    diff (dup (wT K W e)) A = diff (kinetic K) A + diff (density W) A := by
  simp only [dup_wT,diff,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  abel

lemma diff_density (W : Matrix (Site G) (Site G) ℝ) (A : Mat (Doubling G)) :
    diff (density W) A =
      ∑ i, ∑ j, (W i j : ℂ) • ((1/2:ℂ) • diff (dblOcc G i * dblOcc G j) A) := by
  simp only [density,diff,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    smul_sub,sum_sub_distrib]

lemma dblOcc_comm (i j : Site G) : Commute (dblOcc G i) (dblOcc G j) := by
  by_cases h : i = j
  · rw [h]
  simpa only [dblLink,link_self] using dblOcc_comm_off j j i h h

lemma diff_occ (K : Mat (Site G)) (W : Matrix (Site G) (Site G) ℝ)
    (e : ℝ) (i : Site G) :
    diff (dup (wT K W e)) (dblOcc G i) = diff (kinetic K) (dblOcc G i) := by
  rw [diff_split,diff_density]
  have h (k l : Site G) : diff (dblOcc G k * dblOcc G l) (dblOcc G i) = 0 :=
    sub_eq_zero.mpr ((dblOcc_comm k i).mul_left (dblOcc_comm l i)).eq
  simp only [h,smul_zero,sum_const_zero,add_zero]

lemma diff_link (K : Mat (Site G)) (i j : Site G) :
    diff (kinetic K) (dblLink i j) = (∑ k, K k i • dblLink k j) -
                                      ∑ k, K j k • dblLink i k := by
  simp only [kinetic,diff,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    ← Finset.sum_sub_distrib,← smul_sub,dblLink_bracket]
  simp only [smul_sub,smul_ite,smul_zero,Finset.sum_sub_distrib,Fintype.sum_ite_eq']
  rw [Finset.sum_comm (f:=fun k l => if j = k then K k l • dblLink i l else 0)]
  simp only [Fintype.sum_ite_eq]

/-- Both orientations occur in [N_j,[T,N_i]]. Left multiplication by N_j
    removes exactly the unwanted one, leaving the complex hopping coefficient. -/
lemma isolate (K : Mat (Site G)) (W : Matrix (Site G) (Site G) ℝ)
    (e : ℝ) (i j : Site G) (h : j ≠ i) :
    dblOcc G j * diff (dblOcc G j) (diff (dup (wT K W e)) (dblOcc G i)) =
      K j i • dblLink j i := by
  rw [diff_occ,show dblOcc G i = dblLink i i by rw [dblLink,link_self],diff_link]
  have ha :
      diff (dblOcc G j) (∑ k, K k i • dblLink k i) = K j i • dblLink j i := by
    rw [show dblOcc G j = dblLink j j by rw [dblLink,link_self]]
    simp only [diff, Matrix.mul_sum, Matrix.sum_mul, smul_mul_assoc, mul_smul_comm,
      ← Finset.sum_sub_distrib, ← smul_sub, dblLink_bracket, ite_eq_right h.symm, sub_zero,
      smul_ite, smul_zero, Fintype.sum_ite_eq]
  have hb :
      diff (dblOcc G j) (∑ k, K i k • dblLink i k) = -(K i j • dblLink i j) := by
    rw [show dblOcc G j = dblLink j j by rw [dblLink,link_self]]
    simp only [diff, Matrix.mul_sum, Matrix.sum_mul, smul_mul_assoc, mul_smul_comm,
      ← Finset.sum_sub_distrib, ← smul_sub, dblLink_bracket, ite_eq_right h, zero_sub,
      smul_neg, smul_ite, smul_zero, Finset.sum_neg_distrib, Fintype.sum_ite_eq']
  have hd (X Y Z : Mat (Doubling G)) : diff X (Y-Z) = diff X Y - diff X Z := by
    rw [diff,diff,diff,Matrix.mul_sub,Matrix.sub_mul,sub_sub_sub_comm]
  rw [hd,ha,hb,sub_neg_eq_add,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul]
  have hz : dup (0 : Mat (SpinSet G)) = 0 := by
    ext k l; cases k <;> cases l <;> simp [dup]
  simp only [dblOcc,dblLink,dup_mul,occ_source,occ_target i j h,hz,smul_zero,add_zero]
end Finite


section Sequences
variable {L : ℕ → Graph Δ} {A : Blocks L}

/-- The degree bound turns a sum over a variable adjacency list into a
fixed-length sum of local polynomials. -/
lemma adjacent_sum (i : Profiles L) (f : ∀ n, Site (L n) → Mat (Doubling (L n)))
    (hf : ∀ j : Profiles L, Local L (fun n => f n (j n)))
    (hz : ∀ n j, j ∉ (L n).adj (i n) → f n j = 0) :
    Local L (fun n => ∑ j, f n j) := by
  choose p c hc hp using fun n => padded (i n) _ ((L n).degree (i n))
  have he (n : ℕ) : (∑ j, f n j) = ∑ a, (c n a : ℂ) • f n (p n a) := by
    rw [← hp n]
    exact (sum_subset (subset_univ _) (fun k _ hk => hz n k hk)).symm
  simp only [he]
  apply Local.sum
  intro a
  exact (hf (fun n => p n a)).scale (c:=fun n => (c n a:ℂ)) (M:=1)
    (fun n => by simpa using hc n a)

variable (C : Sequence L t u b w R) (e : ℕ → ℝ)

lemma kinetic_local (ha : Local L A) :
    Local L (fun n => diff (kinetic (C n).K) (A n)) := by
  induction ha with
  | one => simp only [diff,Matrix.mul_one,Matrix.one_mul,sub_self]; exact Local.zero
  | link i j =>
    simp only [E,diff_link]
    apply Local.sub
    · apply adjacent_sum i
      · intro k
        exact (Local.link (L:=L) k j).scale (c:=fun n => (C n).K (k n) (i n)) (M:=u)
          (fun n => (C n).kmax _ _)
      · intro n k hk
        rw [(C n).kzero k (i n) (fun h => hk (((L n).symm _ _).mp h)),zero_smul]
    · apply adjacent_sum j
      · intro k
        exact (Local.link (L:=L) i k).scale (c:=fun n => (C n).K (j n) (k n)) (M:=u)
          (fun n => (C n).kmax _ _)
      · intro n k hk
        rw [(C n).kzero (j n) k hk,zero_smul]
  | @sub A B _ _ h k =>
    have he (n : ℕ) : diff (kinetic (C n).K) (A n - B n) =
        diff (kinetic (C n).K) (A n) - diff (kinetic (C n).K) (B n) := by
      rw [diff,diff,diff,Matrix.mul_sub,Matrix.sub_mul,sub_sub_sub_comm]
    simp only [he]
    exact h.sub k
  | @mul A B ha hb h k =>
    have he (n : ℕ) : diff (kinetic (C n).K) (A n * B n) =
        diff (kinetic (C n).K) (A n) * B n + A n * diff (kinetic (C n).K) (B n) := by
      unfold diff
      noncomm_ring
    simp only [he]
    exact (h.mul hb).add (ha.mul k)
  | scale _ hc h =>
    simp only [diff,Matrix.mul_smul,Matrix.smul_mul,← smul_sub]
    exact h.scale hc

lemma density_local (ha : Local L A) :
    Local L (fun n => diff (density (C n).W) (A n)) := by
  obtain ⟨d,s,hs,hA⟩ := ha.support
  choose p q c hc hp using fun n => paddedW (C n) (hs n)
  have he (n : ℕ) : diff (density (C n).W) (A n) =
      ∑ a, (c n a : ℂ) • ((1/2:ℂ) •
        diff (N (fun n => p n a) n * N (fun n => q n a) n) (A n)) := by
    simp only [diff_density, N_eq]
    apply hp n
    intro k l hk hl
    rw [diff,((hA n k hk).mul_left (hA n l hl)).eq,sub_self,smul_zero]
  simp only [he]
  apply Local.sum
  intro a
  have h := (Local.num (L:=L) (fun n => p n a)).mul (Local.num (fun n => q n a))
  exact (((h.mul ha).sub (ha.mul h)).scale (c:=fun _ => (1/2:ℂ))
    (M:=‖(1/2:ℂ)‖) (fun _ => le_rfl)).scale (c:=fun n => (c n a : ℂ)) (M:=w)
      (fun n => by simpa using hc n a)

lemma Local.motion_local (ha : Local L A) : Local L (motion C e A) := by
  unfold motion T
  simp only [diff_split]
  exact (kinetic_local C ha).add (density_local C ha)

lemma Local.stable (hb : 0 < b) (ha : Local L A) : Stable (H C e) A :=
  fun _ h => comm_bounds C e hb ha ha (ha.motion_local C e) (ha.motion_local C e) h
end Sequences

end Hubbard.GraphPair.Reflect.Extended
