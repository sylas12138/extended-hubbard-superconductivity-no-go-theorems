module
public import NoGo.TripletSelection
@[expose] public section
/-! # From a coherent first power to a coherent square with an explicit error -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound Measurement
open scoped ComplexOrder
variable {Δ : ℕ} {G : Graph Δ} {ι : Type} [Fintype ι]

def pairMean (A : ι → Op G) : Op G :=
  (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) • ∑ i, A i

theorem pairMean_bound (A : ι → Op G) (h : ∀ i, OpBound (A i) 1) :
    OpBound (pairMean A) 1 := by
  have ht := OpBound.sum (s:=univ) (T:=A) (D:=fun _ => 1) (fun i _ => h i)
  refine (ht.smul _).mono ?_
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity :
    0 ≤ (Fintype.card ι : ℝ)⁻¹), sum_const, card_univ, nsmul_eq_mul,mul_one]
  exact inv_mul_le_one_of_le₀ le_rfl (by positivity)

lemma mean_comm_identity (A : ι → Op G)
    (hc : ∀ i j, i ≠ j → Commute (A i) (dag (A j))) :
    bracket (∑ i, A i) (dag (∑ i, A i)) = ∑ i, bracket (A i) (dag (A i)) := by
  classical
  rw [dag_sum,bracket,sum_mul,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,sum_mul,← sum_sub_distrib,sum_eq_single i]
  · rfl
  · intro j _ hj
    exact sub_eq_zero.mpr (hc i j (Ne.symm hj)).eq
  · simp

theorem pairMean_comm [Nonempty ι] (A : ι → Op G) (h : ∀ i, OpBound (A i) 1)
    (hc : ∀ i j, i ≠ j → Commute (A i) (dag (A j))) :
    OpBound (bracket (pairMean A) (dag (pairMean A))) (2 / Fintype.card ι) := by
  let c : ℂ := ((Fintype.card ι:ℝ)⁻¹:ℝ)
  have he : star c = c := by simp [c]
  have ht := OpBound.sum (s:=univ) (T:=fun i => bracket (A i) (dag (A i)))
    (D:=fun _ => 2*1*1) (fun i _ => comm (h i) (dag_bound (h i) zero_le_one)
      zero_le_one zero_le_one)
  rw [← mean_comm_identity A hc] at ht
  change OpBound (bracket (c • ∑ i, A i) (dag (c • ∑ i, A i))) _
  rw [dag_smul,he,bracket,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    mul_smul_comm]
  have hh := (ht.smul c).smul c
  simp only [bracket,smul_sub] at hh
  refine hh.mono ?_
  have hpos : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by field_simp)

lemma square_survives (A : Op G) (x : State G) (hx : overlap x x = 1)
    (ha : OpBound A 1) {δ : ℝ} (hd : 0 ≤ δ) (hc : OpBound (bracket A (dag A)) δ) :
    dotR (A x) (A x) ^ 2 - δ ≤ dotR (A (A x)) (A (A x)) := by
  let v := A x
  have h1 : dotR v v ≤ stateLength (dag A v) := by
    have ht := dot_le_length x (dag A v)
    rw [length_one hx,one_mul] at ht
    change dotR (A x) v ≤ _
    rw [dotR, dag_ov]
    exact ht
  have h2 := pow_le_pow_left₀ (dot_nonneg _) h1 2
  rw [length_sq] at h2
  have hv : stateLength v ≤ 1 := by simpa [length_one hx] using ha x
  have h3 : dotR v (bracket A (dag A) v) ≤ δ :=
    (dot_le_length _ _).trans ((mul_le_of_le_one_left (length_nonneg _) hv).trans
      ((hc v).trans (mul_le_of_le_one_right hd hv)))
  have h4 : dotR v (A (dag A v)) = dotR (dag A v) (dag A v) := by
    rw [dotR,dotR,dag_ov (dag A),dag_dag]
  have h5 : dotR v (dag A (A v)) = dotR (A v) (A v) := by
    rw [dotR,dotR,← dag_ov A v (A v)]
  rw [bracket,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,dr_sub,h4,h5] at h3
  change dotR v v ^ 2 - δ ≤ dotR (A v) (A v)
  linarith only [h2,h3]

theorem mean_square_survives [Nonempty ι] (A : ι → Op G) (h : ∀ i, OpBound (A i) 1)
    (hc : ∀ i j, i ≠ j → Commute (A i) (dag (A j))) (x : State G) (hx : overlap x x = 1) :
    dotR (pairMean A x) (pairMean A x) ^ 2 - 2 / Fintype.card ι ≤
      dotR (pairMean A (pairMean A x)) (pairMean A (pairMean A x)) :=
  square_survives _ x hx (pairMean_bound A h) (by positivity) (pairMean_comm A h hc)

lemma square_difference (A B : Op G) (ha : OpBound A 1) (hb : OpBound B 1)
    (hc : Commute A B) (x : State G) :
    stateLength (A (A x) - B (B x)) ≤ 2 * stateLength (A x - B x) := by
  have he : (A+B) (A x - B x) = A (A x) - B (B x) := by
    have h : A (B x) = B (A x) := LinearMap.congr_fun hc.eq x
    rw [LinearMap.add_apply,map_sub,map_sub,h]
    abel
  simpa only [he, one_add_one_eq_two] using (ha.add hb) (A x - B x)
#print axioms pairMean_comm
#print axioms mean_square_survives
#print axioms square_difference
end Hubbard.GraphPair.Reflect.Extended.Triplet
