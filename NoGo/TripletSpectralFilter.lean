module
public import NoGo.TripletSpectralResponse
public import NoGo.TripletOddGrid
@[expose] public section

/-!
# Positive finite-time filtering of a distant effect

Average the Heisenberg evolutions on two opposite grids. Ground-state
mass is exact. The odd-frequency estimate controls the signal loss,
and the telescoping derivative estimate bounds the energy commutator.
The construction remains inside finite matrices throughout.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Matrix Finset SpinBound Measurement Hubbard.Ward
open Hubbard.Ward.Locality (heis heis_norm)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {Δ : ℕ} {G : Graph Δ}

namespace TimeFilter

def grid (H F : M G) (n : ℕ) (s : ℝ) : M G :=
  (n:ℝ)⁻¹ • (∑ j : Fin n, heis H ((j.val:ℝ)*(s/n)) F)

def average (H F : M G) (n : ℕ) (T : ℝ) : M G :=
  (2:ℝ)⁻¹ • (grid H F n T + grid H F n (-T))

lemma grid_pos {H F : M G} (hh : H.IsHermitian) (hf : 0 ≤ F) (n : ℕ) (s : ℝ) :
    0 ≤ grid H F n s := by
  unfold grid
  apply smul_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)
  apply sum_nonneg
  intro j _
  unfold heis
  rw [← Locality.star_exp_itH hh,Matrix.star_eq_conjTranspose]
  exact (hf.posSemidef.mul_mul_conjTranspose_same _).nonneg

lemma grid_norm {H F : M G} (hh : H.IsHermitian) (hf : ‖F‖ ≤ 1) {n : ℕ}
    (hn : 0 < n) (s : ℝ) : ‖grid H F n s‖ ≤ 1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [grid,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn'),inv_mul_le_iff₀ hn',mul_one]
  refine (norm_sum_le _ _).trans ?_
  simp only [heis_norm hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_of_le_one_right hn'.le hf

lemma grid_linear (H F : M G) (n : ℕ) (s : ℝ) (x y : State G) :
    dotR y (grid H F n s *ᵥ x) =
      (n:ℝ)⁻¹ * ∑ j : Fin n, dotR y (heis H ((j.val:ℝ)*(s/n)) F *ᵥ x) := by
  let l : M G →ₗ[ℝ] ℝ := Complex.reLm.comp (form y x)
  change l (grid H F n s) = (n:ℝ)⁻¹ * ∑ j : Fin n, l (heis H ((j.val:ℝ)*(s/n)) F)
  rw [grid,map_smul,map_sum,smul_eq_mul]

lemma average_linear (H F : M G) (n : ℕ) (T : ℝ) (x y : State G) :
    dotR y (average H F n T *ᵥ x) =
      (dotR y (grid H F n T *ᵥ x) + dotR y (grid H F n (-T) *ᵥ x))/2 := by
  let l : M G →ₗ[ℝ] ℝ := Complex.reLm.comp (form y x)
  change l (average H F n T) = (l (grid H F n T) + l (grid H F n (-T)))/2
  rw [average,map_smul,map_add,smul_eq_mul,div_eq_inv_mul]

lemma grid_mass {H F : M G} (hh : H.IsHermitian) {x : State G} {E : ℝ}
    (hx : H *ᵥ x = (E:ℂ) • x) {n : ℕ} (hn : 0 < n) (s : ℝ) :
    dotR x (grid H F n s *ᵥ x) = dotR x (F *ᵥ x) := by
  have hn' : 0 < n := hn
  have hv (t : ℝ) : dotR x (heis H t F *ᵥ x) = dotR x (F *ᵥ x) := by
    rw [dotR,evolve_entry F x x hh hx hx t]
    simp [dotR]
  rw [grid_linear]
  simp only [hv,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by positivity) _

lemma average_cmt (H F S : M G) {n : ℕ} (T : ℝ) {δ : ℝ}
    (hT : 0 ≤ T) (h : ∀ t : ℝ, |t| = T → ‖Cmt (grid H F n t) S‖ ≤ δ) :
    ‖Cmt (average H F n T) S‖ ≤ δ := by
  · have he : Cmt (average H F n T) S =
        (2:ℝ)⁻¹ • (Cmt (grid H F n T) S + Cmt (grid H F n (-T)) S) := by
      simp only [Cmt,average,Matrix.smul_mul,Matrix.mul_smul,← smul_sub,Matrix.add_mul,
        Matrix.mul_add]
      congr 1
      abel
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
    refine le_trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (h T (abs_of_nonneg hT)) (h (-T) (by rw [abs_neg,abs_of_nonneg hT]))))
      (by norm_num : 0 ≤ (2:ℝ)⁻¹)) ?_
    linarith

lemma grid_test_cmt {H : M G} (hh : H.IsHermitian) (F S : M G) {n : ℕ}
    (hn : 0 < n) {W δ : ℝ} (hl : ∀ t : ℝ, |t| ≤ W →
    ‖Cmt (heis H t S) F‖ ≤ δ) {s : ℝ} (hs : |s| ≤ W) :
    ‖Cmt (grid H F n s) S‖ ≤ δ := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Cmt,grid,Matrix.smul_mul,Matrix.mul_smul,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hn'),inv_mul_le_iff₀ hn',Finset.sum_mul,Finset.mul_sum,← sum_sub_distrib]
  have hsum : (n:ℝ)*δ = ∑ _ : Fin n, δ := by simp
  rw [hsum]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun j _ => ?_))
  rw [← Cmt,heis_cmt_swap hh]
  apply hl
  rw [abs_neg, abs_mul,abs_div,abs_of_pos hn', abs_of_nonneg (Nat.cast_nonneg _)]
  have hj : (j.val:ℝ) ≤ n := by exact_mod_cast j.isLt.le
  rw [← mul_div_assoc]
  exact le_trans ((div_le_iff₀ hn').mpr (by rw [mul_comm]; gcongr)) hs

lemma average_signal {H S F : M G} {n : ℕ} (hn : 0 < n) {T δ : ℝ} (ht : 0 < T) {x : State G}
    (h : ∀ s : ℝ, |s| ≤ T → dotR (S *ᵥ x) (F *ᵥ x) - δ ≤
    (dotR (S *ᵥ x) (heis H s F *ᵥ x) + dotR (S *ᵥ x) (heis H (-s) F *ᵥ x))/2) :
    dotR (S *ᵥ x) (F *ᵥ x) - δ ≤ dotR (S *ᵥ x) (average H F n T *ᵥ x) := by
  let c := dotR (S *ᵥ x) (F *ᵥ x) - δ
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [average_linear,grid_linear,grid_linear,← mul_add,← sum_add_distrib,le_div_iff₀ (by norm_num),
    le_inv_mul_iff₀ hn']
  have hc : (n:ℝ) * (c * 2) = ∑ _ : Fin n, c * 2 := by simp
  rw [hc]
  apply sum_le_sum
  intro j _
  have hj : (j.val:ℝ) ≤ n := by exact_mod_cast j.isLt.le
  have hv : |(j.val:ℝ) * (T / n)| ≤ T := by
    rw [abs_of_nonneg (by positivity),← mul_div_assoc,div_le_iff₀ hn',mul_comm]
    gcongr
  rw [neg_div,mul_neg]
  exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp (h _ hv)

lemma avg_pos {H F : M G} (hh : H.IsHermitian) (hf : 0 ≤ F) (n : ℕ) (T : ℝ) :
    0 ≤ average H F n T :=
  smul_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹)
    (add_nonneg (grid_pos hh hf _ _) (grid_pos hh hf _ _))

lemma avg_norm {H F : M G} (hh : H.IsHermitian) (hf : ‖F‖ ≤ 1) {n : ℕ}
    (hn : 0 < n) (T : ℝ) : ‖average H F n T‖ ≤ 1 := by
  rw [average,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
  refine le_trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (grid_norm hh hf hn T) (grid_norm hh hf hn (-T)))) (by norm_num)) ?_
  norm_num

end TimeFilter

open TimeFilter

/-- A time average of a positive effect is again a positive contraction.
The time range and the required small-commutator tolerance precede the graph.
Only the finite grid resolution is allowed to depend on the actual volume. -/
theorem spectral_filter_uniform (α ε M₀ : ℝ) (ha : 0 < α) (he : 0 < ε) (hM : 0 ≤ M₀) :
    ∃ W δ : ℝ, 0 < W ∧ 0 < δ ∧ ∀ {Δ : ℕ} {G : Graph Δ} (H S F : Op G) (x : State G),
    overlap x x = 1 → AtBottom H x →
    (∀ u v, dotR u (H v) = dotR v (H u)) → (∀ u v, dotR u (S v) = dotR v (S u)) →
    OpBound S 1 → 0 ≤ LinearMap.toMatrix' F → OpBound F 1 →
    ‖Cmt (LinearMap.toMatrix' H) (LinearMap.toMatrix' S)‖ ≤ M₀ →
    (∀ s : ℝ, |s| ≤ W → ‖Cmt (heis (LinearMap.toMatrix' H) s (LinearMap.toMatrix' S))
      (LinearMap.toMatrix' F)‖ ≤ δ) →
    ∃ Q : Op G, 0 ≤ LinearMap.toMatrix' Q ∧ OpBound Q 1 ∧
      dotR x (Q x) = dotR x (F x) ∧
      OpBound (bracket Q H) (8*ε/α^2) ∧ OpBound (bracket Q S) (8/α^2) ∧
      dotR (S x) (F x) - 1/α ≤ dotR (S x) (Q x) := by
  let T := α^2 / ε
  have ht : 0 < T := by unfold T; positivity
  obtain ⟨W,δ,hw,hd,hr⟩ := response_uniform (1/α) M₀ T (by positivity) hM ht.le
  refine ⟨max W T,min δ (8/α^2),lt_max_of_lt_left hw,lt_min hd (by positivity),?_⟩
  intro Δ G H S F x hx hg hh hs hs1 hf hf1 hm hl
  let A := LinearMap.toMatrix' H
  let B := LinearMap.toMatrix' S
  let D := LinearMap.toMatrix' F
  have haH : A.IsHermitian := herm hh
  have hd1 : ‖D‖ ≤ 1 := (opBound_iff_matrix zero_le_one).mp hf1
  have hb1 : ‖B‖ ≤ 1 := (opBound_iff_matrix zero_le_one).mp hs1
  have hxe : A *ᵥ x = (dotR x (H x) : ℂ) • x := by
    unfold A
    rw [LinearMap.toMatrix'_mulVec]
    exact hg.equation hh hx
  have hresp := hr haH (nonneg_gap haH hg) hx hxe (herm hs) hf.posSemidef.isHermitian
    hb1 hd1 hm (fun t h => (hl t (h.trans (le_max_left _ _))).trans (min_le_left _ _))
  obtain ⟨n,hn,hgrid⟩ := grid_cmt A D haH hd1 T ht
  let Q := TimeFilter.average A D n T
  refine ⟨Q.mulVecLin,?_,?_,?_,?_,?_,?_⟩
  · rw [toMatrix'_mulVecLin]
    exact avg_pos haH hf _ _
  · rw [opBound_iff_matrix zero_le_one,toMatrix'_mulVecLin]
    exact avg_norm haH hd1 hn T
  · rw [mulVecLin_apply,show Q = TimeFilter.average A D n T from rfl,average_linear,
      grid_mass haH hxe hn,grid_mass haH hxe hn]
    unfold D
    rw [LinearMap.toMatrix'_mulVec]
    ring
  · rw [opBound_iff_matrix (by positivity),matrix_bracket,toMatrix'_mulVecLin]
    refine (average_cmt A D A T ht.le (n:=n) hgrid).trans ?_
    unfold T
    field_simp
    linarith
  · rw [opBound_iff_matrix (by positivity),matrix_bracket,toMatrix'_mulVecLin]
    refine average_cmt A D B T ht.le (n:=n) ?_
    intro t h
    exact grid_test_cmt haH D B hn (W:=T)
      (fun t h => (hl t (h.trans (le_max_right _ _))).trans (min_le_right _ _)) h.le
  · have h := average_signal hn ht hresp
    simp only [LinearMap.toMatrix'_mulVec] at h
    exact h

#print axioms spectral_filter_uniform
end Hubbard.GraphPair.Reflect.Extended.Triplet
