module
public import NoGo.LocalityDynamics
@[expose] public section
/-! # A finite time grid with a small averaged commutator -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset Hubbard.Ward Hubbard.Ward.Locality
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Translate a Taylor estimate at the origin to all initial times by isometry. -/
lemma grid_cmt_step (H F : Matrix ι ι ℂ) (hH : H.IsHermitian) (t d : ℝ) :
    ‖heis H (t+d) F - heis H t F - d • (Complex.I • Cmt H (heis H t F))‖ =
      ‖heis H d F - F - d • (Complex.I • Cmt H F)‖ := by
  rw [← heis_norm hH t (heis H d F - F - d • (Complex.I • Cmt H F))]
  have hr (X : Matrix ι ι ℂ) : heis H t (d • X) = d • heis H t X := by
    unfold heis
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [heis_sub_op, heis_sub_op, heis_add, hr, heis_smul, heis_cmt,
    heis_of_commute (Commute.refl H)]

lemma grid_cmt_total (H F : Matrix ι ι ℂ) (hH : H.IsHermitian) (hF : ‖F‖ ≤ 1)
    (n : ℕ) (d : ℝ) (hn : 0 < n)
    (herr : ‖heis H d F - F - d • (Complex.I • Cmt H F)‖ ≤ (n:ℝ)⁻¹) :
    |d| * ‖Cmt (∑ j : Fin n, heis H ((j.val:ℝ) * d) F) H‖ ≤ 4 := by
  let f : ℕ → Matrix ι ι ℂ := fun j => heis H (j*d) F
  have hterm (j : ℕ) : ‖(f (j+1) - f j) - d • (Complex.I • Cmt H (f j))‖ ≤ (n:ℝ)⁻¹ := by
    unfold f
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, grid_cmt_step H F hH]
    exact herr
  have hsum : ‖∑ j ∈ range n, ((f (j+1) - f j) - d • (Complex.I • Cmt H (f j)))‖ ≤ 1 := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (s := range n) (fun j _ => hterm j)).trans
    rw [sum_const, card_range, nsmul_eq_mul, mul_inv_cancel₀]
    exact_mod_cast hn.ne'
  have hadd : (∑ j ∈ range n, Cmt H (f j)) = Cmt H (∑ j ∈ range n, f j) := by
    unfold Cmt
    rw [Matrix.mul_sum, Matrix.sum_mul, sum_sub_distrib]
  rw [sum_sub_distrib, sum_range_sub f, ← smul_sum, ← smul_sum, hadd] at hsum
  have hedge : ‖f n - f 0‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    simp only [f, heis_norm hH]
    linarith
  let X := d • (Complex.I • Cmt H (∑ j ∈ range n, f j))
  have hx : ‖X‖ ≤ 4 := by
    apply (norm_le_norm_sub_add X (f n - f 0)).trans
    rw [norm_sub_rev]
    change ‖(f n - f 0) - X‖ ≤ 1 at hsum
    linarith
  dsimp only [X] at hx
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Complex.norm_I, one_mul, Cmt,
    norm_sub_rev] at hx
  change |d| * ‖Cmt (∑ j : Fin n, f j.val) H‖ ≤ 4
  rw [Fin.sum_univ_eq_sum_range f n]
  exact hx

/-- A common grid works on both sides of zero. The number of steps may depend
on the individual matrices. The commutator bound uses only the time radius. -/
theorem grid_cmt (H F : Matrix ι ι ℂ) (hH : H.IsHermitian) (hF : ‖F‖ ≤ 1)
    (T : ℝ) (ht : 0 < T) :
    ∃ n : ℕ, 0 < n ∧ ∀ s : ℝ, |s| = T →
      ‖Cmt (((n:ℝ)⁻¹) • (∑ j : Fin n, heis H ((j.val:ℝ)*(s/n)) F)) H‖ ≤ 4/T := by
  have hd := hasDerivAt_iff_isLittleO_nhds_zero.mp (hasDerivAt_heis H F 0)
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp
    (hd.def (show 0 < T⁻¹ by positivity))
  obtain ⟨n,hn⟩ := exists_nat_gt (T/r)
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have hn₀ : 0 < n := by exact_mod_cast hn'
  refine ⟨n,hn₀,?_⟩
  intro s hs
  have hsmall : dist (s/n) 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_div, hs, abs_of_pos hn', div_lt_iff₀ hn']
    linarith [(div_lt_iff₀ hr).mp hn]
  have hTaylor := hr' hsmall
  simp only [zero_add, heis_zero, Real.norm_eq_abs, abs_div, hs, abs_of_pos hn'] at hTaylor
  have hinv : T⁻¹ * (T / (n:ℝ)) = (n:ℝ)⁻¹ := by field_simp
  rw [hinv] at hTaylor
  have htot := grid_cmt_total H F hH hF n (s/n) hn₀ hTaylor
  rw [abs_div, hs, abs_of_pos hn', div_eq_mul_inv] at htot
  rw [Cmt, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hn'), le_div_iff₀ ht]
  rw [mul_comm _ T, ← mul_assoc]
  exact htot

end Hubbard.GraphPair.Reflect.Extended.Triplet
