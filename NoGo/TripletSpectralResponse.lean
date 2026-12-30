module
public import NoGo.TripletSpectral
public import NoGo.TripletOdd
@[expose] public section

/-!
# The even real response from small real-time commutators

The coefficients are signed, with total variation at most one. The two
time directions cancel the imaginary part of each spectral coefficient.
Only nonnegative excitation energies are used in the odd approximation.
No spectral gap is required and zero-frequency terms are allowed.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Matrix Finset SpinBound Measurement Hubbard.Ward
open Hubbard.Ward.Locality (heis heis_norm)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {Δ : ℕ} {G : Graph Δ}

namespace TimeFilter

def element {H : M G} (hh : H.IsHermitian) (x : State G) (S F : M G) (i : IndexF G) : ℂ :=
  star (overlap (vec hh i) (S *ᵥ x)) * overlap (vec hh i) (F *ᵥ x)

theorem spectral_amplitude {H : M G} (hh : H.IsHermitian) (S F : M G)
    (x : State G) {E : ℝ} (hx : H *ᵥ x = (E:ℂ) • x) (t : ℝ) :
    overlap (S *ᵥ x) (heis H t F *ᵥ x) =
      ∑ i, element hh x S F i *
        Complex.exp (((t*(hh.eigenvalues i-E) : ℝ) : ℂ) * Complex.I) := by
  rw [parseval hh]
  refine sum_congr rfl (fun i _ => ?_)
  rw [evolve_entry F x _ hh hx (vec_eigen hh i) t,element]
  ring

theorem absolute_mass {H : M G} (hh : H.IsHermitian) {S F : M G}
    {x : State G} (hx : overlap x x = 1) (hs : ‖S‖ ≤ 1) (hf : ‖F‖ ≤ 1) :
    ∑ i, |(element hh x S F i).re| ≤ 1 := by
  refine le_trans (sum_le_sum (s:=univ) fun i _ => Complex.abs_re_le_norm _) ?_
  simp only [element,norm_mul,norm_star]
  have hc := coeff_cs hh (S *ᵥ x) (F *ᵥ x)
  exact hc.trans ((mul_le_of_le_one_right (length_nonneg _)
    ((mat_vec_bound hx).trans hf)).trans ((mat_vec_bound hx).trans hs))

theorem absolute_first {H : M G} (hh : H.IsHermitian) {S F : M G}
    {x : State G} (hx : overlap x x = 1) {E : ℝ} (he : H *ᵥ x = (E:ℂ) • x)
    (hf : ‖F‖ ≤ 1) : ∑ i, |(element hh x S F i).re| * (hh.eigenvalues i - E) ≤
      ‖Cmt H S‖ := by
  have hc := coeff_cs hh (Cmt H S *ᵥ x) (F *ᵥ x)
  refine le_trans ?_ (hc.trans (mul_le_of_le_one_right (length_nonneg _)
    ((mat_vec_bound hx).trans hf) |>.trans (mat_vec_bound hx)))
  refine sum_le_sum (fun i _ => ?_)
  rw [cmt_abs hh S x he]
  refine le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)) ?_
  refine le_trans (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (abs_nonneg _)) ?_
  rw [element,norm_mul,norm_star]
  exact le_of_eq (by ring)

theorem sine_sum {H : M G} (hh : H.IsHermitian) (S F : M G)
    (x : State G) {E : ℝ} (hx : H *ᵥ x = (E:ℂ) • x) (t : ℝ) :
    ∑ i, (element hh x S F i).re * Real.sin (t * (hh.eigenvalues i-E)) =
     ((overlap (S *ᵥ x) (heis H t F *ᵥ x)).im -
      (overlap (S *ᵥ x) (heis H (-t) F *ᵥ x)).im)/2 := by
  rw [spectral_amplitude hh S F x hx t, spectral_amplitude hh S F x hx (-t),
    Complex.im_sum,Complex.im_sum,← sum_sub_distrib,Finset.sum_div]
  refine sum_congr rfl (fun i _ => ?_)
  simp only [Complex.mul_im,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im, mul_zero,mul_one,add_zero,
    sub_zero,Real.exp_zero,one_mul,neg_mul,Real.sin_neg,Real.cos_neg]
  ring

theorem cosine_sum {H : M G} (hh : H.IsHermitian) (S F : M G)
    (x : State G) {E : ℝ} (hx : H *ᵥ x = (E:ℂ) • x) (t : ℝ) :
    ∑ i, (element hh x S F i).re * (1 - Real.cos (t * (hh.eigenvalues i-E))) =
    dotR (S *ᵥ x) (F *ᵥ x) -
     (dotR (S *ᵥ x) (heis H t F *ᵥ x) + dotR (S *ᵥ x) (heis H (-t) F *ᵥ x))/2 := by
  unfold dotR
  rw [spectral_amplitude hh S F x hx t, spectral_amplitude hh S F x hx (-t),parseval hh,
    Complex.re_sum,Complex.re_sum,Complex.re_sum,← sum_add_distrib,Finset.sum_div,
    ← sum_sub_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  unfold element
  simp only [Complex.mul_re,Complex.exp_re,Complex.exp_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,add_zero,
    sub_zero,Real.exp_zero,one_mul,neg_mul,Real.sin_neg,Real.cos_neg]
  ring

theorem response_uniform (δ M₀ T : ℝ) (hδ : 0 < δ) (hM : 0 ≤ M₀) (hT : 0 ≤ T) :
    ∃ W ε : ℝ, 0 < W ∧ 0 < ε ∧ ∀ {Δ : ℕ} {G : Graph Δ} {H S F : M G} {x : State G}
      {E : ℝ} (hh : H.IsHermitian), (∀ i, 0 ≤ hh.eigenvalues i - E) →
      overlap x x = 1 → H *ᵥ x = (E:ℂ) • x → S.IsHermitian → F.IsHermitian →
      ‖S‖ ≤ 1 → ‖F‖ ≤ 1 → ‖Cmt H S‖ ≤ M₀ →
      (∀ t : ℝ, |t| ≤ W → ‖Cmt (heis H t S) F‖ ≤ ε) →
      ∀ s : ℝ, |s| ≤ T → dotR (S *ᵥ x) (F *ᵥ x) - δ ≤
      (dotR (S *ᵥ x) (heis H s F *ᵥ x) + dotR (S *ᵥ x) (heis H (-s) F *ᵥ x))/2 := by
  obtain ⟨W,ε,hw,he,ho⟩ := odd_filter_uniform δ M₀ T hδ hM hT
  refine ⟨W,ε,hw,he,?_⟩
  intro Δ G H S F x E hh hω hx hxe hs hf hs1 hf1 hm hl
  have hi (t : ℝ) (ht : |t| ≤ W) :
      |(overlap (S *ᵥ x) (heis H t F *ᵥ x)).im| ≤ ε := by
    refine (mat_cmt_im hs (heis_herm hh hf _) hx).trans ?_
    rw [show ‖Cmt S (heis H t F)‖ = ‖Cmt (heis H t F) S‖ from norm_sub_rev _ _,
      heis_cmt_swap hh]
    exact hl (-t) (by simpa using ht)
  specialize ho (fun i => hh.eigenvalues i - E) (fun i => (element hh x S F i).re) hω
    (absolute_mass hh hx hs1 hf1) ((absolute_first hh hx hxe hf1).trans hm)
  have ht' (t : ℝ) (ht : |t| ≤ W) :
      |∑ i, (element hh x S F i).re * Real.sin (t * (hh.eigenvalues i-E))| ≤ ε := by
    rw [sine_sum hh S F x hxe]
    obtain ⟨a,b⟩ := abs_le.mp (hi t ht)
    obtain ⟨c,d⟩ := abs_le.mp (hi (-t) (by simpa using ht))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  intro s hst
  have h := ho ht' s hst
  rw [cosine_sum hh S F x hxe] at h
  linarith only [(abs_le.mp h).2]

#print axioms response_uniform
end TimeFilter
end Hubbard.GraphPair.Reflect.Extended.Triplet
