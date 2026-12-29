module

public import NoGo.WardGauge

@[expose] public section

/-!
# Hilbert–Schmidt control of shifted plane waves

We only need one orthogonality condition per Fourier shift. Different
shifts may coincide, including the uniform q=0 case. This avoids a
separate perturbation of the Fourier basis or a spectral theorem.
-/

noncomputable section

namespace Hubbard.Ward
open Finset

variable {I E K : Type} [Fintype I] [Fintype E] [Fintype K]

def gram (u v : I → E → ℂ) (e f : E) : ℂ :=
  ∑ i, u i e * star (v i f)

def hs (u : I → E → ℂ) : ℝ := ∑ e, ∑ f, ‖gram u u e f‖ ^ 2

def Orth (u : I → E → ℂ) : Prop :=
  ∀ i j, i ≠ j → ∑ e, u i e * star (u j e) = 0

omit [Fintype E] in
theorem star_gram (u : I → E → ℂ) (e f : E) :
    star (gram u u e f) = gram u u f e := by
  simp only [gram,star_sum,star_mul,star_star]

theorem sqNormC (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem orthog_sum {u : I → E → ℂ} (hu : Orth u) (a : I → ℂ) :
    (∑ e, ‖∑ i, u i e * a i‖ ^ 2) = ∑ i, sqL (u i) * ‖a i‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,sqL,sqNormC,star_sum,
    star_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm,Finset.sum_eq_single i]
  · refine sum_congr rfl fun e _ => ?_
    ring
  · intro j _ h
    have hh := hu j i h
    calc
      _ = (∑ e, u j e * star (u i e)) * (a j * star (a i)) := by
        rw [Finset.sum_mul]
        exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hh,zero_mul]
  · simp

theorem hs_cross {u : I → E → ℂ} (hu : Orth u) (v : I → E → ℂ) :
    (∑ e, ∑ f, ‖gram u v e f‖ ^ 2) = ∑ i, sqL (u i) * sqL (v i) := by
  rw [Finset.sum_comm]
  simp only [gram,orthog_sum hu,norm_star]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,sqL]

theorem CauchyCard (a : K → ℂ) :
    ‖∑ k, a k‖ ^ 2 ≤ (Fintype.card K : ℝ) * ∑ k, ‖a k‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one]
    using sum_mul_sq_le_sq_mul_sq univ (fun _ : K => (1:ℝ)) (fun k => ‖a k‖)

/-- Cauchy–Schwarz over a fixed number of sidebands. -/
theorem sidebands (B : K → E → ℂ) :
    sqL (fun e => ∑ k, B k e) ≤ (Fintype.card K : ℝ) * ∑ k, sqL (B k) := by
  refine (sum_le_sum (s := univ) (fun e _ => CauchyCard fun k => B k e)).trans ?_
  simp only [← Finset.mul_sum]
  rw [Finset.sum_comm]
  exact le_rfl

omit [Fintype E] in
theorem gram_decompose (v : K → I → E → ℂ) (e f : E) :
    gram (fun i a => ∑ k, v k i a) (fun i a => ∑ k, v k i a) e f =
     ∑ k, ∑ l, gram (v k) (v l) e f := by
  simp only [gram,star_sum,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => Finset.sum_comm

theorem hs_sum (v : K → I → E → ℂ) (h : ∀ k, Orth (v k)) :
    hs (fun i a => ∑ k, v k i a) ≤
    (Fintype.card K : ℝ)^2 * ∑ k, ∑ l, ∑ i, sqL (v k i) * sqL (v l i) := by
  let B := fun (w : K × K) (z : E × E) => gram (v w.1) (v w.2) z.1 z.2
  have hs' := sidebands B
  simp only [sqL, B, Fintype.sum_prod_type, Fintype.card_prod,Nat.cast_mul,hs_cross (h _)] at hs'
  simpa only [hs, gram_decompose, sq,sqL] using hs'

theorem sideband_hs {v : K → I → E → ℂ} (h : ∀ k, Orth (v k))
    {b : I → ℝ} (hb : ∀ k i, sqL (v k i) ≤ b i) :
    hs (fun i a => ∑ k, v k i a) ≤ (Fintype.card K : ℝ)^4 * ∑ i, b i ^ 2 := by
  apply (hs_sum v h).trans
  have h' (k l : K) :
      (∑ i, sqL (v k i) * sqL (v l i)) ≤ (∑ i, b i ^ 2) := by
    refine sum_le_sum fun i _ => ?_
    rw [sq]
    have hp (w : K) : 0 ≤ sqL (v w i) := sum_nonneg fun _ _ => sq_nonneg _
    exact mul_le_mul (hb k i) (hb l i) (hp l) ((hp k).trans (hb k i))
  apply le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=univ) fun k _ => sum_le_sum (s:=univ) fun l _ => h' k l) (sq_nonneg _))
  simp only [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem sideband_grad {v : K → E → ℂ} {b : ℝ} (hb : ∀ k, sqL (v k) ≤ b) :
    sqL (fun e => ∑ k, v k e) ≤ (Fintype.card K : ℝ)^2 * b := by
  apply (sidebands v).trans
  apply le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=univ) fun k _ => hb k) (Nat.cast_nonneg _))
  simp only [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

#print axioms sideband_hs

end Hubbard.Ward
