module
public import NoGo.Original.Fock
public import Mathlib.Analysis.Complex.Polynomial.Basic
@[expose] public section
/-! # Tensor rotations and the projective root

We retain *all* 4^p components of the ordered product of spin bilinears.
This gives a slightly larger but manifestly unitary representation. It
avoids choosing Clebsch–Gordan coefficients or a normalization for symmetric
tensor powers. The lowest component has homogeneous degree 2p in the two
entries of the first row. No condition of reality is imposed on its coefficients.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended
open Finset Polynomial
open scoped ComplexConjugate

structure Frame where
  a : ℂ
  b : ℂ
  norm : ‖a‖^2 + ‖b‖^2 = 1

namespace Frame
def entry (S : Frame) (i j : Spin) : ℂ :=
  if i = 0 then (if j = 0 then S.a else S.b)
  else (if j = 0 then -star S.b else star S.a)

lemma norm_eq (S : Frame) : star S.a * S.a + star S.b * S.b = 1 := by
  rw [Complex.star_def,Complex.conj_mul',Complex.conj_mul',
    ← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_add,S.norm,Complex.ofReal_one]

lemma column (S : Frame) (s t : Spin) :
    (∑ i, star (S.entry i s) * S.entry i t) = if s=t then 1 else 0 := by
  have h := S.norm_eq
  rw [Complex.star_def] at h
  fin_cases s <;> fin_cases t <;>
    norm_num [Fin.sum_univ_two,entry] <;> first | ring1 | linear_combination h

lemma row (S : Frame) (s t : Spin) :
    (∑ i, S.entry s i * star (S.entry t i)) = if s=t then 1 else 0 := by
  have h := S.norm_eq
  rw [Complex.star_def] at h
  fin_cases s <;> fin_cases t <;>
    norm_num [Fin.sum_univ_two,entry] <;> first | ring1 | linear_combination h

end Frame

abbrev Index := Spin × Spin
abbrev Indices (p : ℕ) := Fin p → Index

def component (S : Frame) (i j : Index) : ℂ :=
  star (S.entry i.1 j.1) * S.entry i.2 j.2

variable {p : ℕ}

def coeff (S : Frame) (i j : Indices p) := ∏ a, component S (i a) (j a)

def lowest (p : ℕ) : Indices p := fun _ => (1,0)

def turn (S : Frame) (v : Indices p → ℂ) (i : Indices p) := ∑ j, coeff S i j * v j

lemma component_unit (S : Frame) (j k : Index) :
    (∑ i, star (component S i j) * component S i k) = if j=k then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  have h : (∑ i, ∑ l, star (component S (i,l) j) * component S (i,l) k) =
      (∑ i, star (S.entry i k.1) * S.entry i j.1) *
      (∑ l, star (S.entry l j.2) * S.entry l k.2) := by
    rw [Finset.sum_mul]
    refine sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine sum_congr rfl (fun l _ => ?_)
    simp only [component,star_mul,star_star]
    ring
  rw [h,S.column,S.column]
  by_cases h1 : k.1 = j.1 <;> by_cases h2 : j.2 = k.2 <;> simp [h1,h2,Prod.ext_iff,eq_comm (a:=j.1)]

lemma coeff_unit (S : Frame) (j k : Indices p) :
    (∑ i, star (coeff S i j) * coeff S i k) = if j=k then 1 else 0 := by
  have h := Fintype.prod_sum (κ:=fun _ : Fin p => Index)
    (fun a i => star (component S i (j a)) * component S i (k a))
  simp only [component_unit,prod_mul_distrib] at h
  simp only [coeff,star_prod,← h]
  by_cases hj : j = k
  · simp [hj]
  rw [ite_eq_right hj]
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hj
  exact prod_eq_zero (mem_univ a) (ite_eq_right ha)

lemma turn_square (S : Frame) (v : Indices p → ℂ) :
    (∑ i, star (turn S v i) * turn S v i) = ∑ i, star (v i) * v i := by
  simp only [turn,star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  rw [sum_comm]
  have h (k : Indices p) :
      (∑ i, star (v k) * star (coeff S i k) * (coeff S i j * v j)) =
      star (v k) * (if k=j then 1 else 0) * v j := by
    rw [← coeff_unit S k j,Finset.mul_sum,Finset.sum_mul]
    exact sum_congr rfl (fun i _ => by ring)
  simp only [h,mul_ite,ite_mul,mul_zero,zero_mul,mul_one,Fintype.sum_ite_eq']

theorem turn_norm (S : Frame) (v : Indices p → ℂ) :
    (∑ i, ‖turn S v i‖^2) = ∑ i, ‖v i‖^2 := by
  apply Complex.ofReal_injective
  simpa only [Complex.star_def,Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow] using
    turn_square S v

section Root

/-- Holomorphic quadratic coefficients at the lowest component.
No complex conjugates of the two projective variables appear here. -/
def quad {R : Type} [CommRing R] (a b : R) (j : Index) : R :=
  (if j.1 = 0 then -b else a) * (if j.2 = 0 then a else b)

lemma component_low (S : Frame) (j : Index) :
    component S (1,0) j = quad S.a S.b j := by
  rcases j with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [component,Frame.entry,quad]

def form (v : Indices p → ℂ) (a b : ℂ) :=
  ∑ j, (∏ l, quad a b (j l)) * v j

lemma form_eq (S : Frame) (v : Indices p → ℂ) :
    turn S v (lowest p) = form v S.a S.b := by
  simp only [form,turn,coeff,lowest,component_low]

lemma quad_scale (d a b : ℂ) (i : Index) :
    quad (d*a) (d*b) i = d^2 * quad a b i := by
  unfold quad
  split_ifs <;> ring

lemma form_scale (v : Indices p → ℂ) (d a b : ℂ) :
    form v (d*a) (d*b) = (d^2)^p * form v a b := by
  simp only [form,quad_scale,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    Finset.mul_sum,mul_assoc]

lemma continuous_form (v : Indices p → ℂ) : Continuous (fun a => form v a 1) := by
  unfold form
  refine continuous_finsetSum _ (fun j _ => Continuous.mul ?_ continuous_const)
  refine continuous_finsetProd _ (fun l _ => ?_)
  unfold quad
  split_ifs <;> fun_prop

def chart (v : Indices p → ℂ) : ℂ[X] :=
  ∑ j, (∏ l, quad 1 X (j l)) * C (v j)

lemma chart_eval (v : Indices p → ℂ) (z : ℂ) :
    (chart v).eval z = form v 1 z := by
  have h (i : Index) : (quad (1:ℂ[X]) X i).eval z = quad 1 z i := by
    unfold quad
    split_ifs <;> simp
  simp only [chart,form,eval_finsetSum,eval_mul,eval_prod,h,eval_C]

theorem root_raw (hp : 0 < p) (v : Indices p → ℂ) :
    ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ form v a b = 0 := by
  by_cases hd : (chart v).degree = 0
  · have hc (z : ℂ) : form v 1 z = form v 1 0 := by
      rw [← chart_eval,← chart_eval,eq_C_of_degree_eq_zero hd,eval_C,eval_C]
    have he : (fun a => form v a 1) = (fun a => (a^2)^p * form v 1 0) := by
      apply Continuous.ext_on (dense_compl_singleton (0:ℂ)) (continuous_form v)
        (by fun_prop)
      intro a ha
      change a ≠ 0 at ha
      have h := form_scale v a 1 a⁻¹
      rw [mul_one,mul_inv_cancel₀ ha,hc] at h
      exact h
    refine ⟨0,1,Or.inr one_ne_zero,?_⟩
    simpa only [zero_pow (show 2 ≠ 0 by decide),zero_pow hp.ne',zero_mul] using congrFun he 0
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (chart v) hd
  exact ⟨1,z,Or.inl one_ne_zero,(chart_eval v z).symm.trans hz⟩

theorem normalize_frame {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ d : ℂ, ‖d*a‖^2 + ‖d*b‖^2 = 1 := by
  let n := ‖a‖^2 + ‖b‖^2
  have hn : 0 < n := by
    unfold n
    rcases h with ha|hb <;> positivity
  refine ⟨((Real.sqrt n:ℝ):ℂ)⁻¹,?_⟩
  rw [norm_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,mul_pow,← mul_add,inv_pow,Real.sq_sqrt hn.le]
  exact inv_mul_cancel₀ hn.ne'

/-- Every complex expectation tensor of positive degree has a spin rotation
at which the lowest component vanishes exactly. -/
theorem tensor_root (hp : 0 < p) (v : Indices p → ℂ) :
    ∃ S : Frame, turn S v (lowest p) = 0 := by
  obtain ⟨a,b,h,hz⟩ := root_raw hp v
  obtain ⟨d,hd⟩ := normalize_frame h
  refine ⟨⟨d*a,d*b,hd⟩,?_⟩
  rw [form_eq]
  exact (form_scale v d a b).trans (by rw [hz,mul_zero])

end Root
end Hubbard.GraphPair.Reflect.Extended
