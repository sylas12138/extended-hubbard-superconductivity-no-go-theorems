module

public import NoGo.WardAlgebra
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Non-Abelian family cancellation and gradient shifts (PR 104, §5)

The response is a complex bilinear form. Its real diagonal R(h,conj h)
is only bounded from above. None of the estimates uses positivity of R.
-/

noncomputable section

namespace Hubbard.Ward

structure Links (V E : Type) where
  tail : E → V
  head : E → V

abbrev Form (E : Type) := (E → ℂ) →ₗ[ℂ] (E → ℂ) →ₗ[ℂ] ℂ
variable {V E I : Type}

def diagR (R : Form E) (h : E → ℂ) : ℝ := (R h (star h)).re

def sqL [Fintype E] (h : E → ℂ) : ℝ := ∑ e, ‖h e‖ ^ 2

def Capped (f : V → ℂ) (a : ℝ) : Prop := ∀ v, ‖f v‖ ≤ a

namespace Links
variable (G : Links V E)

def d (f : V → ℂ) : E → ℂ := fun e => f (G.head e) - f (G.tail e)
def av (f : V → ℂ) : E → ℂ := fun e => (f (G.tail e) + f (G.head e))/2
def wedge (f g : V → ℂ) : E → ℂ :=
  fun e => (f (G.tail e)*g (G.head e) - g (G.tail e)*f (G.head e))/2

theorem d_star (f : V → ℂ) : G.d (star f) = star (G.d f) := by
  funext e
  simp [d]

theorem wedge_rev (f g : V → ℂ) : G.wedge g f = -G.wedge f g := by
  funext e
  simp only [wedge, Pi.neg_apply]
  ring

theorem wedge_star (f g : V → ℂ) : G.wedge (star f) (star g) = star (G.wedge f g) := by
  funext e
  simp [wedge]

theorem shift (f g : V → ℂ) :
    G.wedge f g + G.d (fun v => f v * g v / 2) = G.av f * G.d g := by
  funext e
  simp only [wedge, d, av, Pi.add_apply, Pi.mul_apply]
  ring

theorem cap_av {f : V → ℂ} {a : ℝ} (h : Capped f a) : Capped (G.av f) a := by
  intro e
  rw [av, norm_div, Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  exact (norm_add_le _ _).trans (by linarith only [h (G.tail e), h (G.head e)])

variable [Fintype E]

structure Response (R : Form E) (C : ℝ) : Prop where
  posC : 0 ≤ C
  upper : ∀ h, diagR R h ≤ C * sqL h
  gaugeL : ∀ f h, R (G.d f) h = 0
  gaugeR : ∀ f h, R h (G.d f) = 0

variable {G} {R : Form E} {C : ℝ}
theorem Response.translate (hr : G.Response R C) (f : V → ℂ) (h : E → ℂ) :
    diagR R (h + G.d f) = diagR R h := by
  simp only [diagR,star_add, ← G.d_star, map_add, LinearMap.add_apply,
    hr.gaugeL,hr.gaugeR,add_zero]

theorem Response.sandwich (hr : G.Response R C) (g : V → ℂ)
    {f : V → ℂ} {a : ℝ} (hf : Capped f a) :
    diagR R (G.wedge f g) ≤ C * (a^2 * sqL (G.d g)) := by
  rw [← hr.translate (fun v => f v * g v / 2), G.shift]
  refine (hr.upper _).trans (mul_le_mul_of_nonneg_left ?_ hr.posC)
  rw [sqL,sqL,Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [Pi.mul_apply,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (G.cap_av hf e) 2)
    (sq_nonneg _)

theorem Response.min_bound (hr : G.Response R C)
    {f g : V → ℂ} {a b : ℝ} (hf : Capped f a) (hg : Capped g b) :
    diagR R (G.wedge f g) ≤ C * min (a^2 * sqL (G.d g)) (b^2 * sqL (G.d f)) := by
  rcases le_total (a^2 * sqL (G.d g)) (b^2 * sqL (G.d f)) with h|h
  · rw [min_eq_left h]
    exact hr.sandwich g hf
  · rw [min_eq_right h]
    simpa only [G.wedge_rev f g, diagR, map_neg, star_neg, LinearMap.neg_apply, neg_neg]
      using hr.sandwich f hg

/-- Fourth-order chain rule after the transformed link has zero constant
and first derivatives, and the linear spin variation vanishes. Axes
a,b,a,b eliminate 13|24. The second argument of the 14|23 term has the
a-site function *first* even though this is slot 3. -/
def paired (G : Links V E) (R : Form E) (f g h k : V → ℂ) : ℝ :=
  -(R (G.wedge f g) (G.wedge h k)).re - (R (G.wedge f k) (G.wedge h g)).re

omit [Fintype E] in
theorem paired_eq (G : Links V E) (R : Form E) (f g : V → ℂ) :
    G.paired R f (star f) (star g) g =
    -(R (G.wedge f (star f)) (star (G.wedge g (star g)))).re + diagR R (G.wedge f g) := by
  have h₁ := G.wedge_star g (star g)
  rw [star_star] at h₁
  have h₂ : G.wedge (star g) (star f) = -star (G.wedge f g) := by
    rw [G.wedge_star, G.wedge_rev f g, star_neg]
  simp only [paired,h₁,h₂,map_neg,Complex.neg_re,diagR,sub_neg_eq_add]

variable [Fintype I]

def profile (G : Links V E) (f : I → V → ℂ) := ∑ i, G.wedge (f i) (star (f i))
def pairCost (G : Links V E) (f : I → V → ℂ) (a : I → ℝ) :=
  ∑ i, ∑ j, min (a i ^ 2 * sqL (G.d (f j))) (a j ^ 2 * sqL (G.d (f i)))

omit [Fintype E] in
theorem sum_paired (G : Links V E) (R : Form E) (f : I → V → ℂ) :
    (∑ i, ∑ j, G.paired R (f i) (star (f i)) (star (f j)) (f j)) =
    -diagR R (G.profile f) + ∑ i, ∑ j, diagR R (G.wedge (f i) (f j)) := by
  simp only [paired_eq,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  simp only [diagR,profile,star_sum, map_sum, LinearMap.sum_apply, Complex.re_sum]
  rw [Finset.sum_comm]

theorem family (hr : G.Response R C) (f : I → V → ℂ) (a : I → ℝ)
    (hf : ∀ i, Capped (f i) (a i)) {B : ℝ}
    (hq : -B ≤ ∑ i, ∑ j, G.paired R (f i) (star (f i)) (star (f j)) (f j)) :
    diagR R (G.profile f) ≤ B + C * G.pairCost f a := by
  rw [G.sum_paired] at hq
  have hM : (∑ i, ∑ j, diagR R (G.wedge (f i) (f j))) ≤ C * G.pairCost f a := by
    simp only [pairCost, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => hr.min_bound (hf i) (hf j)
  linarith only [hq,hM]

end Links

theorem diagR_scaling (R : Form E) (h : E → ℂ) (s : ℝ) :
    diagR R ((-Complex.I * (s:ℂ)) • h) = s^2 * diagR R h := by
  simp only [diagR,star_smul,map_smul,LinearMap.smul_apply,smul_eq_mul]
  simp [Complex.mul_re, Complex.mul_im]
  ring

#print axioms Links.family
end Hubbard.Ward
