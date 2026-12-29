module
public import NoGo.WeakTaylor
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Quadratic tangent of the non-Abelian lattice loop

The calculation is in a real Banach algebra. There is no assumption
that the three factors commute and no use of a matrix logarithm.
-/

noncomputable section
namespace Hubbard.Ward.Geometry
open NormedSpace Filter Topology

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

def ray (x : A) (t : ℝ) := exp (t • x)

def loop (x y : A) (t : ℝ) := ray x t * ray (y-x) t * ray (-y) t

def halfComm (x y : A) := (1/2:ℝ) • (x*y-y*x)

def JetTwo (f : ℝ → A) (a b : A) : Prop :=
  Tendsto (fun t : ℝ => (t^2)⁻¹ • (f t - 1 - t • a)) (𝓝[≠] 0) (𝓝 b)

theorem punct_zero : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id)

theorem punct_ne : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin

variable {f g : ℝ → A} {a b c d : A}

theorem JetTwo.first (h : JetTwo f a b) :
    Tendsto (fun t : ℝ => t⁻¹ • (f t - 1)) (𝓝[≠] 0) (𝓝 a) := by
  have ht := (punct_zero.smul h).add (tendsto_const_nhds (x:=a))
  rw [zero_smul,zero_add] at ht
  apply ht.congr'
  filter_upwards [punct_ne] with t ht
  rw [smul_smul,show t * (t^2)⁻¹ = t⁻¹ by field_simp,
    smul_sub,inv_smul_smul₀ ht,sub_add_cancel]

theorem JetTwo.mul (hf : JetTwo f a b) (hg : JetTwo g c d) :
    JetTwo (fun t => f t * g t) (a+c) (b+d+a*c) := by
  have ht := (Filter.Tendsto.add hf hg).add (hf.first.mul hg.first)
  apply ht.congr'
  filter_upwards with t
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,← mul_inv,← sq,← smul_add,← smul_add]
  congr 1
  rw [smul_add]
  noncomm_ring

variable [CompleteSpace A]

theorem ray_jet (x : A) : JetTwo (ray x) x ((1/2:ℝ) • x^2) := by
  have h := taylor_two (exp_hasFPowerSeriesAt_zero (𝕂:=ℝ) (𝔸:=A))
    punct_zero punct_ne (tendsto_const_nhds (x:=x))
  unfold JetTwo ray
  simp only [zero_add,exp_zero,coeff,expSeries_apply_eq,Nat.factorial_one,Nat.cast_one,
    inv_one,one_smul,pow_one] at h
  norm_num [Nat.factorial] at h
  exact h

theorem loop_jet (x y : A) : JetTwo (loop x y) 0 (halfComm x y) := by
  have h := ((ray_jet x).mul (ray_jet (y-x))).mul (ray_jet (-y))
  rw [add_sub_cancel,add_neg_cancel] at h
  have he : (1/2:ℝ) • x^2 + (1/2:ℝ) • (y-x)^2 + x*(y-x) +
      (1/2:ℝ) • (-y)^2 + y * (-y) = halfComm x y := by
    simp only [halfComm,sq,sub_mul,mul_sub,mul_neg,neg_mul,neg_neg]
    module
  rw [he] at h
  exact h

theorem loop_limit (x y : A) :
    Tendsto (fun t : ℝ => (t^2)⁻¹ • (loop x y t - 1)) (𝓝[≠] 0) (𝓝 (halfComm x y)) := by
  simpa only [JetTwo,smul_zero,sub_zero] using loop_jet x y

theorem ray_limit (x : A) :
    Tendsto (fun t : ℝ => t⁻¹ • (ray x t - 1)) (𝓝[≠] 0) (𝓝 x) :=
  (ray_jet x).first

omit [CompleteSpace A] in
theorem ray_zero (x : A) : ray x 0 = 1 := by simp [ray]

omit [CompleteSpace A] in
theorem loop_zero (x y : A) : loop x y 0 = 1 := by simp [loop,ray_zero]

theorem ray_mul (x y : A) (t : ℝ) (h : Commute x y) :
    ray x t * ray y t = ray (x+y) t := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  rw [ray,ray,ray,smul_add,exp_add_of_commute ((h.smul_left t).smul_right t)]

theorem loop_commute (x y : A) (t : ℝ) (h : Commute x y) :
    loop x y t = 1 := by
  rw [loop,ray_mul _ _ _ (h.sub_right (Commute.refl _)),add_sub_cancel,
    ray_mul _ _ _ (Commute.refl _).neg_right,add_neg_cancel]
  simp [ray]

section Star
variable [StarRing A] [StarModule ℝ A] [ContinuousStar A]

omit [CompleteSpace A] in
theorem ray_star (x : A) (t : ℝ) : star (ray x t) = ray (star x) t := by
  rw [ray,ray,star_exp,star_smul,star_trivial]

theorem ray_unit (x : A) (hx : star x = -x) (t : ℝ) :
    star (ray x t) * ray x t = 1 := by
  rw [ray_star,hx,ray_mul _ _ _ (Commute.refl _).neg_left,neg_add_cancel]
  simp [ray]

theorem loop_unit (x y : A) (hx : star x = -x) (hy : star y = -y) (t : ℝ) :
    star (loop x y t) * loop x y t = 1 := by
  have h (u v : A) (hu : star u * u = 1) (hv : star v * v = 1) : star (u*v)*(u*v)=1 := by
    rw [star_mul,mul_assoc,←mul_assoc (star u),hu,one_mul,hv]
  apply h _ _ (h _ _ (ray_unit _ hx t) (ray_unit _ _ t)) (ray_unit _ _ t)
  · rw [star_sub,hx,hy]; abel
  · rw [star_neg,hy]
end Star

#print axioms ray_jet
#print axioms loop_limit
#print axioms loop_commute
#print axioms loop_unit
end Hubbard.Ward.Geometry
