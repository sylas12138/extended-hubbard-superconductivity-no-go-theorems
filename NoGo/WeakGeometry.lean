module
public import NoGo.WeakBCH

@[expose] public section

/-!
# The fourth-order Ward coefficient without a fourth-order BCH expansion

Work in the real ambient algebra of all oriented link matrices, treating
the reverse links by adjoint. For a unitary U and displacement δ = U−1,
δ+δ† = −δ†δ. If the *linear* variation vanishes on δ−δ†, the quadratic
coefficient along any such curve is fixed by its first nonzero tangent.
We only need stationarity on the two curves, not on the scalar flux
direction in a complex hopping background.
-/

noncomputable section
namespace Hubbard.Ward.Geometry
open NormedSpace Filter Topology Finset

section Differential
variable {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def differential (p : FormalMultilinearSeries ℝ A F) : A →L[ℝ] F :=
  continuousMultilinearCurryFin1 ℝ A F (p 1)

theorem first_coeff (p : FormalMultilinearSeries ℝ A F) (x : A) :
    coeff p 1 x = differential p x := by
  rw [differential,continuousMultilinearCurryFin1_apply,coeff]
  congr 1

end Differential

theorem first_limit {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : A → F} {p : FormalMultilinearSeries ℝ A F} {x : A}
    (h : HasFPowerSeriesAt W p x) (v : A) :
    Tendsto (fun t : ℝ => t⁻¹ • (W (x + t • v) - W x)) (𝓝[≠] 0) (𝓝 (differential p v)) := by
  have ht := taylor_coefficient h 1 punct_zero punct_ne (tendsto_const_nhds (x:=v))
  simpa only [FormalMultilinearSeries.partialSum,sum_range_one,h.coeff_zero,pow_one,
    first_coeff] using ht

theorem differential_invariant {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : A → F} {p : FormalMultilinearSeries ℝ A F} {x v w : A}
    (h : HasFPowerSeriesAt W p x) (he : ∀ t : ℝ, W (x + t • v) = W (x + t • w)) :
    differential p v = differential p w := by
  have hv := first_limit h v
  simp_rw [he] at hv
  exact tendsto_nhds_unique hv (first_limit h w)

variable {A F : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [StarRing A] [StarModule ℝ A] [ContinuousStar A]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Stationary (p : FormalMultilinearSeries ℝ A F) (u : A) : Prop :=
  differential p (u - star u) = 0

def quad (p : FormalMultilinearSeries ℝ A F) (v : A) :=
  coeff p 2 v - (1/2:ℝ) • differential p (star v * v)

omit [StarModule ℝ A] [ContinuousStar A] in
theorem linear_on_unit {p : FormalMultilinearSeries ℝ A F} {u : A}
    (hu : star u * u = 1) (he : Stationary p u) :
    differential p (u-1) = -(1/2:ℝ) • differential p (star (u-1) * (u-1)) := by
  have hh : star (u-1) * (u-1) = -(u-1) - star (u-1) := by
    rw [star_sub,star_one,sub_mul,mul_sub,hu,mul_one,one_mul]
    abel
  have hs : differential p u = differential p (star u) := sub_eq_zero.mp (by rw [← map_sub]; exact he)
  rw [hh]
  simp only [star_sub,star_one,map_sub,map_neg,hs]
  module

omit [ContinuousStar A] in
theorem scaled_sq (s : ℝ) (v : A) :
    star (s⁻¹ • v) * (s⁻¹ • v) = (s^2)⁻¹ • (star v * v) := by
  rw [star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,smul_smul,← mul_inv,← sq]

variable {W : A → F} {p : FormalMultilinearSeries ℝ A F}

theorem unit_taylor {ι : Type*} {l : Filter ι} {s : ι → ℝ} {U : ι → A} {v : A}
    (h : HasFPowerSeriesAt W p 1) (hs : Tendsto s l (𝓝 0)) (hne : ∀ᶠ i in l, s i ≠ 0)
    (ht : Tendsto (fun i => (s i)⁻¹ • (U i - 1)) l (𝓝 v))
    (hu : ∀ᶠ i in l, star (U i) * U i = 1) (he : ∀ᶠ i in l, Stationary p (U i)) :
    Tendsto (fun i => (s i ^ 2)⁻¹ • (W (U i) - W 1)) l (𝓝 (quad p v)) := by
  have hq := taylor_two h hs hne ht
  have hd := (differential p).continuous.tendsto _ |>.comp (ht.star.mul ht)
  have hd' := (tendsto_const_nhds (x:=(1/2:ℝ))).smul hd
  apply (hq.sub hd').congr'
  filter_upwards [hne,hu,he] with i hn hu he
  simp only [Function.comp_apply,smul_inv_smul₀ hn,add_sub_cancel,first_coeff,scaled_sq,
    linear_on_unit hu he,map_smul]
  module

variable [CompleteSpace A]

theorem ray_coefficient (h : HasFPowerSeriesAt W p 1) {x : A}
    (hx : star x = -x) (he : ∀ t, Stationary p (ray x t)) :
    Tendsto (fun t : ℝ => (t^2)⁻¹ • (W (ray x t) - W 1)) (𝓝[≠] 0) (𝓝 (quad p x)) :=
  unit_taylor h punct_zero punct_ne (ray_limit x)
    (Eventually.of_forall (ray_unit x hx)) (Eventually.of_forall he)

theorem loop_coefficient (h : HasFPowerSeriesAt W p 1) {x y : A}
    (hx : star x = -x) (hy : star y = -y)
    (he : ∀ t, Stationary p (loop x y t)) :
    Tendsto (fun t : ℝ => (t^4)⁻¹ • (W (loop x y t) - W 1))
      (𝓝[≠] 0) (𝓝 (quad p (halfComm x y))) := by
  have hs : Tendsto (fun t : ℝ => t^2) (𝓝[≠] 0) (𝓝 0) := by simpa using punct_zero.pow 2
  have ht := unit_taylor h hs (punct_ne.mono fun _ hn => pow_ne_zero 2 hn) (loop_limit x y)
    (Eventually.of_forall (loop_unit x y hx hy)) (Eventually.of_forall he)
  simpa only [← pow_mul,show 2*2 = 4 by rfl] using ht

/-- The coefficient of t⁴ on the loop equals the coefficient of s² on
the physical ray. Both sides are limits of actual function values. -/
theorem coefficients_equal (h : HasFPowerSeriesAt W p 1) {x y z : A}
    (hx : star x = -x) (hy : star y = -y) (hz : star z = -z)
    (hc : halfComm x y = z)
    (hl : ∀ t, Stationary p (loop x y t)) (hr : ∀ t, Stationary p (ray z t))
    {a b : F}
    (ha : Tendsto (fun t : ℝ => (t^4)⁻¹ • (W (loop x y t) - W 1)) (𝓝[≠] 0) (𝓝 a))
    (hb : Tendsto (fun t : ℝ => (t^2)⁻¹ • (W (ray z t) - W 1)) (𝓝[≠] 0) (𝓝 b)) :
    a = b := by
  have ha' := loop_coefficient h hx hy hl
  rw [hc] at ha'
  exact (tendsto_nhds_unique ha ha').trans (tendsto_nhds_unique (ray_coefficient h hz hr) hb)

#print axioms unit_taylor
#print axioms coefficients_equal
end Hubbard.Ward.Geometry
