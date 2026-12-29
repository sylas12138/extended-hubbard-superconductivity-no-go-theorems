module
public import NoGo.DensityFiniteSecant

@[expose] public section
noncomputable section
namespace Hubbard.Density
open Filter Set Topology Matrix NormedSpace Hubbard.Ward.Spectral
open scoped Matrix.Norms.L2Operator

/-- A twice differentiable finite-volume pressure with a lower second
derivative on the chemical interval is quadratically convex there. -/
theorem quadratic_convex_of_derivatives {p m d : ℝ → ℝ} {κ a b : ℝ}
    (hp : ∀ μ, HasDerivAt p (m μ) μ)
    (hm : ∀ μ, HasDerivAt m (d μ) μ)
    (hd : ∀ μ ∈ Icc a b, κ ≤ d μ) :
    ConvexOn ℝ (Icc a b) (fun μ => p μ - κ*μ^2/2) := by
  let g := fun μ => p μ - κ*μ^2/2
  let f := fun μ => m μ - κ*μ
  have hg (μ : ℝ) : HasDerivAt g (f μ) μ := by
    have hq : HasDerivAt (fun x : ℝ => κ*x^2/2) (κ*μ) μ := by
      convert (((hasDerivAt_id μ).pow 2).const_mul κ).div_const 2 using 1 <;> simp <;> ring
    exact (hp μ).sub hq
  have hf (μ : ℝ) : HasDerivAt f (d μ - κ) μ := by
    convert (hm μ).sub ((hasDerivAt_id μ).const_mul κ) using 1 <;> simp [f,Pi.sub_def]
  have hmono : MonotoneOn f (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (continuous_iff_continuousAt.mpr fun μ => (hf μ).continuousAt).continuousOn
      (fun μ _ => (hf μ).differentiableAt.differentiableWithinAt)
      (fun μ hμ => by rw [(hf μ).deriv]; exact sub_nonneg.mpr (hd μ (interior_subset hμ)))
  refine MonotoneOn.convexOn_of_deriv (convex_Icc a b)
    (continuous_iff_continuousAt.mpr fun μ => (hg μ).continuousAt).continuousOn
    (fun μ _ => (hg μ).differentiableAt.differentiableWithinAt) ?_
  intro x hx y hy hxy
  rw [(hg x).deriv,(hg y).deriv]
  exact hmono (interior_subset hx) (interior_subset hy) hxy

/-- Exactly the remaining physical variance obligation: uniform extensive
charge variance of the actual half-filled bipartite full-Fock Hubbard family,
on compact positive-temperature and bounded-chemical-potential windows.
This definition does NOT assert that the lower bound has been proved. -/
def UniformChargeVariance (t U : ℝ) : Prop :=
  ∀ T₀ Tmax μ₀ : ℝ, 0<T₀ → T₀≤Tmax → 0<μ₀ →
    ∃ c>0, ∀ k : ℕ, ∀ T∈Icc T₀ Tmax, ∀ μ∈Icc (-μ₀) μ₀,
      let L := evenSize k
      let N := totalCharge L
      let A := (-(1/T)) • (hubbardH0 L t U - μ • N)
      c*(L^2:ℝ) ≤ gibbsExp A (N*N) - (gibbsExp A N)^2

/-- The actual finite Hubbard compressibility identity turns extensive
variance into the exact strong-convexity input of finite-secants. -/
theorem uniformQuadraticConvexity_of_chargeVariance {t U : ℝ}
    (hv : UniformChargeVariance t U) : UniformQuadraticConvexity t U := by
  intro T₀ Tmax μ₀ hT₀ hT hμ₀
  have hTmax : 0 < Tmax := hT₀.trans_le hT
  obtain ⟨c,hc,hv⟩ := hv T₀ Tmax μ₀ hT₀ hT hμ₀
  refine ⟨c/Tmax,div_pos hc hTmax,?_⟩
  intro k T hTm
  let L := evenSize k
  let V : ℝ := L^2
  let N := totalCharge L
  let H := hubbardH0 L t U
  let A := fun μ : ℝ => (-(1/T)) • (H - μ • N)
  let m := meanCharge V H N T
  let d := fun μ : ℝ => (gibbsExp (A μ) (N*N) - (gibbsExp (A μ) N)^2) / (T*V)
  let p := fun μ : ℝ => hubbardPressure L t U T μ 0
  have hTp : 0<T := hT₀.trans_le hTm.1
  have hVp : 0<V := vol_pos (L := L)
  have hH : H.IsHermitian := hubbardH0_isHermitian t U
  have hN : N.IsHermitian := totalCharge_isHermitian
  have hp (μ : ℝ) : HasDerivAt p (m μ) μ := by
    simpa [p,hubbardPressure,gcPressure,H,N,m,V] using
      pressure_hasDerivAt_mu hVp hTp hH hN μ
  have hm (μ : ℝ) : HasDerivAt m (d μ) μ := by
    simpa [m,d,A,H,N,V] using hubbard_meanCharge_hasDerivAt_var (L := L) t U hTp 0 μ
  apply quadratic_convex_of_derivatives hp hm
  intro μ hμ
  have hbound : c*V ≤ gibbsExp (A μ) (N*N) - (gibbsExp (A μ) N)^2 := hv k T hTm μ hμ
  change c/Tmax ≤ _ / (T*V)
  apply (le_div_iff₀ (mul_pos hTp hVp)).2
  have hTmul : (c/Tmax)*T ≤ c := calc
    _ ≤ (c/Tmax)*Tmax := mul_le_mul_of_nonneg_left hTm.2 (div_nonneg hc.le hTmax.le)
    _ = c := div_mul_cancel₀ _ hTmax.ne'
  calc
    _ = ((c/Tmax)*T)*V := by ring
    _ ≤ c*V := mul_le_mul_of_nonneg_right hTmul hVp.le
    _ ≤ _ := hbound

#print axioms quadratic_convex_of_derivatives
#print axioms uniformQuadraticConvexity_of_chargeVariance
end Hubbard.Density

