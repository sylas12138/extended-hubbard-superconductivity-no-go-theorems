module

public import NoGo.DensityMain

@[expose] public section
noncomputable section
namespace Hubbard.Density
open Filter Set Topology

/-- Actual finite-volume strong convexity on the finite chemical interval
implies a uniform even-pressure gap, without a thermodynamic limit. -/
theorem gap_of_even_quadratic_convex {p : ℝ→ℝ} {κ μ₀ : ℝ}
    (hμ : 0<μ₀) (hc : ConvexOn ℝ (Icc (-μ₀) μ₀) (fun μ=>p μ-κ*μ^2/2))
    (he : p (-μ₀)=p μ₀) :
    κ*μ₀^2/2 ≤ p μ₀-p 0 := by
  have h₁ : -μ₀ ∈ Icc (-μ₀) μ₀ := ⟨le_rfl,by linarith⟩
  have h₂ : μ₀ ∈ Icc (-μ₀) μ₀ := ⟨by linarith,le_rfl⟩
  have hh := hc.2 h₁ h₂ (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)+1/2=1)
  have hmid : (1/2:ℝ) • (-μ₀) + (1/2:ℝ) • μ₀=0 := by simp [smul_eq_mul]
  rw [hmid] at hh
  simp only [smul_eq_mul,he,neg_sq,zero_pow (by decide : 2≠0),mul_zero,zero_div,sub_zero] at hh
  linarith

/-- Exact finite-volume pressure strong-convexity input, as targeted by the
filtered-CAR compressibility derivation. No infinite KMS attainment is assumed. -/
def UniformQuadraticConvexity (t U : ℝ) : Prop :=
  ∀ T₀ Tmax μ₀ : ℝ, 0<T₀ → T₀≤Tmax → 0<μ₀ →
    ∃ κ>0, ∀ k, ∀ T∈Icc T₀ Tmax,
      ConvexOn ℝ (Icc (-μ₀) μ₀)
        (fun μ=>hubbardPressure (evenSize k) t U T μ 0-κ*μ^2/2)

/-- Direct finite-volume localization from a uniform strong-convexity
bound, using the actual perturbation Lipschitz estimate for diagonal hopping.
This avoids pressure existence and infinite-volume KMS assumptions. -/
theorem uniform_mu_localization_of_quadratic_convex {t U : ℝ}
    (HQ : UniformQuadraticConvexity t U)
    {T₀ Tmax μ₀ : ℝ} (hT₀ : 0 < T₀) (hT : T₀ ≤ Tmax) (hμ₀ : 0 < μ₀) :
    ∃ δ₀ > 0, ∃ hδ₀1 : δ₀ ≤ 1, ∃ t'₀ > 0, ∃ k₀ : ℕ,
      ∀ k ≥ k₀, ∀ T (hTm : T ∈ Icc T₀ Tmax), ∀ t' δ,
        |t'| ≤ t'₀ → (hδ : |δ| < δ₀) →
        |muOfDensity (evenSize k) t U T t' δ (lt_of_lt_of_le hT₀ hTm.1) (lt_of_lt_of_le hδ hδ₀1)| <
          μ₀ := by
  obtain ⟨κ,hκ,hQ⟩ := HQ T₀ Tmax μ₀ hT₀ hT hμ₀
  let g := κ*μ₀^2/2
  have hg : 0<g := by dsimp [g]; positivity
  let δ₀ := min (g/(2*μ₀)) 1
  have hδ₀ : 0<δ₀ := lt_min (by positivity) one_pos
  refine ⟨δ₀,hδ₀,min_le_right _ _,g/32,by positivity,0,?_⟩
  intro k hk T hTm t' δ ht' hδ
  have hTp : 0<T := hT₀.trans_le hTm.1
  let p := fun μ t' => hubbardPressure (evenSize k) t U T μ t'
  have hEven := hubbard_pressure_even (evenSize_even k) t U T μ₀
  have hGap : g≤p μ₀ 0-p 0 0 := gap_of_even_quadratic_convex hμ₀ (hQ k T hTm) hEven
  have hEven' : p (-μ₀) 0=p μ₀ 0 := hEven
  have hp (μ : ℝ) : |p μ t'-p μ 0|≤8*|t'| := by
    simpa [p,sub_zero] using hubbard_pressure_lip_t' (L:=evenSize k) t U hTp μ t' 0
  have hplus : g/(2*μ₀)≤(p μ₀ t'-p 0 t')/μ₀ := by
    apply (le_div_iff₀ hμ₀).2
    have hB := (abs_le.mp (hp μ₀)).1
    have hC := (abs_le.mp (hp 0)).2
    have hden : g/(2*μ₀)*μ₀=g/2 := by field_simp
    rw [hden]
    linarith
  have hminus : g/(2*μ₀)≤(p (-μ₀) t'-p 0 t')/μ₀ := by
    apply (le_div_iff₀ hμ₀).2
    have hB := (abs_le.mp (hp (-μ₀))).1
    have hC := (abs_le.mp (hp 0)).2
    have hden : g/(2*μ₀)*μ₀=g/2 := by field_simp
    rw [hden]
    linarith
  exact abs_lt_of_secants (hubbard_pressure_convex_mu (L:=evenSize k) t U hTp t')
    hμ₀ hplus hminus
    (muOfDensity_hasDerivAt (evenSize k) t U T t' δ hTp (lt_of_lt_of_le hδ (min_le_right _ _)))
    (hδ.trans_le (min_le_left _ _))

#print axioms gap_of_even_quadratic_convex
#print axioms uniform_mu_localization_of_quadratic_convex
end Hubbard.Density
