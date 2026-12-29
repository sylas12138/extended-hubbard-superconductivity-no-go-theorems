module
public import NoGo.ThermoJet
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
noncomputable section
namespace Hubbard.Ward
open NormedSpace Matrix Finset Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology


/-- The actual second derivative at zero yields the symmetric quotient.
No evenness of the path, nor an assumption about the first derivative. -/
theorem curvature_of_second {F d : ℝ → ℝ} {r : ℝ}
    (h : ∀ t, HasDerivAt F (d t) t) (hh : HasDerivAt d r 0) :
    Curvature F r := by
  let G (t : ℝ) := F t + F (-t) - 2 * F 0
  let v (t : ℝ) := d t - d (-t)
  have hd (t : ℝ) : HasDerivAt G (v t) t := by
    simpa [Function.comp_def,G,v,sub_eq_add_neg] using
      ((h t).add ((h (-t)).comp t (hasDerivAt_id' t).neg)).sub_const (2 * F 0)
  have hv : HasDerivAt v (2*r) 0 := by
    have hn : HasDerivAt d r (- (0:ℝ)) := by simpa using hh
    simpa [v,Function.comp_def,two_mul] using! hh.sub (hn.comp (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg)
  have hv0 : v 0 = 0 := by simp [v]
  have hg : Tendsto G (𝓝[≠] 0) (𝓝 0) := by
    have h0 : G 0 = 0 := by simp [G,two_mul]
    simpa only [h0] using (hd 0).continuousAt.continuousWithinAt
      (s := ({0}ᶜ : Set ℝ)) |>.tendsto
  have h2 (t : ℝ) : HasDerivAt (fun u : ℝ => u^2) (2*t) t := by
    simpa using! (hasDerivAt_id' t).pow 2
  refine HasDerivAt.lhopital_zero_nhdsNE (f:=G) (f':=v) (g:=fun u : ℝ => u^2)
    (g':=fun t => 2*t) (Eventually.of_forall hd) (Eventually.of_forall h2) ?_ hg ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero two_ne_zero (show x ≠ 0 from hx)
  · simpa using ((h2 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ)))
  · have ha := hv.tendsto_slope.div_const 2
    rw [show 2*r/2=r by ring] at ha
    refine ha.congr' (Eventually.of_forall fun t => ?_)
    rw [slope_def_field,hv0,sub_zero,sub_zero]
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]
    ring

lemma curvature_unique {F : ℝ → ℝ} {a b : ℝ} (ha : Curvature F a) (hb : Curvature F b) :
    a = b := tendsto_nhds_unique ha hb

theorem curvature_log {Z d : ℝ → ℝ} {d₂ : ℝ} (β : ℝ)
    (hp : ∀ t, 0 < Z t) (h : ∀ t, HasDerivAt Z (d t) t) (hh : HasDerivAt d d₂ 0) :
    Curvature (free β Z) (-((d₂ * Z 0 - d 0 * d 0) / (Z 0)^2) / β) := by
  exact curvature_of_second (d:=fun t => -(d t / Z t) / β)
    (fun t => ((h t).log (hp t).ne').neg.div_const β)
    ((hh.div (h 0) (hp 0).ne').neg.div_const β)

end Hubbard.Ward
