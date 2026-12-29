module

public import NoGo.LocalitySlice

@[expose] public section

/-!
# Connected QBP derivative localization (§3), `Kernels.Contacts w`, and `Schur w M`

This is the final module of the locality chain. Starting from a `LocalGaugeFamily`
satisfying purely microscopic, volume-independent `UniformBound` hypotheses, we prove:
1. `QuasiLocal` bounds for 0th and 1st QBP derivatives (`phi0_quasiLocal`, `phi1_quasiLocal`);
2. Exponential diameter decay for 2nd and 3rd QBP derivatives (`phi2_diam_bound`, `phi3_diam_bound`)
   via the sharp diameter cut lemma and finite-difference mixed-partial interpolation;
3. All twenty locality estimates of `Hubbard.Ward.Kernels.Contacts w` (`kernels_contacts`)
   and the uniform contraction estimate `Hubbard.Ward.Schur w M` (`kernels_schur`),
   together with the explicit `L`-independent 2D square-torus instantiation (`torus_locality`).
-/

noncomputable section
namespace Hubbard.Ward.Locality

open Finset Matrix NormedSpace MeasureTheory
open scoped ContDiff Matrix.Norms.L2Operator

namespace LocalGaugeFamily

variable {V E ι : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable [Fintype ι] [DecidableEq ι]
variable {G : MetricGraph V} {LA : LocalAlgebra V ι} {p : ℕ}
variable (F : LocalGaugeFamily G LA E p)

section SliceDerivatives

theorem slice_deriv_bounds_full {R K d deg : ℕ} {J₀ C_vol L_loc : ℝ}
    (hb : F.UniformBound R K d deg J₀ C_vol L_loc)
    (e₀ : E) {v₀ : Fin p → ℝ} (hv₀ : UnitAxis v₀)
    (e : Fin 3 → E) {v : Fin 3 → Fin p → ℝ} (hv : ∀ k, UnitAxis (v k)) :
    let P : Param E p → Op ι := Hubbard.Ward.TraceJet.phi F.H (edgeDir e₀ v₀)
    let D1 : Fin 3 → Param E p → Op ι := fun j₁ => Hubbard.Ward.TraceJet.δ (edgeDir (e j₁) (v j₁)) P
    let D2 : Fin 3 → Fin 3 → Param E p → Op ι :=
      fun j₁ j₂ => Hubbard.Ward.TraceJet.δ (edgeDir (e j₂) (v j₂)) (D1 j₁)
    let D3 : Fin 3 → Fin 3 → Fin 3 → Param E p → Op ι :=
      fun j₁ j₂ j₃ => Hubbard.Ward.TraceJet.δ (edgeDir (e j₃) (v j₃)) (D2 j₁ j₂)
    let D4 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Param E p → Op ι :=
      fun j₁ j₂ j₃ j₄ => Hubbard.Ward.TraceJet.δ (edgeDir (e j₄) (v j₄)) (D3 j₁ j₂ j₃)
    (∀ x : Fin 3 → ℝ, (∀ k, |x k| ≤ sliceRadius L_loc / 6) →
      ‖P (param3 e v x)‖ ≤ cauchyBound p L_loc 0) ∧
    (∀ j₁ x, (∀ k, |x k| ≤ sliceRadius L_loc / 6) →
      ‖D1 j₁ (param3 e v x)‖ ≤ cauchyBound p L_loc 1) ∧
    (∀ j₁ j₂ x, (∀ k, |x k| ≤ sliceRadius L_loc / 6) →
      ‖D2 j₁ j₂ (param3 e v x)‖ ≤ cauchyBound p L_loc 2) ∧
    (∀ j₁ j₂ j₃ x, (∀ k, |x k| ≤ sliceRadius L_loc / 6) →
      ‖D3 j₁ j₂ j₃ (param3 e v x)‖ ≤ cauchyBound p L_loc 3) ∧
    (∀ j₁ j₂ j₃ j₄ x, (∀ k, |x k| ≤ sliceRadius L_loc / 6) →
      ‖D4 j₁ j₂ j₃ j₄ (param3 e v x)‖ ≤ cauchyBound p L_loc 4) := by
  refine F.slice_deriv_bounds_general hb e₀ hv₀ e hv F.base.HFull_herm Finset.univ
    (Finset.mem_univ e₀) F.H_smooth F.H_herm ?_ ?_
  · intro t
    unfold H
    congr 1
    refine Finset.sum_congr rfl fun e' _ => by rw [param3C_ofReal]
  · intro t
    rw [F.delta_H_eq, param3C_ofReal]

theorem slice_deriv_bounds_region {R K d deg : ℕ} {J₀ C_vol L_loc : ℝ}
    (hb : F.UniformBound R K d deg J₀ C_vol L_loc)
    {U : Finset V} {e₀ : E} (he₀U : F.edgeSupp e₀ ⊆ U)
    {v₀ : Fin p → ℝ} (hv₀ : UnitAxis v₀)
    (e : Fin 3 → E) {v : Fin 3 → Fin p → ℝ} (hv : ∀ k, UnitAxis (v k)) :
    let P : Param E p → Op ι := Hubbard.Ward.TraceJet.phi (F.HRegion U) (edgeDir e₀ v₀)
    let D1 : Fin 3 → Param E p → Op ι := fun j₁ => Hubbard.Ward.TraceJet.δ (edgeDir (e j₁) (v j₁)) P
    let D2 : Fin 3 → Fin 3 → Param E p → Op ι :=
      fun j₁ j₂ => Hubbard.Ward.TraceJet.δ (edgeDir (e j₂) (v j₂)) (D1 j₁)
    let D3 : Fin 3 → Fin 3 → Fin 3 → Param E p → Op ι :=
      fun j₁ j₂ j₃ => Hubbard.Ward.TraceJet.δ (edgeDir (e j₃) (v j₃)) (D2 j₁ j₂)
    let D4 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Param E p → Op ι :=
      fun j₁ j₂ j₃ j₄ => Hubbard.Ward.TraceJet.δ (edgeDir (e j₄) (v j₄)) (D3 j₁ j₂ j₃)
    (∀ x : Fin 3 → ℝ, (∀ k, |x k| ≤ sliceRadius L_loc / 6) →
      ‖P (param3 e v x)‖ ≤ cauchyBound p L_loc 0) ∧
    (∀ j₁ x, (∀ k, |x k| ≤ sliceRadius L_loc / 6) →
      ‖D1 j₁ (param3 e v x)‖ ≤ cauchyBound p L_loc 1) ∧
    (∀ j₁ j₂ x, (∀ k, |x k| ≤ sliceRadius L_loc / 6) →
      ‖D2 j₁ j₂ (param3 e v x)‖ ≤ cauchyBound p L_loc 2) ∧
    (∀ j₁ j₂ j₃ x, (∀ k, |x k| ≤ sliceRadius L_loc / 6) →
      ‖D3 j₁ j₂ j₃ (param3 e v x)‖ ≤ cauchyBound p L_loc 3) ∧
    (∀ j₁ j₂ j₃ j₄ x, (∀ k, |x k| ≤ sliceRadius L_loc / 6) →
      ‖D4 j₁ j₂ j₃ j₄ (param3 e v x)‖ ≤ cauchyBound p L_loc 4) := by
  refine F.slice_deriv_bounds_general hb e₀ hv₀ e hv (F.base.HRegion_herm U)
    (Finset.univ.filter fun e' : E => F.edgeSupp e' ⊆ U)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀U⟩)
    (F.HRegion_smooth U) (F.HRegion_herm U) ?_ ?_
  · intro t
    unfold HRegion
    congr 1
    refine Finset.sum_congr rfl fun e' _ => by rw [param3C_ofReal]
  · intro t
    rw [F.delta_HRegion_eq he₀U, param3C_ofReal]

private theorem hasDerivAt_dir_line {f : Param E p → Op ι}
    (hf : ContDiff ℝ ∞ f) (u x : Param E p) (s : ℝ) :
    HasDerivAt (fun t : ℝ => f (x + t • u)) (Hubbard.Ward.TraceJet.δ u f (x + s • u)) s := by
  have hline : HasDerivAt (fun t : ℝ => x + t • u) u s := by
    simpa using ((hasDerivAt_id s).smul_const u).const_add x
  exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hline)

/-- Helper constant for order-`m` finite-difference interpolation between `F.H` and `F.HRegion (ballSet S r)`. -/
def interpConst (R K d p S_cap : ℕ) (J₀ C_vol L_loc : ℝ) (m : ℕ) : ℝ :=
  let C₀ := qbpTruncConst R K d (effStrength J₀ L_loc) C_vol 1 S_cap * (2 * (p : ℝ) * L_loc)
  let ρ₆ := sliceRadius L_loc / 6
  C₀ / ρ₆ ^ m + C₀ + (m : ℝ) * (2 * cauchyBound p L_loc (m + 1))

theorem interpConst_nonneg {R K d p S_cap m : ℕ} {J₀ C_vol L_loc : ℝ}
    (hJ : 0 ≤ J₀) (hC : 0 ≤ C_vol) (hL : 0 < L_loc) :
    0 ≤ interpConst R K d p S_cap J₀ C_vol L_loc m := by
  dsimp [interpConst, qbpTruncConst]
  have hρ := sliceRadius_pos hL
  have ht := LocalHam.truncConst_nonneg (J := effStrength J₀ L_loc) (R := R) (K := K) (d := d) (S_card := S_cap)
    (by unfold effStrength; linarith) hC zero_lt_one
  have hm := qbpExpMoment_nonneg
  have hc := cauchyBound_nonneg p hL (m + 1)
  positivity

private theorem qbpTruncConst_mono {R K d S₁ S₂ : ℕ} {J C_vol μ : ℝ}
    (hJ : 0 ≤ J) (hC : 0 ≤ C_vol) (hμ : 0 < μ) (hS : S₁ ≤ S₂) :
    qbpTruncConst R K d J C_vol μ S₁ ≤ qbpTruncConst R K d J C_vol μ S₂ := by
  unfold qbpTruncConst LocalHam.truncConst
  have hpe := MetricGraph.polyExpConst_pos d hμ
  have hS' : (S₁ : ℝ) ≤ (S₂ : ℝ) := by exact_mod_cast hS
  have hmul : (K : ℝ) * J * (S₁ : ℝ) * C_vol * MetricGraph.polyExpConst d μ ≤
      (K : ℝ) * J * (S₂ : ℝ) * C_vol * MetricGraph.polyExpConst d μ := by
    have h1 : (K : ℝ) * J * (S₁ : ℝ) ≤ (K : ℝ) * J * (S₂ : ℝ) :=
      mul_le_mul_of_nonneg_left hS' (mul_nonneg (Nat.cast_nonneg _) hJ)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hC) hpe.le
  linarith [mul_le_mul_of_nonneg_right (add_le_add_right hmul 2) (Real.exp_pos (μ * (R : ℝ))).le]

/-- 1st-derivative exponential truncation bound between `F.H` and `F.HRegion (ballSet S r)`. -/
theorem diff1_bound {R K d deg S_cap : ℕ} {J₀ C_vol L_loc : ℝ}
    (hb : F.UniformBound R K d deg J₀ C_vol L_loc)
    (e₀ e₁ : E) {v₀ v₁ : Fin p → ℝ} (hv₀ : UnitAxis v₀) (hv₁ : UnitAxis v₁)
    {S : Finset V} (he₀S : F.edgeSupp e₀ ⊆ S) (hScap : S.card ≤ S_cap) (r : ℕ) :
    ‖Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) (Hubbard.Ward.TraceJet.phi F.H (edgeDir e₀ v₀)) 0 -
      Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁)
        (Hubbard.Ward.TraceJet.phi (F.HRegion (G.ballSet S r)) (edgeDir e₀ v₀)) 0‖ ≤
      interpConst R K d p S_cap J₀ C_vol L_loc 1 *
        Real.exp (-(sliceDecay R K J₀ L_loc / 2) * (r : ℝ)) := by
  let U := G.ballSet S r
  have he₀U : F.edgeSupp e₀ ⊆ U := he₀S.trans (G.subset_ballSet S r)
  let e : Fin 3 → E := ![e₁, e₁, e₁]
  let v : Fin 3 → Fin p → ℝ := ![v₁, v₁, v₁]
  have hv : ∀ k : Fin 3, UnitAxis (v k) := fun k => by fin_cases k <;> exact hv₁
  let PF := Hubbard.Ward.TraceJet.phi F.H (edgeDir e₀ v₀)
  let PR := Hubbard.Ward.TraceJet.phi (F.HRegion U) (edgeDir e₀ v₀)
  have hPF_s : ContDiff ℝ ∞ PF :=
    Hubbard.Ward.TraceJet.smooth_phi F.H_smooth F.H_herm _
  have hPR_s : ContDiff ℝ ∞ PR :=
    Hubbard.Ward.TraceJet.smooth_phi (F.HRegion_smooth U) (F.HRegion_herm U) _
  let D : Param E p → Op ι := fun x => PF x - PR x
  have hD_s : ContDiff ℝ ∞ D := hPF_s.sub hPR_s
  let g : ℝ → Op ι := fun x => D (x • edgeDir e₁ v₁)
  have hg_s : ContDiff ℝ ∞ g :=
    hD_s.comp (contDiff_id.smul contDiff_const)
  have hderiv1 : ∀ x : ℝ, deriv g x =
      Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) PF (x • edgeDir e₁ v₁) -
      Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) PR (x • edgeDir e₁ v₁) := by
    intro x
    have h1 := hasDerivAt_dir_line hPF_s (edgeDir e₁ v₁) 0 x
    have h2 := hasDerivAt_dir_line hPR_s (edgeDir e₁ v₁) 0 x
    simpa only [g, D, Pi.sub_def, zero_add] using (h1.sub h2).deriv
  have hderiv2 : ∀ x : ℝ, deriv (deriv g) x =
      Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) PF)
        (x • edgeDir e₁ v₁) -
      Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) PR)
        (x • edgeDir e₁ v₁) := by
    intro x
    have heq : deriv g = fun y =>
        Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) PF (y • edgeDir e₁ v₁) -
        Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) PR (y • edgeDir e₁ v₁) := funext hderiv1
    rw [heq]
    have h1 := hasDerivAt_dir_line (Hubbard.Ward.TraceJet.smooth hPF_s (edgeDir e₁ v₁)) (edgeDir e₁ v₁) 0 x
    have h2 := hasDerivAt_dir_line (Hubbard.Ward.TraceJet.smooth hPR_s (edgeDir e₁ v₁)) (edgeDir e₁ v₁) 0 x
    simpa [Pi.sub_def] using (h1.sub h2).deriv
  have hvec : ∀ x : ℝ, param3 e v ![x, 0, 0] = x • edgeDir e₁ v₁ := by
    intro x; simp [param3, e, v]
  let ρ₆ := sliceRadius L_loc / 6
  have hρ₆ : 0 < ρ₆ := div_pos (sliceRadius_pos hb.posL) (by norm_num)
  have hfull := F.slice_deriv_bounds_full hb e₀ hv₀ e hv
  have hreg := F.slice_deriv_bounds_region hb he₀U hv₀ e hv
  let C₀ := qbpTruncConst R K d (effStrength J₀ L_loc) C_vol 1 S_cap * (2 * (p : ℝ) * L_loc)
  have hC₀_nn : 0 ≤ C₀ := by
    dsimp [C₀, qbpTruncConst]
    have h1 := LocalHam.truncConst_nonneg (J := effStrength J₀ L_loc) (R := R) (K := K) (d := d) (S_card := S_cap)
      (by unfold effStrength; linarith [hb.base_bound.posJ, hb.posL]) hb.poly_growth.posC zero_lt_one
    have := qbpExpMoment_nonneg; have := hb.posL; positivity
  have hval : ∀ x ∈ Set.Icc (-ρ₆) ρ₆,
      ‖g x‖ ≤ C₀ * Real.exp (-sliceDecay R K J₀ L_loc * (r : ℝ)) := by
    intro x hx
    have hkx : ∀ k : Fin 3, |(![x, 0, 0] : Fin 3 → ℝ) k| ≤ sliceRadius L_loc / 5 := by
      intro k
      fin_cases k
      · simp only [Matrix.cons_val_zero]; have hx' : |x| ≤ ρ₆ := abs_le.mpr hx; change |x| ≤ _; dsimp [ρ₆] at hx'; linarith [sliceRadius_pos hb.posL]
      · simp; exact div_nonneg (sliceRadius_pos hb.posL).le (by norm_num)
      · simp; exact div_nonneg (sliceRadius_pos hb.posL).le (by norm_num)
    have htr := F.slice_truncation_bound hb e₀ hv₀ e hv he₀S r hkx
    rw [hvec x] at htr
    have hmono := qbpTruncConst_mono (J := effStrength J₀ L_loc) (R := R) (K := K) (d := d)
      (by unfold effStrength; linarith [hb.base_bound.posJ, hb.posL]) hb.poly_growth.posC zero_lt_one hScap
    refine htr.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact mul_le_mul_of_nonneg_right hmono (by have := hb.posL; positivity)
  have hder2 : ∀ x ∈ Set.Icc (-ρ₆) ρ₆, ‖deriv (deriv g) x‖ ≤ 2 * cauchyBound p L_loc 2 := by
    intro x hx
    rw [hderiv2 x]
    have hkx : ∀ k : Fin 3, |(![x, 0, 0] : Fin 3 → ℝ) k| ≤ sliceRadius L_loc / 6 := by
      intro k
      fin_cases k
      · simp only [Matrix.cons_val_zero]; exact abs_le.mpr hx
      · simp; exact hρ₆.le
      · simp; exact hρ₆.le
    have h1 := hfull.2.2.1 0 0 ![x, 0, 0] hkx
    have h2 := hreg.2.2.1 0 0 ![x, 0, 0] hkx
    rw [hvec x] at h1 h2
    calc ‖Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) PF) (x • edgeDir e₁ v₁) -
          Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) PR) (x • edgeDir e₁ v₁)‖
        ≤ ‖Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) PF) (x • edgeDir e₁ v₁)‖ +
          ‖Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) PR) (x • edgeDir e₁ v₁)‖ :=
          norm_sub_le _ _
      _ ≤ cauchyBound p L_loc 2 + cauchyBound p L_loc 2 := add_le_add h1 h2
      _ = 2 * cauchyBound p L_loc 2 := by ring
  have htarget : ‖Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) PF 0 -
      Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) PR 0‖ = ‖deriv g 0‖ := by
    rw [hderiv1 0, zero_smul]
  rw [htarget]
  have hinterp := interp_exp (m := 1) (M := 2 * cauchyBound p L_loc 2) (r := r) hρ₆ hC₀_nn
    (sliceDecay_pos (R := R) (K := K) hb.base_bound.posJ hb.posL)
    (mul_nonneg (by norm_num) (cauchyBound_nonneg p hb.posL 2))
    fun h hh0 hhρ => by
      simpa using deriv1_of_bound hρ₆ hh0 hhρ
        (mul_nonneg (by norm_num) (cauchyBound_nonneg p hb.posL 2)) hg_s hval hder2
  simpa [interpConst, C₀, ρ₆, show (1 : ℝ) + 1 = 2 by norm_num] using hinterp

/-- 2nd-derivative exponential truncation bound between `F.H` and `F.HRegion (ballSet S r)`. -/
theorem diff2_bound {R K d deg S_cap : ℕ} {J₀ C_vol L_loc : ℝ}
    (hb : F.UniformBound R K d deg J₀ C_vol L_loc)
    (e₀ e₁ e₂ : E) {v₀ v₁ v₂ : Fin p → ℝ}
    (hv₀ : UnitAxis v₀) (hv₁ : UnitAxis v₁) (hv₂ : UnitAxis v₂)
    {S : Finset V} (he₀S : F.edgeSupp e₀ ⊆ S) (hScap : S.card ≤ S_cap) (r : ℕ) :
    ‖Hubbard.Ward.TraceJet.δ (edgeDir e₂ v₂)
        (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) (Hubbard.Ward.TraceJet.phi F.H (edgeDir e₀ v₀))) 0 -
      Hubbard.Ward.TraceJet.δ (edgeDir e₂ v₂)
        (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁)
          (Hubbard.Ward.TraceJet.phi (F.HRegion (G.ballSet S r)) (edgeDir e₀ v₀))) 0‖ ≤
      interpConst R K d p S_cap J₀ C_vol L_loc 2 *
        Real.exp (-(sliceDecay R K J₀ L_loc / 3) * (r : ℝ)) := by
  let U := G.ballSet S r
  have he₀U : F.edgeSupp e₀ ⊆ U := he₀S.trans (G.subset_ballSet S r)
  let e : Fin 3 → E := ![e₁, e₂, e₂]
  let v : Fin 3 → Fin p → ℝ := ![v₁, v₂, v₂]
  have hv : ∀ k : Fin 3, UnitAxis (v k) := fun k => by fin_cases k <;> assumption
  let PF := Hubbard.Ward.TraceJet.phi F.H (edgeDir e₀ v₀)
  let PR := Hubbard.Ward.TraceJet.phi (F.HRegion U) (edgeDir e₀ v₀)
  have hPF_s : ContDiff ℝ ∞ PF :=
    Hubbard.Ward.TraceJet.smooth_phi F.H_smooth F.H_herm _
  have hPR_s : ContDiff ℝ ∞ PR :=
    Hubbard.Ward.TraceJet.smooth_phi (F.HRegion_smooth U) (F.HRegion_herm U) _
  let D : Param E p → Op ι := fun x => PF x - PR x
  have hD_s : ContDiff ℝ ∞ D := hPF_s.sub hPR_s
  let D1 : Param E p → Op ι := fun x =>
    Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) PF x - Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) PR x
  have hD1_s : ContDiff ℝ ∞ D1 :=
    (Hubbard.Ward.TraceJet.smooth hPF_s (edgeDir e₁ v₁)).sub (Hubbard.Ward.TraceJet.smooth hPR_s (edgeDir e₁ v₁))
  let D12 : Param E p → Op ι := fun x =>
    Hubbard.Ward.TraceJet.δ (edgeDir e₂ v₂) (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) PF) x -
    Hubbard.Ward.TraceJet.δ (edgeDir e₂ v₂) (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) PR) x
  have hD12_s : ContDiff ℝ ∞ D12 :=
    (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth hPF_s (edgeDir e₁ v₁)) (edgeDir e₂ v₂)).sub
      (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth hPR_s (edgeDir e₁ v₁)) (edgeDir e₂ v₂))
  let pt : ℝ → ℝ → Param E p := fun x y => x • edgeDir e₁ v₁ + y • edgeDir e₂ v₂
  let g : ℝ → ℝ → Op ι := fun x y => D (pt x y)
  have hvec : ∀ x y : ℝ, param3 e v ![x, y, 0] = pt x y := by
    intro x y; simp [param3, pt, e, v]
  have hg1_hd : ∀ x y : ℝ, HasDerivAt (fun u => g u y) (D1 (pt x y)) x := by
    intro x y
    have h1 := hasDerivAt_dir_line hPF_s (edgeDir e₁ v₁) (y • edgeDir e₂ v₂) x
    have h2 := hasDerivAt_dir_line hPR_s (edgeDir e₁ v₁) (y • edgeDir e₂ v₂) x
    simpa only [g, D, D1, pt, Pi.sub_def, add_comm] using h1.sub h2
  have hg1_eq : ∀ x y : ℝ, deriv (fun u => g u y) x = D1 (pt x y) :=
    fun x y => (hg1_hd x y).deriv
  have hg12_hd : ∀ x y : ℝ, HasDerivAt (fun w => deriv (fun u => g u w) x) (D12 (pt x y)) y := by
    intro x y
    have hfun : (fun w => deriv (fun u => g u w) x) = fun w => D1 (pt x w) := funext fun w => hg1_eq x w
    rw [hfun]
    have h1 := hasDerivAt_dir_line (Hubbard.Ward.TraceJet.smooth hPF_s (edgeDir e₁ v₁)) (edgeDir e₂ v₂) (x • edgeDir e₁ v₁) y
    have h2 := hasDerivAt_dir_line (Hubbard.Ward.TraceJet.smooth hPR_s (edgeDir e₁ v₁)) (edgeDir e₂ v₂) (x • edgeDir e₁ v₁) y
    simpa [Pi.sub_def, D1, D12, pt] using h1.sub h2
  have hg12_eq : ∀ x y : ℝ, deriv (fun w => deriv (fun u => g u w) x) y = D12 (pt x y) :=
    fun x y => (hg12_hd x y).deriv
  let ρ₆ := sliceRadius L_loc / 6
  have hρ₆ : 0 < ρ₆ := div_pos (sliceRadius_pos hb.posL) (by norm_num)
  have hfull := F.slice_deriv_bounds_full hb e₀ hv₀ e hv
  have hreg := F.slice_deriv_bounds_region hb he₀U hv₀ e hv
  let C₀ := qbpTruncConst R K d (effStrength J₀ L_loc) C_vol 1 S_cap * (2 * (p : ℝ) * L_loc)
  have hC₀_nn : 0 ≤ C₀ := by
    dsimp [C₀, qbpTruncConst]
    have h1 := LocalHam.truncConst_nonneg (J := effStrength J₀ L_loc) (R := R) (K := K) (d := d) (S_card := S_cap)
      (by unfold effStrength; linarith [hb.base_bound.posJ, hb.posL]) hb.poly_growth.posC zero_lt_one
    have := qbpExpMoment_nonneg; have := hb.posL; positivity
  have hval : ∀ x ∈ Set.Icc (-ρ₆) ρ₆, ∀ y ∈ Set.Icc (-ρ₆) ρ₆,
      ‖g x y‖ ≤ C₀ * Real.exp (-sliceDecay R K J₀ L_loc * (r : ℝ)) := by
    intro x hx y hy
    have hkx : ∀ k : Fin 3, |(![x, y, 0] : Fin 3 → ℝ) k| ≤ sliceRadius L_loc / 5 := by
      intro k; fin_cases k
      · simp only [Matrix.cons_val_zero]; have hx' : |x| ≤ ρ₆ := abs_le.mpr hx; change |x| ≤ _; dsimp [ρ₆] at hx'; linarith [sliceRadius_pos hb.posL]
      · simp only [Matrix.cons_val_one, Matrix.head_cons]; have hy' : |y| ≤ ρ₆ := abs_le.mpr hy; change |y| ≤ _; dsimp [ρ₆] at hy'; linarith [sliceRadius_pos hb.posL]
      · simp; exact div_nonneg (sliceRadius_pos hb.posL).le (by norm_num)
    have htr := F.slice_truncation_bound hb e₀ hv₀ e hv he₀S r hkx
    rw [hvec x y] at htr
    have hmono := qbpTruncConst_mono (J := effStrength J₀ L_loc) (R := R) (K := K) (d := d)
      (by unfold effStrength; linarith [hb.base_bound.posJ, hb.posL]) hb.poly_growth.posC zero_lt_one hScap
    refine htr.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact mul_le_mul_of_nonneg_right hmono (by have := hb.posL; positivity)
  have hder_x : ∀ x ∈ Set.Icc (-ρ₆) ρ₆, ∀ y ∈ Set.Icc (-ρ₆) ρ₆,
      DifferentiableAt ℝ (fun u => deriv (fun w => deriv (fun z => g z w) u) y) x ∧
      ‖deriv (fun u => deriv (fun w => deriv (fun z => g z w) u) y) x‖ ≤ 2 * cauchyBound p L_loc 3 := by
    intro x hx y hy
    have hfun : (fun u => deriv (fun w => deriv (fun z => g z w) u) y) = fun u => D12 (pt u y) :=
      funext fun u => hg12_eq u y
    rw [hfun]
    have h1 := hasDerivAt_dir_line (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth hPF_s (edgeDir e₁ v₁)) (edgeDir e₂ v₂))
      (edgeDir e₁ v₁) (y • edgeDir e₂ v₂) x
    have h2 := hasDerivAt_dir_line (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth hPR_s (edgeDir e₁ v₁)) (edgeDir e₂ v₂))
      (edgeDir e₁ v₁) (y • edgeDir e₂ v₂) x
    have hsub : HasDerivAt (fun u => D12 (pt u y))
        (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) (Hubbard.Ward.TraceJet.δ (edgeDir e₂ v₂)
          (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) PF)) (pt x y) -
         Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) (Hubbard.Ward.TraceJet.δ (edgeDir e₂ v₂)
          (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) PR)) (pt x y)) x := by
      simpa [Pi.sub_def, D12, pt, add_comm] using h1.sub h2
    refine ⟨hsub.differentiableAt, ?_⟩
    rw [hsub.deriv]
    have hkx : ∀ k : Fin 3, |(![x, y, 0] : Fin 3 → ℝ) k| ≤ sliceRadius L_loc / 6 := by
      intro k; fin_cases k
      · simp only [Matrix.cons_val_zero]; exact abs_le.mpr hx
      · simp only [Matrix.cons_val_one, Matrix.head_cons]; exact abs_le.mpr hy
      · simp; exact hρ₆.le
    have hb1 := hfull.2.2.2.1 0 1 0 ![x, y, 0] hkx
    have hb2 := hreg.2.2.2.1 0 1 0 ![x, y, 0] hkx
    rw [hvec x y] at hb1 hb2
    exact (norm_sub_le _ _).trans ((add_le_add hb1 hb2).trans (le_of_eq (by ring)))
  have hder_y : ∀ y ∈ Set.Icc (-ρ₆) ρ₆,
      DifferentiableAt ℝ (fun w => deriv (fun z => deriv (fun u => g u z) 0) w) y ∧
      ‖deriv (fun w => deriv (fun z => deriv (fun u => g u z) 0) w) y‖ ≤ 2 * cauchyBound p L_loc 3 := by
    intro y hy
    have hfun : (fun w => deriv (fun z => deriv (fun u => g u z) 0) w) = fun w => D12 (pt 0 w) :=
      funext fun w => hg12_eq 0 w
    rw [hfun]
    have h1 := hasDerivAt_dir_line (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth hPF_s (edgeDir e₁ v₁)) (edgeDir e₂ v₂))
      (edgeDir e₂ v₂) 0 y
    have h2 := hasDerivAt_dir_line (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth hPR_s (edgeDir e₁ v₁)) (edgeDir e₂ v₂))
      (edgeDir e₂ v₂) 0 y
    have hsub : HasDerivAt (fun w => D12 (pt 0 w))
        (Hubbard.Ward.TraceJet.δ (edgeDir e₂ v₂) (Hubbard.Ward.TraceJet.δ (edgeDir e₂ v₂)
          (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) PF)) (pt 0 y) -
         Hubbard.Ward.TraceJet.δ (edgeDir e₂ v₂) (Hubbard.Ward.TraceJet.δ (edgeDir e₂ v₂)
          (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) PR)) (pt 0 y)) y := by
      simpa [Pi.sub_def, D12, pt] using h1.sub h2
    refine ⟨hsub.differentiableAt, ?_⟩
    rw [hsub.deriv]
    have hkx : ∀ k : Fin 3, |(![0, y, 0] : Fin 3 → ℝ) k| ≤ sliceRadius L_loc / 6 := by
      intro k; fin_cases k
      · simp; exact hρ₆.le
      · simp only [Matrix.cons_val_one, Matrix.head_cons]; exact abs_le.mpr hy
      · simp; exact hρ₆.le
    have hb1 := hfull.2.2.2.1 0 1 1 ![0, y, 0] hkx
    have hb2 := hreg.2.2.2.1 0 1 1 ![0, y, 0] hkx
    rw [hvec 0 y] at hb1 hb2
    exact (norm_sub_le _ _).trans ((add_le_add hb1 hb2).trans (le_of_eq (by ring)))
  have htarget : ‖D12 0‖ = ‖deriv (fun w => deriv (fun u => g u w) 0) 0‖ := by
    rw [hg12_eq 0 0]; simp [pt]
  change ‖D12 0‖ ≤ _
  rw [htarget]
  have hinterp := interp_exp (m := 2) (M := 2 * (2 * cauchyBound p L_loc 3)) (r := r) hρ₆ hC₀_nn
    (sliceDecay_pos (R := R) (K := K) hb.base_bound.posJ hb.posL)
    (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (cauchyBound_nonneg p hb.posL 3)))
    fun h hh0 hhρ => by
      have hcont_x : ContinuousOn (fun x =>
          ∫ y in (-h)..h, deriv (fun w => deriv (fun u => g u w) x) y) (Set.Icc (-h) h) := by
        have heq_f : (fun x => ∫ y in (-h)..h, deriv (fun w => deriv (fun u => g u w) x) y) =
            fun x => D1 (pt x h) - D1 (pt x (-h)) := by
          funext x
          have hi : IntervalIntegrable (fun y => D12 (pt x y)) volume (-h) h :=
            (show Continuous (fun y => D12 (pt x y)) from
              hD12_s.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable _ _
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -h) (b := h)
            (fun y _ => hg12_hd x y) hi
          simp_rw [hg12_eq]
          rw [hftc, hg1_eq x h, hg1_eq x (-h)]
        rw [heq_f]
        have hc1 : Continuous (fun x => D1 (pt x h)) :=
          hD1_s.continuous.comp ((continuous_id.smul continuous_const).add continuous_const)
        have hc2 : Continuous (fun x => D1 (pt x (-h))) :=
          hD1_s.continuous.comp ((continuous_id.smul continuous_const).add continuous_const)
        exact (hc1.sub hc2).continuousOn
      have hres := deriv2_of_bound (g := g) (ρ := ρ₆) (δ := C₀ * Real.exp (-sliceDecay R K J₀ L_loc * (r : ℝ)))
        (M := 2 * cauchyBound p L_loc 3) hh0 hhρ
        (mul_nonneg (by norm_num) (cauchyBound_nonneg p hb.posL 3))
        (fun y _ x _ => by rw [hg1_eq x y]; exact hg1_hd x y)
        (fun y _ => by
          have heq : (fun u => deriv (fun z => g z y) u) = fun u => D1 (pt u y) := funext fun u => hg1_eq u y
          rw [heq]
          exact (hD1_s.continuous.comp ((continuous_id.smul continuous_const).add continuous_const)).continuousOn)
        (fun x _ y _ => by rw [hg12_eq x y]; exact hg12_hd x y)
        (fun x _ => by
          have heq : (fun w => deriv (fun z => deriv (fun u => g u z) x) w) = fun w => D12 (pt x w) :=
            funext fun w => hg12_eq x w
          rw [heq]
          exact (hD12_s.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn)
        hcont_x hval hder_x hder_y
      exact hres.trans (le_of_eq (by ring))
  simpa [interpConst, C₀, ρ₆, show (2 : ℝ) + 1 = 3 by norm_num] using hinterp

/-- 3rd-derivative exponential truncation bound between `F.H` and `F.HRegion (ballSet S r)`. -/
theorem diff3_bound {R K d deg S_cap : ℕ} {J₀ C_vol L_loc : ℝ}
    (hb : F.UniformBound R K d deg J₀ C_vol L_loc)
    (e₀ e₁ e₂ e₃ : E) {v₀ v₁ v₂ v₃ : Fin p → ℝ}
    (hv₀ : UnitAxis v₀) (hv₁ : UnitAxis v₁) (hv₂ : UnitAxis v₂) (hv₃ : UnitAxis v₃)
    {S : Finset V} (he₀S : F.edgeSupp e₀ ⊆ S) (hScap : S.card ≤ S_cap) (r : ℕ) :
    ‖Hubbard.Ward.TraceJet.δ (edgeDir e₃ v₃)
        (Hubbard.Ward.TraceJet.δ (edgeDir e₂ v₂)
          (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) (Hubbard.Ward.TraceJet.phi F.H (edgeDir e₀ v₀)))) 0 -
      Hubbard.Ward.TraceJet.δ (edgeDir e₃ v₃)
        (Hubbard.Ward.TraceJet.δ (edgeDir e₂ v₂)
          (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁)
            (Hubbard.Ward.TraceJet.phi (F.HRegion (G.ballSet S r)) (edgeDir e₀ v₀)))) 0‖ ≤
      interpConst R K d p S_cap J₀ C_vol L_loc 3 *
        Real.exp (-(sliceDecay R K J₀ L_loc / 4) * (r : ℝ)) := by
  let U := G.ballSet S r
  have he₀U : F.edgeSupp e₀ ⊆ U := he₀S.trans (G.subset_ballSet S r)
  let e : Fin 3 → E := ![e₁, e₂, e₃]
  let v : Fin 3 → Fin p → ℝ := ![v₁, v₂, v₃]
  have hv : ∀ k : Fin 3, UnitAxis (v k) := fun k => by fin_cases k <;> assumption
  let PF := Hubbard.Ward.TraceJet.phi F.H (edgeDir e₀ v₀)
  let PR := Hubbard.Ward.TraceJet.phi (F.HRegion U) (edgeDir e₀ v₀)
  have hPF_s : ContDiff ℝ ∞ PF :=
    Hubbard.Ward.TraceJet.smooth_phi F.H_smooth F.H_herm _
  have hPR_s : ContDiff ℝ ∞ PR :=
    Hubbard.Ward.TraceJet.smooth_phi (F.HRegion_smooth U) (F.HRegion_herm U) _
  let D : Param E p → Op ι := fun x => PF x - PR x
  let D1 : Param E p → Op ι := fun x =>
    Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) PF x - Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) PR x
  let D12 : Param E p → Op ι := fun x =>
    Hubbard.Ward.TraceJet.δ (edgeDir e₂ v₂) (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) PF) x -
    Hubbard.Ward.TraceJet.δ (edgeDir e₂ v₂) (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) PR) x
  let D123 : Param E p → Op ι := fun x =>
    Hubbard.Ward.TraceJet.δ (edgeDir e₃ v₃)
      (Hubbard.Ward.TraceJet.δ (edgeDir e₂ v₂) (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) PF)) x -
    Hubbard.Ward.TraceJet.δ (edgeDir e₃ v₃)
      (Hubbard.Ward.TraceJet.δ (edgeDir e₂ v₂) (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) PR)) x
  have hD1_s : ContDiff ℝ ∞ D1 :=
    (Hubbard.Ward.TraceJet.smooth hPF_s (edgeDir e₁ v₁)).sub (Hubbard.Ward.TraceJet.smooth hPR_s (edgeDir e₁ v₁))
  have hD12_s : ContDiff ℝ ∞ D12 :=
    (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth hPF_s (edgeDir e₁ v₁)) (edgeDir e₂ v₂)).sub
      (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth hPR_s (edgeDir e₁ v₁)) (edgeDir e₂ v₂))
  have hD123_s : ContDiff ℝ ∞ D123 :=
    (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth hPF_s (edgeDir e₁ v₁)) (edgeDir e₂ v₂)) (edgeDir e₃ v₃)).sub
      (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth hPR_s (edgeDir e₁ v₁)) (edgeDir e₂ v₂)) (edgeDir e₃ v₃))
  let pt : ℝ → ℝ → ℝ → Param E p := fun x y z =>
    x • edgeDir e₁ v₁ + y • edgeDir e₂ v₂ + z • edgeDir e₃ v₃
  let g : ℝ → ℝ → ℝ → Op ι := fun x y z => D (pt x y z)
  have hvec : ∀ x y z : ℝ, param3 e v ![x, y, z] = pt x y z := by
    intro x y z; simp [param3, pt, e, v]
  have hg1_hd : ∀ x y z : ℝ, HasDerivAt (fun u => g u y z) (D1 (pt x y z)) x := by
    intro x y z
    have h1 := hasDerivAt_dir_line hPF_s (edgeDir e₁ v₁) (y • edgeDir e₂ v₂ + z • edgeDir e₃ v₃) x
    have h2 := hasDerivAt_dir_line hPR_s (edgeDir e₁ v₁) (y • edgeDir e₂ v₂ + z • edgeDir e₃ v₃) x
    have hpt : ∀ u, (y • edgeDir e₂ v₂ + z • edgeDir e₃ v₃) + u • edgeDir e₁ v₁ = pt u y z := fun u => by
      simp [pt]; abel
    simpa [Pi.sub_def, g, D, D1, hpt] using h1.sub h2
  have hg1_eq : ∀ x y z : ℝ, deriv (fun u => g u y z) x = D1 (pt x y z) :=
    fun x y z => (hg1_hd x y z).deriv
  have hg12_hd : ∀ x y z : ℝ,
      HasDerivAt (fun w => deriv (fun u => g u w z) x) (D12 (pt x y z)) y := by
    intro x y z
    have hfun : (fun w => deriv (fun u => g u w z) x) = fun w => D1 (pt x w z) :=
      funext fun w => hg1_eq x w z
    rw [hfun]
    have h1 := hasDerivAt_dir_line (Hubbard.Ward.TraceJet.smooth hPF_s (edgeDir e₁ v₁)) (edgeDir e₂ v₂)
      (x • edgeDir e₁ v₁ + z • edgeDir e₃ v₃) y
    have h2 := hasDerivAt_dir_line (Hubbard.Ward.TraceJet.smooth hPR_s (edgeDir e₁ v₁)) (edgeDir e₂ v₂)
      (x • edgeDir e₁ v₁ + z • edgeDir e₃ v₃) y
    have hpt : ∀ w, (x • edgeDir e₁ v₁ + z • edgeDir e₃ v₃) + w • edgeDir e₂ v₂ = pt x w z := fun w => by
      simp [pt]; abel
    simpa [Pi.sub_def, D1, D12, hpt] using h1.sub h2
  have hg12_eq : ∀ x y z : ℝ, deriv (fun w => deriv (fun u => g u w z) x) y = D12 (pt x y z) :=
    fun x y z => (hg12_hd x y z).deriv
  have hg123_hd : ∀ x y z : ℝ,
      HasDerivAt (fun s => deriv (fun w => deriv (fun u => g u w s) x) y) (D123 (pt x y z)) z := by
    intro x y z
    have hfun : (fun s => deriv (fun w => deriv (fun u => g u w s) x) y) = fun s => D12 (pt x y s) :=
      funext fun s => hg12_eq x y s
    rw [hfun]
    have h1 := hasDerivAt_dir_line (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth hPF_s (edgeDir e₁ v₁)) (edgeDir e₂ v₂))
      (edgeDir e₃ v₃) (x • edgeDir e₁ v₁ + y • edgeDir e₂ v₂) z
    have h2 := hasDerivAt_dir_line (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth hPR_s (edgeDir e₁ v₁)) (edgeDir e₂ v₂))
      (edgeDir e₃ v₃) (x • edgeDir e₁ v₁ + y • edgeDir e₂ v₂) z
    simpa [Pi.sub_def, D12, D123, pt] using h1.sub h2
  have hg123_eq : ∀ x y z : ℝ,
      deriv (fun s => deriv (fun w => deriv (fun u => g u w s) x) y) z = D123 (pt x y z) :=
    fun x y z => (hg123_hd x y z).deriv
  let ρ₆ := sliceRadius L_loc / 6
  have hρ₆ : 0 < ρ₆ := div_pos (sliceRadius_pos hb.posL) (by norm_num)
  have hfull := F.slice_deriv_bounds_full hb e₀ hv₀ e hv
  have hreg := F.slice_deriv_bounds_region hb he₀U hv₀ e hv
  let C₀ := qbpTruncConst R K d (effStrength J₀ L_loc) C_vol 1 S_cap * (2 * (p : ℝ) * L_loc)
  have hC₀_nn : 0 ≤ C₀ := by
    dsimp [C₀, qbpTruncConst]
    have h1 := LocalHam.truncConst_nonneg (J := effStrength J₀ L_loc) (R := R) (K := K) (d := d) (S_card := S_cap)
      (by unfold effStrength; linarith [hb.base_bound.posJ, hb.posL]) hb.poly_growth.posC zero_lt_one
    have := qbpExpMoment_nonneg; have := hb.posL; positivity
  have hval : ∀ x ∈ Set.Icc (-ρ₆) ρ₆, ∀ y ∈ Set.Icc (-ρ₆) ρ₆, ∀ z ∈ Set.Icc (-ρ₆) ρ₆,
      ‖g x y z‖ ≤ C₀ * Real.exp (-sliceDecay R K J₀ L_loc * (r : ℝ)) := by
    intro x hx y hy z hz
    have hkx : ∀ k : Fin 3, |(![x, y, z] : Fin 3 → ℝ) k| ≤ sliceRadius L_loc / 5 := by
      intro k; fin_cases k
      · simp only [Matrix.cons_val_zero]; have hx' : |x| ≤ ρ₆ := abs_le.mpr hx; change |x| ≤ _; dsimp [ρ₆] at hx'; linarith [sliceRadius_pos hb.posL]
      · simp only [Matrix.cons_val_one, Matrix.head_cons]; have hy' : |y| ≤ ρ₆ := abs_le.mpr hy; change |y| ≤ _; dsimp [ρ₆] at hy'; linarith [sliceRadius_pos hb.posL]
      · simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; have hz' : |z| ≤ ρ₆ := abs_le.mpr hz; change |z| ≤ _; dsimp [ρ₆] at hz'; linarith [sliceRadius_pos hb.posL]
    have htr := F.slice_truncation_bound hb e₀ hv₀ e hv he₀S r hkx
    rw [hvec x y z] at htr
    have hmono := qbpTruncConst_mono (J := effStrength J₀ L_loc) (R := R) (K := K) (d := d)
      (by unfold effStrength; linarith [hb.base_bound.posJ, hb.posL]) hb.poly_growth.posC zero_lt_one hScap
    refine htr.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact mul_le_mul_of_nonneg_right hmono (by have := hb.posL; positivity)
  have hder_x : ∀ x ∈ Set.Icc (-ρ₆) ρ₆, ∀ y ∈ Set.Icc (-ρ₆) ρ₆, ∀ z ∈ Set.Icc (-ρ₆) ρ₆,
      DifferentiableAt ℝ (fun u => deriv (fun s => deriv (fun w => deriv (fun q => g q w s) u) y) z) x ∧
      ‖deriv (fun u => deriv (fun s => deriv (fun w => deriv (fun q => g q w s) u) y) z) x‖ ≤
        2 * cauchyBound p L_loc 4 := by
    intro x hx y hy z hz
    have hfun : (fun u => deriv (fun s => deriv (fun w => deriv (fun q => g q w s) u) y) z) =
        fun u => D123 (pt u y z) := funext fun u => hg123_eq u y z
    rw [hfun]
    have h1 := hasDerivAt_dir_line
      (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth hPF_s (edgeDir e₁ v₁)) (edgeDir e₂ v₂)) (edgeDir e₃ v₃))
      (edgeDir e₁ v₁) (y • edgeDir e₂ v₂ + z • edgeDir e₃ v₃) x
    have h2 := hasDerivAt_dir_line
      (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth hPR_s (edgeDir e₁ v₁)) (edgeDir e₂ v₂)) (edgeDir e₃ v₃))
      (edgeDir e₁ v₁) (y • edgeDir e₂ v₂ + z • edgeDir e₃ v₃) x
    have hpt : ∀ u, (y • edgeDir e₂ v₂ + z • edgeDir e₃ v₃) + u • edgeDir e₁ v₁ = pt u y z := fun u => by
      simp [pt]; abel
    have hsub := h1.sub h2
    simp only [hpt] at hsub
    refine ⟨hsub.differentiableAt, ?_⟩
    have hdeq := hsub.deriv
    change deriv (fun u => D123 (pt u y z)) x = _ at hdeq
    rw [hdeq]
    have hkx : ∀ k : Fin 3, |(![x, y, z] : Fin 3 → ℝ) k| ≤ sliceRadius L_loc / 6 := by
      intro k; fin_cases k
      · simp only [Matrix.cons_val_zero]; exact abs_le.mpr hx
      · simp only [Matrix.cons_val_one, Matrix.head_cons]; exact abs_le.mpr hy
      · simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; exact abs_le.mpr hz
    have hb1 := hfull.2.2.2.2 0 1 2 0 ![x, y, z] hkx
    have hb2 := hreg.2.2.2.2 0 1 2 0 ![x, y, z] hkx
    rw [hvec x y z] at hb1 hb2
    exact (norm_sub_le _ _).trans ((add_le_add hb1 hb2).trans (le_of_eq (by ring)))
  have hder_y : ∀ y ∈ Set.Icc (-ρ₆) ρ₆, ∀ z ∈ Set.Icc (-ρ₆) ρ₆,
      DifferentiableAt ℝ (fun w => deriv (fun s => deriv (fun q => deriv (fun u => g u q s) 0) w) z) y ∧
      ‖deriv (fun w => deriv (fun s => deriv (fun q => deriv (fun u => g u q s) 0) w) z) y‖ ≤
        2 * cauchyBound p L_loc 4 := by
    intro y hy z hz
    have hfun : (fun w => deriv (fun s => deriv (fun q => deriv (fun u => g u q s) 0) w) z) =
        fun w => D123 (pt 0 w z) := funext fun w => hg123_eq 0 w z
    rw [hfun]
    have h1 := hasDerivAt_dir_line
      (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth hPF_s (edgeDir e₁ v₁)) (edgeDir e₂ v₂)) (edgeDir e₃ v₃))
      (edgeDir e₂ v₂) (z • edgeDir e₃ v₃) y
    have h2 := hasDerivAt_dir_line
      (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth hPR_s (edgeDir e₁ v₁)) (edgeDir e₂ v₂)) (edgeDir e₃ v₃))
      (edgeDir e₂ v₂) (z • edgeDir e₃ v₃) y
    have hpt : ∀ w, z • edgeDir e₃ v₃ + w • edgeDir e₂ v₂ = pt 0 w z := fun w => by
      simp [pt]; abel
    have hsub := h1.sub h2
    simp only [hpt] at hsub
    refine ⟨hsub.differentiableAt, ?_⟩
    have hdeq := hsub.deriv
    change deriv (fun w => D123 (pt 0 w z)) y = _ at hdeq
    rw [hdeq]
    have hkx : ∀ k : Fin 3, |(![0, y, z] : Fin 3 → ℝ) k| ≤ sliceRadius L_loc / 6 := by
      intro k; fin_cases k
      · simp; exact hρ₆.le
      · simp only [Matrix.cons_val_one, Matrix.head_cons]; exact abs_le.mpr hy
      · simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; exact abs_le.mpr hz
    have hb1 := hfull.2.2.2.2 0 1 2 1 ![0, y, z] hkx
    have hb2 := hreg.2.2.2.2 0 1 2 1 ![0, y, z] hkx
    rw [hvec 0 y z] at hb1 hb2
    exact (norm_sub_le _ _).trans ((add_le_add hb1 hb2).trans (le_of_eq (by ring)))
  have hder_z : ∀ z ∈ Set.Icc (-ρ₆) ρ₆,
      DifferentiableAt ℝ (fun s => deriv (fun r => deriv (fun w => deriv (fun u => g u w r) 0) 0) s) z ∧
      ‖deriv (fun s => deriv (fun r => deriv (fun w => deriv (fun u => g u w r) 0) 0) s) z‖ ≤
        2 * cauchyBound p L_loc 4 := by
    intro z hz
    have hfun : (fun s => deriv (fun r => deriv (fun w => deriv (fun u => g u w r) 0) 0) s) =
        fun s => D123 (pt 0 0 s) := funext fun s => hg123_eq 0 0 s
    rw [hfun]
    have h1 := hasDerivAt_dir_line
      (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth hPF_s (edgeDir e₁ v₁)) (edgeDir e₂ v₂)) (edgeDir e₃ v₃))
      (edgeDir e₃ v₃) 0 z
    have h2 := hasDerivAt_dir_line
      (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth hPR_s (edgeDir e₁ v₁)) (edgeDir e₂ v₂)) (edgeDir e₃ v₃))
      (edgeDir e₃ v₃) 0 z
    have hsub := h1.sub h2
    have hpt : ∀ s, (0 : Param E p) + s • edgeDir e₃ v₃ = pt 0 0 s := fun s => by simp [pt]
    simp only [hpt] at hsub
    refine ⟨hsub.differentiableAt, ?_⟩
    have hdeq := hsub.deriv
    change deriv (fun s => D123 (pt 0 0 s)) z = _ at hdeq
    rw [hdeq]
    have hkx : ∀ k : Fin 3, |(![0, 0, z] : Fin 3 → ℝ) k| ≤ sliceRadius L_loc / 6 := by
      intro k; fin_cases k
      · simp; exact hρ₆.le
      · simp; exact hρ₆.le
      · simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; exact abs_le.mpr hz
    have hb1 := hfull.2.2.2.2 0 1 2 2 ![0, 0, z] hkx
    have hb2 := hreg.2.2.2.2 0 1 2 2 ![0, 0, z] hkx
    rw [hvec 0 0 z] at hb1 hb2
    exact (norm_sub_le _ _).trans ((add_le_add hb1 hb2).trans (le_of_eq (by ring)))
  have htarget : ‖D123 0‖ = ‖deriv (fun s => deriv (fun w => deriv (fun u => g u w s) 0) 0) 0‖ := by
    rw [hg123_eq 0 0 0]; simp [pt]
  change ‖D123 0‖ ≤ _
  rw [htarget]
  have hinterp := interp_exp (m := 3) (M := 3 * (2 * cauchyBound p L_loc 4)) (r := r) hρ₆ hC₀_nn
    (sliceDecay_pos (R := R) (K := K) hb.base_bound.posJ hb.posL)
    (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (cauchyBound_nonneg p hb.posL 4)))
    fun h hh0 hhρ => by
      have hint_z : ∀ x y : ℝ, (∫ z in (-h)..h, deriv (fun s => deriv (fun w => deriv (fun u => g u w s) x) y) z) =
          D12 (pt x y h) - D12 (pt x y (-h)) := fun x y => by
        have hi : IntervalIntegrable (fun z => D123 (pt x y z)) volume (-h) h :=
          (show Continuous (fun z => D123 (pt x y z)) from
            hD123_s.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable _ _
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -h) (b := h)
          (fun z _ => hg123_hd x y z) hi
        simp_rw [hg123_eq]
        rw [hftc, hg12_eq x y h, hg12_eq x y (-h)]
      have hcont_y : ∀ x ∈ Set.Icc (-h) h, ContinuousOn (fun y =>
          ∫ z in (-h)..h, deriv (fun s => deriv (fun w => deriv (fun u => g u w s) x) y) z) (Set.Icc (-h) h) := by
        intro x _
        simp_rw [hint_z x]
        have hc1 : Continuous (fun y => D12 (pt x y h)) :=
          hD12_s.continuous.comp ((continuous_const.add (continuous_id.smul continuous_const)).add continuous_const)
        have hc2 : Continuous (fun y => D12 (pt x y (-h))) :=
          hD12_s.continuous.comp ((continuous_const.add (continuous_id.smul continuous_const)).add continuous_const)
        exact (hc1.sub hc2).continuousOn
      have hcont_x : ContinuousOn (fun x => ∫ y in (-h)..h, ∫ z in (-h)..h,
          deriv (fun s => deriv (fun w => deriv (fun u => g u w s) x) y) z) (Set.Icc (-h) h) := by
        have heq_x : (fun x => ∫ y in (-h)..h, ∫ z in (-h)..h,
              deriv (fun s => deriv (fun w => deriv (fun u => g u w s) x) y) z) =
            fun x => (D1 (pt x h h) - D1 (pt x (-h) h)) - (D1 (pt x h (-h)) - D1 (pt x (-h) (-h))) := by
          funext x
          simp_rw [hint_z x]
          have hiA : IntervalIntegrable (fun y => D12 (pt x y h)) volume (-h) h :=
            (hD12_s.continuous.comp ((continuous_const.add (continuous_id.smul continuous_const)).add continuous_const)).intervalIntegrable (-h) h
          have hiB : IntervalIntegrable (fun y => D12 (pt x y (-h))) volume (-h) h :=
            (hD12_s.continuous.comp ((continuous_const.add (continuous_id.smul continuous_const)).add continuous_const)).intervalIntegrable (-h) h
          have hftcA := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -h) (b := h)
            (fun y _ => hg12_hd x y h) hiA
          have hftcB := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -h) (b := h)
            (fun y _ => hg12_hd x y (-h)) hiB
          rw [intervalIntegral.integral_sub hiA hiB]
          rw [hftcA, hftcB, hg1_eq x h h, hg1_eq x (-h) h, hg1_eq x h (-h), hg1_eq x (-h) (-h)]
        rw [heq_x]
        have hcp : ∀ y z : ℝ, Continuous (fun x => D1 (pt x y z)) := fun y z =>
          hD1_s.continuous.comp (((continuous_id.smul continuous_const).add continuous_const).add continuous_const)
        exact (((hcp h h).sub (hcp (-h) h)).sub ((hcp h (-h)).sub (hcp (-h) (-h)))).continuousOn
      have hres := deriv3_of_bound (g := g) (ρ := ρ₆)
        (δ := C₀ * Real.exp (-sliceDecay R K J₀ L_loc * (r : ℝ)))
        (M := 2 * cauchyBound p L_loc 4) hh0 hhρ
        (mul_nonneg (by norm_num) (cauchyBound_nonneg p hb.posL 4))
        (fun y _ z _ x _ => by rw [hg1_eq x y z]; exact hg1_hd x y z)
        (fun y _ z _ => by
          have heq : (fun u => deriv (fun q => g q y z) u) = fun u => D1 (pt u y z) :=
            funext fun u => hg1_eq u y z
          rw [heq]
          exact (hD1_s.continuous.comp (((continuous_id.smul continuous_const).add continuous_const).add continuous_const)).continuousOn)
        (fun x _ z _ y _ => by rw [hg12_eq x y z]; exact hg12_hd x y z)
        (fun x _ z _ => by
          have heq : (fun w => deriv (fun q => deriv (fun u => g u q z) x) w) = fun w => D12 (pt x w z) :=
            funext fun w => hg12_eq x w z
          rw [heq]
          exact (hD12_s.continuous.comp ((continuous_const.add (continuous_id.smul continuous_const)).add continuous_const)).continuousOn)
        (fun x _ y _ z _ => by rw [hg123_eq x y z]; exact hg123_hd x y z)
        (fun x _ y _ => by
          have heq : (fun s => deriv (fun q => deriv (fun w => deriv (fun u => g u w q) x) y) s) =
              fun s => D123 (pt x y s) := funext fun s => hg123_eq x y s
          rw [heq]
          exact (hD123_s.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn)
        hcont_y hcont_x hval hder_x hder_y hder_z
      exact hres.trans (le_of_eq (by ring))
  simpa [interpConst, C₀, ρ₆, show (3 : ℝ) + 1 = 4 by norm_num] using hinterp

end SliceDerivatives

section RegionVanishing

theorem phi_region_mem_alg {U : Finset V} {e₀ : E} (he₀U : F.edgeSupp e₀ ⊆ U)
    (v₀ : Fin p → ℝ) (x : Param E p) :
    Hubbard.Ward.TraceJet.phi (F.HRegion U) (edgeDir e₀ v₀) x ∈ LA.alg U := by
  rw [phi_eq_qbpInt (F.HRegion_smooth U) (F.HRegion_herm U), F.delta_HRegion_eq he₀U]
  exact qbpInt_mem_subalgebra (LA.alg U) (F.HRegion_herm U x) (F.HRegion_mem U x)
    (LA.mono he₀U (F.edgeDeriv_mem_alg e₀ v₀ _))

theorem delta1_region_mem_alg {U : Finset V} {e₀ : E} (he₀U : F.edgeSupp e₀ ⊆ U)
    (v₀ : Fin p → ℝ) (u x : Param E p) :
    Hubbard.Ward.TraceJet.δ u (Hubbard.Ward.TraceJet.phi (F.HRegion U) (edgeDir e₀ v₀)) x ∈ LA.alg U :=
  fderiv_mem_subalgebra (LA.alg U)
    ((Hubbard.Ward.TraceJet.smooth_phi (F.HRegion_smooth U) (F.HRegion_herm U) _).differentiable (by simp) x)
    (F.phi_region_mem_alg he₀U v₀) u

theorem phi_region_const_along {U : Finset V} {e₀ e' : E}
    (he₀U : F.edgeSupp e₀ ⊆ U) (he'U : ¬ F.edgeSupp e' ⊆ U)
    (v₀ v' : Fin p → ℝ) (x : Param E p) (s : ℝ) :
    Hubbard.Ward.TraceJet.phi (F.HRegion U) (edgeDir e₀ v₀) (x + s • edgeDir e' v') =
      Hubbard.Ward.TraceJet.phi (F.HRegion U) (edgeDir e₀ v₀) x := by
  have hne : e' ≠ e₀ := fun h => he'U (h ▸ he₀U)
  rw [phi_eq_qbpInt (F.HRegion_smooth U) (F.HRegion_herm U),
    phi_eq_qbpInt (F.HRegion_smooth U) (F.HRegion_herm U),
    F.delta_HRegion_eq he₀U, F.delta_HRegion_eq he₀U]
  have hH : F.HRegion U (x + s • edgeDir e' v') = F.HRegion U x := by
    unfold HRegion
    congr 1
    refine Finset.sum_congr rfl fun e he => ?_
    have hee' : e ≠ e' := fun h => he'U (h ▸ (Finset.mem_filter.mp he).2)
    simp [edgeDir, Pi.single_eq_of_ne hee']
  have hxe₀ : (x + s • edgeDir e' v') e₀ = x e₀ := by
    simp [edgeDir, Pi.single_eq_of_ne hne.symm]
  rw [hH, hxe₀]

theorem delta_const_along_eq_zero {f : Param E p → Op ι} (hf : ContDiff ℝ ∞ f)
    {u : Param E p} (hconst : ∀ (x : Param E p) (s : ℝ), f (x + s • u) = f x) (x : Param E p) :
    Hubbard.Ward.TraceJet.δ u f x = 0 := by
  have hd := hasDerivAt_dir_line hf u x 0
  simp only [zero_smul, add_zero] at hd
  have heq : (fun t : ℝ => f (x + t • u)) = fun _ => f x := funext (hconst x)
  rw [heq] at hd
  exact hd.unique (hasDerivAt_const (0 : ℝ) (f x))

theorem delta_comm_const_along {f : Param E p → Op ι} (hf : ContDiff ℝ ∞ f)
    {u w : Param E p} (hconst : ∀ (x : Param E p) (s : ℝ), f (x + s • u) = f x) (x : Param E p) (s : ℝ) :
    Hubbard.Ward.TraceJet.δ w f (x + s • u) = Hubbard.Ward.TraceJet.δ w f x := by
  have hd1 := hasDerivAt_dir_line hf w (x + s • u) 0
  have hd2 := hasDerivAt_dir_line hf w x 0
  simp only [zero_smul, add_zero] at hd1 hd2
  have heq : (fun t : ℝ => f ((x + s • u) + t • w)) = fun t : ℝ => f (x + t • w) := by
    funext t
    rw [show (x + s • u) + t • w = (x + t • w) + s • u by abel, hconst]
  rw [heq] at hd1
  exact hd1.unique hd2

theorem delta1_region_eq_zero {U : Finset V} {e₀ e₁ : E}
    (he₀U : F.edgeSupp e₀ ⊆ U) (he₁U : ¬ F.edgeSupp e₁ ⊆ U)
    (v₀ v₁ : Fin p → ℝ) (x : Param E p) :
    Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁)
      (Hubbard.Ward.TraceJet.phi (F.HRegion U) (edgeDir e₀ v₀)) x = 0 :=
  delta_const_along_eq_zero
    (Hubbard.Ward.TraceJet.smooth_phi (F.HRegion_smooth U) (F.HRegion_herm U) _)
    (F.phi_region_const_along he₀U he₁U v₀ v₁) x

theorem delta2_region_eq_zero {U : Finset V} {e₀ e₁ e₂ : E}
    (he₀U : F.edgeSupp e₀ ⊆ U) (hout : ¬ F.edgeSupp e₁ ⊆ U ∨ ¬ F.edgeSupp e₂ ⊆ U)
    (v₀ v₁ v₂ : Fin p → ℝ) (x : Param E p) :
    Hubbard.Ward.TraceJet.δ (edgeDir e₂ v₂)
      (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁)
        (Hubbard.Ward.TraceJet.phi (F.HRegion U) (edgeDir e₀ v₀))) x = 0 := by
  have hP := Hubbard.Ward.TraceJet.smooth_phi (F.HRegion_smooth U) (F.HRegion_herm U) (edgeDir e₀ v₀)
  rcases hout with h1 | h2
  · have hzero : Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁)
        (Hubbard.Ward.TraceJet.phi (F.HRegion U) (edgeDir e₀ v₀)) = fun _ => 0 :=
      funext fun y => F.delta1_region_eq_zero he₀U h1 v₀ v₁ y
    rw [hzero, Hubbard.Ward.TraceJet.delta_const]
    rfl
  · exact delta_const_along_eq_zero (Hubbard.Ward.TraceJet.smooth hP _)
      (fun y s => delta_comm_const_along hP (F.phi_region_const_along he₀U h2 v₀ v₂) y s) x

theorem delta3_region_eq_zero {U : Finset V} {e₀ e₁ e₂ e₃ : E}
    (he₀U : F.edgeSupp e₀ ⊆ U)
    (hout : ¬ F.edgeSupp e₁ ⊆ U ∨ ¬ F.edgeSupp e₂ ⊆ U ∨ ¬ F.edgeSupp e₃ ⊆ U)
    (v₀ v₁ v₂ v₃ : Fin p → ℝ) (x : Param E p) :
    Hubbard.Ward.TraceJet.δ (edgeDir e₃ v₃)
      (Hubbard.Ward.TraceJet.δ (edgeDir e₂ v₂)
        (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁)
          (Hubbard.Ward.TraceJet.phi (F.HRegion U) (edgeDir e₀ v₀)))) x = 0 := by
  have hP := Hubbard.Ward.TraceJet.smooth_phi (F.HRegion_smooth U) (F.HRegion_herm U) (edgeDir e₀ v₀)
  rcases hout with h1 | h2 | h3
  · have hzero : Hubbard.Ward.TraceJet.δ (edgeDir e₂ v₂)
        (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁)
          (Hubbard.Ward.TraceJet.phi (F.HRegion U) (edgeDir e₀ v₀))) = fun _ => 0 :=
      funext fun y => F.delta2_region_eq_zero he₀U (Or.inl h1) v₀ v₁ v₂ y
    rw [hzero, Hubbard.Ward.TraceJet.delta_const]; rfl
  · have hzero : Hubbard.Ward.TraceJet.δ (edgeDir e₂ v₂)
        (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁)
          (Hubbard.Ward.TraceJet.phi (F.HRegion U) (edgeDir e₀ v₀))) = fun _ => 0 :=
      funext fun y => F.delta2_region_eq_zero he₀U (Or.inr h2) v₀ v₁ v₂ y
    rw [hzero, Hubbard.Ward.TraceJet.delta_const]; rfl
  · have hconst1 : ∀ y s,
        Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁)
          (Hubbard.Ward.TraceJet.phi (F.HRegion U) (edgeDir e₀ v₀)) (y + s • edgeDir e₃ v₃) =
        Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁)
          (Hubbard.Ward.TraceJet.phi (F.HRegion U) (edgeDir e₀ v₀)) y :=
      fun y s => delta_comm_const_along hP (F.phi_region_const_along he₀U h3 v₀ v₃) y s
    exact delta_const_along_eq_zero
      (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth hP _) _)
      (fun y s => delta_comm_const_along (Hubbard.Ward.TraceJet.smooth hP _) hconst1 y s) x

end RegionVanishing

section LocalizationTheorems

/-- Volume-independent 0th-order QBP localization (`QuasiLocal` on `F.edgeSupp e₀`). -/
def C0Loc (R K d p : ℕ) (J₀ C_vol L_loc : ℝ) : ℝ :=
  max (cauchyBound p L_loc 0 * Real.exp (sliceDecay R K J₀ L_loc * (R : ℝ)))
    (qbpTruncConst R K d (effStrength J₀ L_loc) C_vol 1 K * (2 * (p : ℝ) * L_loc))

theorem phi0_quasiLocal {R K d deg : ℕ} {J₀ C_vol L_loc : ℝ}
    (hb : F.UniformBound R K d deg J₀ C_vol L_loc)
    (e₀ : E) {v₀ : Fin p → ℝ} (hv₀ : UnitAxis v₀) :
    QuasiLocal G LA (F.edgeSupp e₀) (Hubbard.Ward.TraceJet.phi F.H (edgeDir e₀ v₀) 0)
      (C0Loc R K d p J₀ C_vol L_loc) (sliceDecay R K J₀ L_loc) := by
  have hc0 := sliceDecay_pos (R := R) (K := K) hb.base_bound.posJ hb.posL
  have hCnn : 0 ≤ C0Loc R K d p J₀ C_vol L_loc := by
    refine le_max_of_le_left ?_
    exact mul_nonneg (cauchyBound_nonneg p hb.posL 0) (Real.exp_pos _).le
  refine ⟨hCnn, hc0.le, ?_, ?_⟩
  · have hfull := F.slice_deriv_bounds_full hb e₀ hv₀ ![e₀, e₀, e₀] (v := ![v₀, v₀, v₀]) (fun k => by fin_cases k <;> exact hv₀)
    have h0 := hfull.1 0 (fun k => by simp; exact div_nonneg (sliceRadius_pos hb.posL).le (by norm_num))
    have hp0 : param3 ![e₀, e₀, e₀] ![v₀, v₀, v₀] 0 = 0 := by simp [param3]
    rw [hp0] at h0
    have hd : (G.diam (F.edgeSupp e₀) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hb.edge_diam e₀
    have hexp : 1 ≤ Real.exp (sliceDecay R K J₀ L_loc * (R : ℝ)) *
        Real.exp (-sliceDecay R K J₀ L_loc * (G.diam (F.edgeSupp e₀) : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc ‖Hubbard.Ward.TraceJet.phi F.H (edgeDir e₀ v₀) 0‖
        ≤ cauchyBound p L_loc 0 * 1 := by rw [mul_one]; exact h0
      _ ≤ cauchyBound p L_loc 0 * (Real.exp (sliceDecay R K J₀ L_loc * (R : ℝ)) *
            Real.exp (-sliceDecay R K J₀ L_loc * (G.diam (F.edgeSupp e₀) : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp (cauchyBound_nonneg p hb.posL 0)
      _ = (cauchyBound p L_loc 0 * Real.exp (sliceDecay R K J₀ L_loc * (R : ℝ))) *
            Real.exp (-sliceDecay R K J₀ L_loc * (G.diam (F.edgeSupp e₀) : ℝ)) := by ring
      _ ≤ C0Loc R K d p J₀ C_vol L_loc *
            Real.exp (-sliceDecay R K J₀ L_loc * (G.diam (F.edgeSupp e₀) : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · intro r
    refine ⟨Hubbard.Ward.TraceJet.phi (F.HRegion (G.ballSet (F.edgeSupp e₀) r)) (edgeDir e₀ v₀) 0,
      F.phi_region_mem_alg (G.subset_ballSet _ r) v₀ 0, ?_⟩
    have htr := F.slice_truncation_bound hb e₀ hv₀ ![e₀, e₀, e₀] (v := ![v₀, v₀, v₀])
      (fun k => by fin_cases k <;> exact hv₀) Subset.rfl r (t := 0)
      (fun k => by simp; exact div_nonneg (sliceRadius_pos hb.posL).le (by norm_num))
    have hp0 : param3 ![e₀, e₀, e₀] ![v₀, v₀, v₀] 0 = 0 := by simp [param3]
    rw [hp0] at htr
    have hmono := qbpTruncConst_mono (J := effStrength J₀ L_loc) (R := R) (K := K) (d := d)
      (by unfold effStrength; linarith [hb.base_bound.posJ, hb.posL]) hb.poly_growth.posC zero_lt_one
      (hb.edge_card e₀)
    refine htr.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact (mul_le_mul_of_nonneg_right hmono (by have := hb.posL; positivity)).trans (le_max_right _ _)

/-- Volume-independent 1st-derivative QBP localization (`QuasiLocal` on `edgeSupp e₀ ∪ edgeSupp e₁`). -/
def C1Loc (R K d p : ℕ) (J₀ C_vol L_loc : ℝ) : ℝ :=
  let c₁ := sliceDecay R K J₀ L_loc / 2
  max (cauchyBound p L_loc 1 * Real.exp (c₁ * (2 * (R : ℝ) + 2)))
    (interpConst R K d p (2 * K) J₀ C_vol L_loc 1 * Real.exp (c₁ * (2 * (R : ℝ) + 2)))

theorem phi1_quasiLocal {R K d deg : ℕ} {J₀ C_vol L_loc : ℝ}
    (hb : F.UniformBound R K d deg J₀ C_vol L_loc)
    (e₀ e₁ : E) {v₀ v₁ : Fin p → ℝ} (hv₀ : UnitAxis v₀) (hv₁ : UnitAxis v₁) :
    QuasiLocal G LA (F.edgeSupp e₀ ∪ F.edgeSupp e₁)
      (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) (Hubbard.Ward.TraceJet.phi F.H (edgeDir e₀ v₀)) 0)
      (C1Loc R K d p J₀ C_vol L_loc) (sliceDecay R K J₀ L_loc / 2) := by
  let c₀ := sliceDecay R K J₀ L_loc
  have hc0 : 0 < c₀ := sliceDecay_pos hb.base_bound.posJ hb.posL
  let c₁ := c₀ / 2
  have hc1 : 0 < c₁ := half_pos hc0
  have hCnn : 0 ≤ C1Loc R K d p J₀ C_vol L_loc := by
    refine le_max_of_le_left ?_
    exact mul_nonneg (cauchyBound_nonneg p hb.posL 1) (Real.exp_pos _).le
  refine ⟨hCnn, hc1.le, ?_, ?_⟩
  · let D := G.diam (F.edgeSupp e₀ ∪ F.edgeSupp e₁)
    by_cases hsmall : D ≤ 2 * R + 1
    · have hfull := F.slice_deriv_bounds_full hb e₀ hv₀ ![e₁, e₁, e₁] (v := ![v₁, v₁, v₁])
        (fun k => by fin_cases k <;> exact hv₁)
      have h1 := hfull.2.1 0 0 (fun k => by simp; exact div_nonneg (sliceRadius_pos hb.posL).le (by norm_num))
      have hp0 : param3 ![e₁, e₁, e₁] ![v₁, v₁, v₁] 0 = 0 := by simp [param3]
      rw [hp0] at h1
      have hD' : (D : ℝ) ≤ 2 * (R : ℝ) + 2 := by exact_mod_cast (show D ≤ 2 * R + 2 by omega)
      have hexp : 1 ≤ Real.exp (c₁ * (2 * (R : ℝ) + 2)) * Real.exp (-c₁ * (D : ℝ)) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      calc ‖Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) (Hubbard.Ward.TraceJet.phi F.H (edgeDir e₀ v₀)) 0‖
          ≤ cauchyBound p L_loc 1 * 1 := by rw [mul_one]; exact h1
        _ ≤ cauchyBound p L_loc 1 * (Real.exp (c₁ * (2 * (R : ℝ) + 2)) * Real.exp (-c₁ * (D : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp (cauchyBound_nonneg p hb.posL 1)
        _ = (cauchyBound p L_loc 1 * Real.exp (c₁ * (2 * (R : ℝ) + 2))) * Real.exp (-c₁ * (D : ℝ)) := by ring
        _ ≤ C1Loc R K d p J₀ C_vol L_loc * Real.exp (-c₁ * (D : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · have hne0 : (F.edgeSupp e₀).Nonempty := ⟨F.anchor e₀, F.anchor_mem e₀⟩
      have hne1 : (F.edgeSupp e₁).Nonempty := ⟨F.anchor e₁, F.anchor_mem e₁⟩
      have htri := G.diam_union_le hne0 hne1
      have hd0 := hb.edge_diam e₀
      have hd1 := hb.edge_diam e₁
      have hsep : 2 ≤ G.distSet (F.edgeSupp e₀) (F.edgeSupp e₁) := by omega
      let r : ℕ := G.distSet (F.edgeSupp e₀) (F.edgeSupp e₁) - 1
      have hout : ¬ F.edgeSupp e₁ ⊆ G.ballSet (F.edgeSupp e₀) r := by
        intro hsub
        have hy := G.mem_ballSet.mp (hsub (F.anchor_mem e₁))
        obtain ⟨x, hx, hxd⟩ := hy
        have hle := G.distSet_le hx (F.anchor_mem e₁)
        omega
      have hzero := F.delta1_region_eq_zero (G.subset_ballSet (F.edgeSupp e₀) r) hout v₀ v₁ 0
      have hScard : (F.edgeSupp e₀).card ≤ 2 * K := (hb.edge_card e₀).trans (by omega)
      have hdiff := F.diff1_bound hb e₀ e₁ hv₀ hv₁ Subset.rfl hScard r
      rw [hzero, sub_zero] at hdiff
      have hDr : (D : ℝ) ≤ (r : ℝ) + (2 * (R : ℝ) + 2) := by
        have : D ≤ r + (2 * R + 2) := by omega
        exact_mod_cast this
      have hexp : Real.exp (-c₁ * (r : ℝ)) ≤
          Real.exp (c₁ * (2 * (R : ℝ) + 2)) * Real.exp (-c₁ * (D : ℝ)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      have hi_nn := interpConst_nonneg (R := R) (K := K) (d := d) (p := p) (S_cap := 2 * K) (m := 1)
        hb.base_bound.posJ hb.poly_growth.posC hb.posL
      refine hdiff.trans ?_
      calc interpConst R K d p (2 * K) J₀ C_vol L_loc 1 * Real.exp (-c₁ * (r : ℝ))
          ≤ interpConst R K d p (2 * K) J₀ C_vol L_loc 1 *
              (Real.exp (c₁ * (2 * (R : ℝ) + 2)) * Real.exp (-c₁ * (D : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp hi_nn
        _ = (interpConst R K d p (2 * K) J₀ C_vol L_loc 1 * Real.exp (c₁ * (2 * (R : ℝ) + 2))) *
              Real.exp (-c₁ * (D : ℝ)) := by ring
        _ ≤ C1Loc R K d p J₀ C_vol L_loc * Real.exp (-c₁ * (D : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · intro r
    let S := F.edgeSupp e₀ ∪ F.edgeSupp e₁
    have hScard : S.card ≤ 2 * K :=
      (Finset.card_union_le _ _).trans (by have := hb.edge_card e₀; have := hb.edge_card e₁; omega)
    refine ⟨Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁)
        (Hubbard.Ward.TraceJet.phi (F.HRegion (G.ballSet S r)) (edgeDir e₀ v₀)) 0,
      F.delta1_region_mem_alg (Finset.subset_union_left.trans (G.subset_ballSet S r)) v₀ _ 0, ?_⟩
    have hdiff := F.diff1_bound hb e₀ e₁ hv₀ hv₁ Finset.subset_union_left hScard r
    have hle1 : 1 ≤ Real.exp (c₁ * (2 * (R : ℝ) + 2)) :=
      Real.one_le_exp (by positivity)
    have hi_nn := interpConst_nonneg (R := R) (K := K) (d := d) (p := p) (S_cap := 2 * K) (m := 1)
      hb.base_bound.posJ hb.poly_growth.posC hb.posL
    refine hdiff.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    calc interpConst R K d p (2 * K) J₀ C_vol L_loc 1
        = interpConst R K d p (2 * K) J₀ C_vol L_loc 1 * 1 := (mul_one _).symm
      _ ≤ interpConst R K d p (2 * K) J₀ C_vol L_loc 1 * Real.exp (c₁ * (2 * (R : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hle1 hi_nn
      _ ≤ C1Loc R K d p J₀ C_vol L_loc := le_max_right _ _

/-- Anchor-set diameter lower bound from edge-support union diameter. -/
private theorem diam_anchors_ge {R : ℕ} (hedge : ∀ e : E, G.diam (F.edgeSupp e) ≤ R)
    (T : Finset E) :
    G.diam (T.biUnion F.edgeSupp) ≤ G.diam (T.image F.anchor) + 2 * R := by
  rw [G.diam_le_iff]
  intro u hu v hv
  obtain ⟨e₁, he₁T, hu₁⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨e₂, he₂T, hv₂⟩ := Finset.mem_biUnion.mp hv
  have h1 : G.dist u (F.anchor e₁) ≤ R :=
    (G.dist_le_diam hu₁ (F.anchor_mem e₁)).trans (hedge e₁)
  have h2 : G.dist (F.anchor e₁) (F.anchor e₂) ≤ G.diam (T.image F.anchor) :=
    G.dist_le_diam (Finset.mem_image_of_mem _ he₁T) (Finset.mem_image_of_mem _ he₂T)
  have h3 : G.dist (F.anchor e₂) v ≤ R :=
    (G.dist_le_diam (F.anchor_mem e₂) hv₂).trans (hedge e₂)
  have ht1 := G.dist_triangle u (F.anchor e₁) v
  have ht2 := G.dist_triangle (F.anchor e₁) (F.anchor e₂) v
  omega

/-- General cut-based exponential diameter decay for `k`-edge sets (`k = 3, 4`). -/
private theorem cut_region_of_diam {R K : ℕ}
    (hdiam : ∀ e : E, G.diam (F.edgeSupp e) ≤ R)
    (hcard : ∀ e : E, (F.edgeSupp e).card ≤ K)
    {T : Finset E} {e₀ : E} (he₀T : e₀ ∈ T) {m : ℕ} (hTm : T.card ≤ m + 1) (hm : 1 ≤ m)
    (hDlarge : m * (2 * R + 1) + 2 * R < G.diam (T.biUnion F.edgeSupp)) :
    let D := G.diam (T.biUnion F.edgeSupp)
    let r : ℕ := (D - 2 * R - 1) / m - 2 * R - 1
    ∃ S : Finset V, F.edgeSupp e₀ ⊆ S ∧ S.card ≤ (m + 1) * K ∧
      ∃ e' ∈ T, e' ≠ e₀ ∧ ¬ F.edgeSupp e' ⊆ G.ballSet S r := by
  intro D r
  let A := T.image F.anchor
  have hAcard : A.card ≤ m + 1 := Finset.card_image_le.trans hTm
  have hA_diam : D ≤ G.diam A + 2 * R := F.diam_anchors_ge hdiam T
  let δ : ℕ := (D - 2 * R - 1) / m
  have hδ_lt : (A.card - 1) * δ < G.diam A := by
    have h1 : A.card - 1 ≤ m := by omega
    have h2 : (A.card - 1) * δ ≤ m * δ := Nat.mul_le_mul_right δ h1
    have h3 : m * δ ≤ D - 2 * R - 1 := Nat.mul_div_le (D - 2 * R - 1) m
    omega
  obtain ⟨S₁, S₂, haS₁, ⟨v₂, hv₂S₂⟩, hdisj, hunion, hsep⟩ :=
    G.exists_cut_of_diam (Finset.mem_image_of_mem F.anchor he₀T) hδ_lt
  let T₁ := T.filter fun e => F.anchor e ∈ S₁
  let S := T₁.biUnion F.edgeSupp
  have he₀T₁ : e₀ ∈ T₁ := Finset.mem_filter.mpr ⟨he₀T, haS₁⟩
  have he₀S : F.edgeSupp e₀ ⊆ S := Finset.subset_biUnion_of_mem F.edgeSupp he₀T₁
  have hScard : S.card ≤ (m + 1) * K := by
    calc S.card ≤ ∑ e ∈ T₁, (F.edgeSupp e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ T₁, K := Finset.sum_le_sum fun e _ => hcard e
      _ = T₁.card * K := by simp
      _ ≤ (m + 1) * K := Nat.mul_le_mul_right K ((Finset.card_le_card (Finset.filter_subset _ _)).trans hTm)
  have hv₂A : v₂ ∈ A := by change v₂ ∈ T.image F.anchor; rw [← hunion]; exact Finset.mem_union_right _ hv₂S₂
  obtain ⟨e', he'T, he'anch⟩ := Finset.mem_image.mp hv₂A
  have hne : e' ≠ e₀ := by
    intro h; subst h
    exact Finset.disjoint_left.mp hdisj haS₁ (he'anch ▸ hv₂S₂)
  have hout : ¬ F.edgeSupp e' ⊆ G.ballSet S r := by
    intro hsub
    have hm' := G.mem_ballSet.mp (hsub (F.anchor_mem e'))
    obtain ⟨w, hwS, hwd⟩ := hm'
    obtain ⟨e₁, he₁T₁, hwe₁⟩ := Finset.mem_biUnion.mp hwS
    have ha₁ : F.anchor e₁ ∈ S₁ := (Finset.mem_filter.mp he₁T₁).2
    have hgt : δ < G.dist (F.anchor e₁) (F.anchor e') := he'anch ▸ hsep _ ha₁ _ hv₂S₂
    have htri := G.dist_triangle (F.anchor e₁) w (F.anchor e')
    have hw1 : G.dist (F.anchor e₁) w ≤ R :=
      (G.dist_le_diam (F.anchor_mem e₁) hwe₁).trans (hdiam e₁)
    have hδ_big : 2 * R + 1 ≤ δ := by
      have h1 : m * (2 * R + 1) ≤ D - 2 * R - 1 := by omega
      exact (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by rw [mul_comm]; exact h1)
    omega
  exact ⟨S, he₀S, hScard, e', he'T, hne, hout⟩

/-- Volume-independent 2nd-derivative QBP exponential diameter bound (`k = 3`). -/
def C2Loc (R K d p : ℕ) (J₀ C_vol L_loc : ℝ) : ℝ :=
  let c₂ := sliceDecay R K J₀ L_loc / 6
  let shift := 6 * (R : ℝ) + 6
  max (cauchyBound p L_loc 2 * Real.exp (c₂ * shift))
    (interpConst R K d p (3 * K) J₀ C_vol L_loc 2 * Real.exp (c₂ * shift))

theorem phi2_diam_bound {R K d deg : ℕ} {J₀ C_vol L_loc : ℝ}
    (hb : F.UniformBound R K d deg J₀ C_vol L_loc)
    (e₀ e₁ e₂ : E) {v₀ v₁ v₂ : Fin p → ℝ}
    (hv₀ : UnitAxis v₀) (hv₁ : UnitAxis v₁) (hv₂ : UnitAxis v₂) :
    ‖Hubbard.Ward.TraceJet.δ (edgeDir e₂ v₂)
        (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) (Hubbard.Ward.TraceJet.phi F.H (edgeDir e₀ v₀))) 0‖ ≤
      C2Loc R K d p J₀ C_vol L_loc *
        Real.exp (-(sliceDecay R K J₀ L_loc / 6) *
          (G.diam (F.edgeSupp e₀ ∪ F.edgeSupp e₁ ∪ F.edgeSupp e₂) : ℝ)) := by
  let c₀ := sliceDecay R K J₀ L_loc
  have hc0 : 0 < c₀ := sliceDecay_pos hb.base_bound.posJ hb.posL
  let c₂ := c₀ / 6
  have hc2 : 0 < c₂ := div_pos hc0 (by norm_num)
  let shift : ℝ := 6 * (R : ℝ) + 6
  let T : Finset E := {e₀, e₁, e₂}
  have hbiU : T.biUnion F.edgeSupp = F.edgeSupp e₀ ∪ F.edgeSupp e₁ ∪ F.edgeSupp e₂ := by
    ext v; simp [T, or_assoc]
  let D := G.diam (F.edgeSupp e₀ ∪ F.edgeSupp e₁ ∪ F.edgeSupp e₂)
  by_cases hsmall : D ≤ 6 * R + 2
  · have hfull := F.slice_deriv_bounds_full hb e₀ hv₀ ![e₁, e₂, e₂] (v := ![v₁, v₂, v₂])
      (fun k => by fin_cases k <;> assumption)
    have h2 := hfull.2.2.1 0 1 0
      (fun k => by simp; exact div_nonneg (sliceRadius_pos hb.posL).le (by norm_num))
    have hp0 : param3 ![e₁, e₂, e₂] ![v₁, v₂, v₂] 0 = 0 := by simp [param3]
    rw [hp0] at h2
    have hD' : (D : ℝ) ≤ shift := by
      have : D ≤ 6 * R + 6 := by omega
      unfold shift; exact_mod_cast this
    have hexp : 1 ≤ Real.exp (c₂ * shift) * Real.exp (-c₂ * (D : ℝ)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    calc ‖Hubbard.Ward.TraceJet.δ (edgeDir e₂ v₂)
            (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁) (Hubbard.Ward.TraceJet.phi F.H (edgeDir e₀ v₀))) 0‖
        ≤ cauchyBound p L_loc 2 * 1 := by rw [mul_one]; exact h2
      _ ≤ cauchyBound p L_loc 2 * (Real.exp (c₂ * shift) * Real.exp (-c₂ * (D : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp (cauchyBound_nonneg p hb.posL 2)
      _ = (cauchyBound p L_loc 2 * Real.exp (c₂ * shift)) * Real.exp (-c₂ * (D : ℝ)) := by ring
      _ ≤ C2Loc R K d p J₀ C_vol L_loc * Real.exp (-c₂ * (D : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hTcard : T.card ≤ 2 + 1 := by
      calc T.card ≤ ({e₀} : Finset E).card + ({e₁, e₂} : Finset E).card :=
            Finset.card_union_le {e₀} {e₁, e₂}
        _ ≤ 1 + (({e₁} : Finset E).card + ({e₂} : Finset E).card) := by
            have := Finset.card_union_le ({e₁} : Finset E) {e₂}
            simp at this ⊢; omega
        _ = 3 := by simp
    have hDlarge : 2 * (2 * R + 1) + 2 * R < G.diam (T.biUnion F.edgeSupp) := by
      rw [hbiU]; change _ < D; omega
    obtain ⟨S, he₀S, hScard, e', he'T, hne, hout⟩ :=
      F.cut_region_of_diam hb.edge_diam hb.edge_card (by simp [T] : e₀ ∈ T) hTcard (by omega) hDlarge
    let r : ℕ := (G.diam (T.biUnion F.edgeSupp) - 2 * R - 1) / 2 - 2 * R - 1
    have hout12 : ¬ F.edgeSupp e₁ ⊆ G.ballSet S r ∨ ¬ F.edgeSupp e₂ ⊆ G.ballSet S r := by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at he'T
      rcases he'T with rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact Or.inl hout
      · exact Or.inr hout
    have hzero := F.delta2_region_eq_zero (he₀S.trans (G.subset_ballSet S r)) hout12 v₀ v₁ v₂ 0
    have hdiff := F.diff2_bound hb e₀ e₁ e₂ hv₀ hv₁ hv₂ he₀S hScard r
    rw [hzero, sub_zero] at hdiff
    have hDr : (D : ℝ) ≤ 2 * (r : ℝ) + shift := by
      have h1 : D - 2 * R - 1 ≤ 2 * ((D - 2 * R - 1) / 2) + 1 := by omega
      have h2 : D ≤ 2 * r + (6 * R + 6) := by
        have hbi : G.diam (T.biUnion F.edgeSupp) = D := by rw [hbiU]
        have hr : r = (D - 2 * R - 1) / 2 - 2 * R - 1 := by dsimp [r]; rw [hbi]
        omega
      unfold shift; exact_mod_cast h2
    have hexp : Real.exp (-(c₀ / 3) * (r : ℝ)) ≤
        Real.exp (c₂ * shift) * Real.exp (-c₂ * (D : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      unfold c₂
      nlinarith
    have hi_nn := interpConst_nonneg (R := R) (K := K) (d := d) (p := p) (S_cap := 3 * K) (m := 2)
      hb.base_bound.posJ hb.poly_growth.posC hb.posL
    refine hdiff.trans ?_
    calc interpConst R K d p (3 * K) J₀ C_vol L_loc 2 * Real.exp (-(c₀ / 3) * (r : ℝ))
        ≤ interpConst R K d p (3 * K) J₀ C_vol L_loc 2 *
            (Real.exp (c₂ * shift) * Real.exp (-c₂ * (D : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp hi_nn
      _ = (interpConst R K d p (3 * K) J₀ C_vol L_loc 2 * Real.exp (c₂ * shift)) *
            Real.exp (-c₂ * (D : ℝ)) := by ring
      _ ≤ C2Loc R K d p J₀ C_vol L_loc * Real.exp (-c₂ * (D : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- Volume-independent 3rd-derivative QBP exponential diameter bound (`k = 4`). -/
def C3Loc (R K d p : ℕ) (J₀ C_vol L_loc : ℝ) : ℝ :=
  let c₃ := sliceDecay R K J₀ L_loc / 12
  let shift := 8 * (R : ℝ) + 9
  max (cauchyBound p L_loc 3 * Real.exp (c₃ * shift))
    (interpConst R K d p (4 * K) J₀ C_vol L_loc 3 * Real.exp (c₃ * shift))

theorem phi3_diam_bound {R K d deg : ℕ} {J₀ C_vol L_loc : ℝ}
    (hb : F.UniformBound R K d deg J₀ C_vol L_loc)
    (e₀ e₁ e₂ e₃ : E) {v₀ v₁ v₂ v₃ : Fin p → ℝ}
    (hv₀ : UnitAxis v₀) (hv₁ : UnitAxis v₁) (hv₂ : UnitAxis v₂) (hv₃ : UnitAxis v₃) :
    ‖Hubbard.Ward.TraceJet.δ (edgeDir e₃ v₃)
        (Hubbard.Ward.TraceJet.δ (edgeDir e₂ v₂)
          (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁)
            (Hubbard.Ward.TraceJet.phi F.H (edgeDir e₀ v₀)))) 0‖ ≤
      C3Loc R K d p J₀ C_vol L_loc *
        Real.exp (-(sliceDecay R K J₀ L_loc / 12) *
          (G.diam (F.edgeSupp e₀ ∪ F.edgeSupp e₁ ∪ F.edgeSupp e₂ ∪ F.edgeSupp e₃) : ℝ)) := by
  let c₀ := sliceDecay R K J₀ L_loc
  have hc0 : 0 < c₀ := sliceDecay_pos hb.base_bound.posJ hb.posL
  let c₃ := c₀ / 12
  have hc3 : 0 < c₃ := div_pos hc0 (by norm_num)
  let shift : ℝ := 8 * (R : ℝ) + 9
  let T : Finset E := {e₀, e₁, e₂, e₃}
  have hbiU : T.biUnion F.edgeSupp = F.edgeSupp e₀ ∪ F.edgeSupp e₁ ∪ F.edgeSupp e₂ ∪ F.edgeSupp e₃ := by
    ext v; simp [T, or_assoc]
  let D := G.diam (F.edgeSupp e₀ ∪ F.edgeSupp e₁ ∪ F.edgeSupp e₂ ∪ F.edgeSupp e₃)
  by_cases hsmall : D ≤ 8 * R + 3
  · have hfull := F.slice_deriv_bounds_full hb e₀ hv₀ ![e₁, e₂, e₃] (v := ![v₁, v₂, v₃])
      (fun k => by fin_cases k <;> assumption)
    have h3 := hfull.2.2.2.1 0 1 2 0
      (fun k => by simp; exact div_nonneg (sliceRadius_pos hb.posL).le (by norm_num))
    have hp0 : param3 ![e₁, e₂, e₃] ![v₁, v₂, v₃] 0 = 0 := by simp [param3]
    rw [hp0] at h3
    have hD' : (D : ℝ) ≤ shift := by
      have : D ≤ 8 * R + 9 := by omega
      unfold shift; exact_mod_cast this
    have hexp : 1 ≤ Real.exp (c₃ * shift) * Real.exp (-c₃ * (D : ℝ)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    calc ‖Hubbard.Ward.TraceJet.δ (edgeDir e₃ v₃)
            (Hubbard.Ward.TraceJet.δ (edgeDir e₂ v₂)
              (Hubbard.Ward.TraceJet.δ (edgeDir e₁ v₁)
                (Hubbard.Ward.TraceJet.phi F.H (edgeDir e₀ v₀)))) 0‖
        ≤ cauchyBound p L_loc 3 * 1 := by rw [mul_one]; exact h3
      _ ≤ cauchyBound p L_loc 3 * (Real.exp (c₃ * shift) * Real.exp (-c₃ * (D : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp (cauchyBound_nonneg p hb.posL 3)
      _ = (cauchyBound p L_loc 3 * Real.exp (c₃ * shift)) * Real.exp (-c₃ * (D : ℝ)) := by ring
      _ ≤ C3Loc R K d p J₀ C_vol L_loc * Real.exp (-c₃ * (D : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hTcard : T.card ≤ 3 + 1 := by
      calc T.card ≤ ({e₀} : Finset E).card + ({e₁, e₂, e₃} : Finset E).card :=
            Finset.card_union_le {e₀} {e₁, e₂, e₃}
        _ ≤ 1 + (({e₁} : Finset E).card + ({e₂, e₃} : Finset E).card) := by
            have hh := Finset.card_union_le ({e₁} : Finset E) {e₂, e₃}
            change 1 + (({e₁} : Finset E) ∪ {e₂, e₃}).card ≤ 1 + (({e₁} : Finset E).card + ({e₂, e₃} : Finset E).card)
            omega
        _ ≤ 1 + (1 + (({e₂} : Finset E).card + ({e₃} : Finset E).card)) := by
            have := Finset.card_union_le ({e₂} : Finset E) {e₃}
            simp at this ⊢; omega
        _ = 4 := by simp
    have hDlarge : 3 * (2 * R + 1) + 2 * R < G.diam (T.biUnion F.edgeSupp) := by
      rw [hbiU]; change _ < D; omega
    obtain ⟨S, he₀S, hScard, e', he'T, hne, hout⟩ :=
      F.cut_region_of_diam hb.edge_diam hb.edge_card (by simp [T] : e₀ ∈ T) hTcard (by omega) hDlarge
    let r : ℕ := (G.diam (T.biUnion F.edgeSupp) - 2 * R - 1) / 3 - 2 * R - 1
    have hout123 : ¬ F.edgeSupp e₁ ⊆ G.ballSet S r ∨
        ¬ F.edgeSupp e₂ ⊆ G.ballSet S r ∨ ¬ F.edgeSupp e₃ ⊆ G.ballSet S r := by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at he'T
      rcases he'T with rfl | rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact Or.inl hout
      · exact Or.inr (Or.inl hout)
      · exact Or.inr (Or.inr hout)
    have hzero := F.delta3_region_eq_zero (he₀S.trans (G.subset_ballSet S r)) hout123 v₀ v₁ v₂ v₃ 0
    have hdiff := F.diff3_bound hb e₀ e₁ e₂ e₃ hv₀ hv₁ hv₂ hv₃ he₀S hScard r
    rw [hzero, sub_zero] at hdiff
    have hDr : (D : ℝ) ≤ 3 * (r : ℝ) + shift := by
      have h2 : D ≤ 3 * r + (8 * R + 9) := by
        have hbi : G.diam (T.biUnion F.edgeSupp) = D := by rw [hbiU]
        have hr : r = (D - 2 * R - 1) / 3 - 2 * R - 1 := by dsimp [r]; rw [hbi]
        omega
      unfold shift; exact_mod_cast h2
    have hexp : Real.exp (-(c₀ / 4) * (r : ℝ)) ≤
        Real.exp (c₃ * shift) * Real.exp (-c₃ * (D : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      unfold c₃
      nlinarith
    have hi_nn := interpConst_nonneg (R := R) (K := K) (d := d) (p := p) (S_cap := 4 * K) (m := 3)
      hb.base_bound.posJ hb.poly_growth.posC hb.posL
    refine hdiff.trans ?_
    calc interpConst R K d p (4 * K) J₀ C_vol L_loc 3 * Real.exp (-(c₀ / 4) * (r : ℝ))
        ≤ interpConst R K d p (4 * K) J₀ C_vol L_loc 3 *
            (Real.exp (c₃ * shift) * Real.exp (-c₃ * (D : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp hi_nn
      _ = (interpConst R K d p (4 * K) J₀ C_vol L_loc 3 * Real.exp (c₃ * shift)) *
            Real.exp (-c₃ * (D : ℝ)) := by ring
      _ ≤ C3Loc R K d p J₀ C_vol L_loc * Real.exp (-c₃ * (D : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end LocalizationTheorems

section ContactsAndSchur

/-- Volume-independent decay rate `γ_w` for the unified edge weight feeding `WardKernels`. -/
def contactRate (R K : ℕ) (J₀ L_loc : ℝ) : ℝ :=
  sliceDecay R K J₀ L_loc / 36

theorem contactRate_pos {R K : ℕ} {J₀ L_loc : ℝ} (hJ : 0 ≤ J₀) (hL : 0 < L_loc) :
    0 < contactRate R K J₀ L_loc := by
  unfold contactRate
  exact div_pos (sliceDecay_pos hJ hL) (by norm_num)

/-- Volume-independent prefactor `C_w ≥ 1` for the unified edge weight feeding `WardKernels`. -/
def contactAmp (R K d p : ℕ) (J₀ C_vol L_loc : ℝ) : ℝ :=
  let c₀ := sliceDecay R K J₀ L_loc
  let A0 := C0Loc R K d p J₀ C_vol L_loc
  let A1 := C1Loc R K d p J₀ C_vol L_loc
  let A2 := C2Loc R K d p J₀ C_vol L_loc
  let A3 := C3Loc R K d p J₀ C_vol L_loc
  let B01 := 6 * A1 * A0 * Real.exp (c₀ / 2)
  let B00 := 6 * A0 * A0 * Real.exp c₀
  let B000 := 6 * A0 * B00 * Real.exp (c₀ / 3)
  let B001 := 6 * A0 * B01 * Real.exp (c₀ / 6)
  max 1 (max A1 (max A2 (max A3 (max B00 (max B01 (max B000 B001))))))

theorem contactAmp_ge_one (R K d p : ℕ) (J₀ C_vol L_loc : ℝ) :
    1 ≤ contactAmp R K d p J₀ C_vol L_loc :=
  le_max_left _ _

/-- Volume-independent Schur sum bound `M_w` for the unified edge weight. -/
def contactSchurBound (R K d deg p : ℕ) (J₀ C_vol L_loc : ℝ) : ℝ :=
  contactAmp R K d p J₀ C_vol L_loc * (deg : ℝ) *
    MetricGraph.expSumBound C_vol d (contactRate R K J₀ L_loc)

/-- Unified volume-independent exponential edge weight feeding `Hubbard.Ward.Kernels.Contacts`. -/
def contactWeight (R K d p : ℕ) (J₀ C_vol L_loc : ℝ) (e f : E) : ℝ :=
  edgeWeight G F.anchor (contactAmp R K d p J₀ C_vol L_loc) (contactRate R K J₀ L_loc) e f

/-- Main §3 theorem: all twenty connected locality bounds of `Hubbard.Ward.Kernels.Contacts w`
hold with volume-independent exponential edge weight `contactWeight`. -/
theorem kernels_contacts {R K d deg : ℕ} {J₀ C_vol L_loc : ℝ}
    (hb : F.UniformBound R K d deg J₀ C_vol L_loc)
    {v₁ v₂ v₃ v₄ : Fin p → ℝ}
    (hv₁ : UnitAxis v₁) (hv₂ : UnitAxis v₂) (hv₃ : UnitAxis v₃) (hv₄ : UnitAxis v₄) :
    (F.kernels v₁ v₂ v₃ v₄).Contacts (F.contactWeight R K d p J₀ C_vol L_loc) := by
  let c₀ := sliceDecay R K J₀ L_loc
  have hc0 : 0 < c₀ := sliceDecay_pos hb.base_bound.posJ hb.posL
  let γ := contactRate R K J₀ L_loc
  have hγ : 0 < γ := contactRate_pos hb.base_bound.posJ hb.posL
  let C := contactAmp R K d p J₀ C_vol L_loc
  have hC1 : 1 ≤ C := contactAmp_ge_one R K d p J₀ C_vol L_loc
  have hC0 : 0 ≤ C := by linarith
  have hne : ∀ e : E, (F.edgeSupp e).Nonempty := fun e => ⟨F.anchor e, F.anchor_mem e⟩
  -- Helper lemmas for each contact class
  have hA1_le : C1Loc R K d p J₀ C_vol L_loc ≤ C :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hA2_le : C2Loc R K d p J₀ C_vol L_loc ≤ C :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hA3_le : C3Loc R K d p J₀ C_vol L_loc ≤ C :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  have hB00_le : 6 * C0Loc R K d p J₀ C_vol L_loc * C0Loc R K d p J₀ C_vol L_loc * Real.exp c₀ ≤ C :=
    le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  have hB01_le : 6 * C1Loc R K d p J₀ C_vol L_loc * C0Loc R K d p J₀ C_vol L_loc * Real.exp (c₀ / 2) ≤ C :=
    le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  have hB000_le : 6 * C0Loc R K d p J₀ C_vol L_loc *
      (6 * C0Loc R K d p J₀ C_vol L_loc * C0Loc R K d p J₀ C_vol L_loc * Real.exp c₀) *
      Real.exp (c₀ / 3) ≤ C :=
    le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  have hB001_le : 6 * C0Loc R K d p J₀ C_vol L_loc *
      (6 * C1Loc R K d p J₀ C_vol L_loc * C0Loc R K d p J₀ C_vol L_loc * Real.exp (c₀ / 2)) *
      Real.exp (c₀ / 6) ≤ C :=
    le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  have mkPair : ∀ {ua ub : Fin p → ℝ}, UnitAxis ua → UnitAxis ub →
      Hubbard.Ward.PairContact (F.contactWeight R K d p J₀ C_vol L_loc)
        (fun a b => Hubbard.Ward.TraceJet.δ (edgeDir b ub)
          (Hubbard.Ward.TraceJet.phi F.H (edgeDir a ua)) 0) := by
    intro ua ub hua hub
    refine pairContact_of_diam F.anchor_mem hC0 hγ.le fun a b => ?_
    have hq := (F.phi1_quasiLocal hb a b hua hub).mono hA1_le hγ.le (by unfold γ contactRate; linarith)
    exact hq.norm_diam
  have mkPairCmt : ∀ {ua uc : Fin p → ℝ}, UnitAxis ua → UnitAxis uc →
      Hubbard.Ward.PairContact (F.contactWeight R K d p J₀ C_vol L_loc)
        (fun a c => Cmt (Hubbard.Ward.TraceJet.phi F.H (edgeDir c uc) 0)
          (Hubbard.Ward.TraceJet.phi F.H (edgeDir a ua) 0)) := by
    intro ua uc hua huc
    refine pairContact_of_diam F.anchor_mem hC0 hγ.le fun a c => ?_
    have hq := ((F.phi0_quasiLocal hb c huc).cmt (hne c) (hne a) (F.phi0_quasiLocal hb a hua)).mono
      hB00_le hγ.le (by unfold γ contactRate; linarith)
    simpa [Finset.union_comm] using hq.norm_diam
  have mkThree : ∀ {ua ub uc : Fin p → ℝ}, UnitAxis ua → UnitAxis ub → UnitAxis uc →
      Hubbard.Ward.ThreeContact (F.contactWeight R K d p J₀ C_vol L_loc)
        (fun a b c => Hubbard.Ward.TraceJet.δ (edgeDir c uc)
          (Hubbard.Ward.TraceJet.δ (edgeDir b ub)
            (Hubbard.Ward.TraceJet.phi F.H (edgeDir a ua))) 0) := by
    intro ua ub uc hua hub huc
    refine threeContact_of_diam F.anchor_mem hC1 hγ.le fun a b c => ?_
    have h2 := F.phi2_diam_bound hb a b c hua hub huc
    have hexp : Real.exp (-(c₀ / 6) * (G.diam (F.edgeSupp a ∪ F.edgeSupp b ∪ F.edgeSupp c) : ℝ)) ≤
        Real.exp (-(2 * γ) * (G.diam (F.edgeSupp a ∪ F.edgeSupp b ∪ F.edgeSupp c) : ℝ)) :=
      Real.exp_le_exp.mpr (by unfold γ contactRate; nlinarith [Nat.cast_nonneg (α := ℝ) (G.diam (F.edgeSupp a ∪ F.edgeSupp b ∪ F.edgeSupp c))])
    exact h2.trans (mul_le_mul hA2_le hexp (Real.exp_pos _).le hC0)
  have mkThreeSwap : ∀ {ua uc ud : Fin p → ℝ}, UnitAxis ua → UnitAxis uc → UnitAxis ud →
      Hubbard.Ward.ThreeContact (F.contactWeight R K d p J₀ C_vol L_loc)
        (fun c d a => Hubbard.Ward.TraceJet.δ (edgeDir d ud)
          (Hubbard.Ward.TraceJet.δ (edgeDir c uc)
            (Hubbard.Ward.TraceJet.phi F.H (edgeDir a ua))) 0) := by
    intro ua uc ud hua huc hud
    refine threeContact_of_diam F.anchor_mem hC1 hγ.le fun c d a => ?_
    have h2 := F.phi2_diam_bound hb a c d hua huc hud
    have hset : F.edgeSupp a ∪ F.edgeSupp c ∪ F.edgeSupp d =
        F.edgeSupp c ∪ F.edgeSupp d ∪ F.edgeSupp a := by
      ext v; simp [or_comm, or_assoc]
    rw [hset] at h2
    have hexp : Real.exp (-(c₀ / 6) * (G.diam (F.edgeSupp c ∪ F.edgeSupp d ∪ F.edgeSupp a) : ℝ)) ≤
        Real.exp (-(2 * γ) * (G.diam (F.edgeSupp c ∪ F.edgeSupp d ∪ F.edgeSupp a) : ℝ)) :=
      Real.exp_le_exp.mpr (by unfold γ contactRate; nlinarith [Nat.cast_nonneg (α := ℝ) (G.diam (F.edgeSupp c ∪ F.edgeSupp d ∪ F.edgeSupp a))])
    exact h2.trans (mul_le_mul hA2_le hexp (Real.exp_pos _).le hC0)
  have mkThreeCmt : ∀ {ua uc ud : Fin p → ℝ}, UnitAxis ua → UnitAxis uc → UnitAxis ud →
      Hubbard.Ward.ThreeContact (F.contactWeight R K d p J₀ C_vol L_loc)
        (fun c d a => Cmt (Hubbard.Ward.TraceJet.phi F.H (edgeDir c uc) 0)
          (Cmt (Hubbard.Ward.TraceJet.phi F.H (edgeDir d ud) 0)
            (Hubbard.Ward.TraceJet.phi F.H (edgeDir a ua) 0))) := by
    intro ua uc ud hua huc hud
    refine threeContact_of_diam F.anchor_mem hC1 hγ.le fun c d a => ?_
    have hda := (F.phi0_quasiLocal hb d hud).cmt (hne d) (hne a) (F.phi0_quasiLocal hb a hua)
    have hc_m := (F.phi0_quasiLocal hb c huc).mono le_rfl (by positivity) (by linarith : c₀ / 3 ≤ c₀)
    have hcda := (hc_m.cmt (hne c) ((hne d).mono Finset.subset_union_left) hda).mono
      hB000_le (by positivity : 0 ≤ 2 * γ) (by unfold γ contactRate; linarith)
    have hset : F.edgeSupp c ∪ (F.edgeSupp d ∪ F.edgeSupp a) =
        F.edgeSupp c ∪ F.edgeSupp d ∪ F.edgeSupp a := by
      ext v; simp [or_assoc]
    rw [hset] at hcda
    exact hcda.norm_diam
  have mkComm : ∀ {ua ub ul : Fin p → ℝ}, UnitAxis ua → UnitAxis ub → UnitAxis ul →
      Hubbard.Ward.CommContact (F.contactWeight R K d p J₀ C_vol L_loc)
        (fun a b => Hubbard.Ward.TraceJet.δ (edgeDir b ub)
          (Hubbard.Ward.TraceJet.phi F.H (edgeDir a ua)) 0)
        (fun l => Hubbard.Ward.TraceJet.phi F.H (edgeDir l ul) 0) := by
    intro ua ub ul hua hub hul
    refine commContact_of_diam F.anchor_mem hC1 hγ.le fun a b l => ?_
    have hab := F.phi1_quasiLocal hb a b hua hub
    have hl := (F.phi0_quasiLocal hb l hul).mono le_rfl (by positivity) (by linarith : c₀ / 2 ≤ c₀)
    have habl := (hab.cmt ((hne a).mono Finset.subset_union_left) (hne l) hl).mono
      hB01_le (by positivity : 0 ≤ 2 * γ) (by unfold γ contactRate; linarith)
    exact habl.norm_diam
  refine ⟨?_, ?_, mkThree hv₁ hv₂ hv₃, mkThree hv₁ hv₂ hv₄, mkThreeSwap hv₁ hv₃ hv₄,
    mkThreeSwap hv₂ hv₃ hv₄, mkThreeCmt hv₁ hv₃ hv₄, mkThreeCmt hv₂ hv₃ hv₄,
    mkPair hv₁ hv₃, mkPair hv₁ hv₄, mkPair hv₂ hv₃, mkPair hv₂ hv₄,
    mkPairCmt hv₁ hv₃, mkPairCmt hv₁ hv₄, mkPairCmt hv₂ hv₃, mkPairCmt hv₂ hv₄,
    mkComm hv₁ hv₃ hv₂, mkComm hv₁ hv₄ hv₂, mkComm hv₂ hv₃ hv₁, mkComm hv₂ hv₄ hv₁⟩
  · -- all: k₁₂₃₄
    refine allContact_of_diam F.anchor_mem hC1 hγ.le fun a b c d => ?_
    have h3 := F.phi3_diam_bound hb a b c d hv₁ hv₂ hv₃ hv₄
    have hexp : Real.exp (-(c₀ / 12) * (G.diam (F.edgeSupp a ∪ F.edgeSupp b ∪ F.edgeSupp c ∪ F.edgeSupp d) : ℝ)) ≤
        Real.exp (-(2 * γ) * (G.diam (F.edgeSupp a ∪ F.edgeSupp b ∪ F.edgeSupp c ∪ F.edgeSupp d) : ℝ)) :=
      Real.exp_le_exp.mpr (by unfold γ contactRate; nlinarith [Nat.cast_nonneg (α := ℝ) (G.diam (F.edgeSupp a ∪ F.edgeSupp b ∪ F.edgeSupp c ∪ F.edgeSupp d))])
    exact h3.trans (mul_le_mul hA3_le hexp (Real.exp_pos _).le hC0)
  · -- allC: Cmt (x₃ c) (Cmt (x₄ ee) (k₁₂ a b))
    refine allContact_of_diam F.anchor_mem hC1 hγ.le fun c ee a b => ?_
    have hab := F.phi1_quasiLocal hb a b hv₁ hv₂
    have hd := (F.phi0_quasiLocal hb ee hv₄).mono le_rfl (by positivity) (by linarith : c₀ / 2 ≤ c₀)
    have hdab_rev := hab.cmt ((hne a).mono Finset.subset_union_left) (hne ee) hd
    have hdab : QuasiLocal G LA (F.edgeSupp ee ∪ (F.edgeSupp a ∪ F.edgeSupp b))
        (Cmt (Hubbard.Ward.TraceJet.phi F.H (edgeDir ee v₄) 0)
          (Hubbard.Ward.TraceJet.δ (edgeDir b v₂) (Hubbard.Ward.TraceJet.phi F.H (edgeDir a v₁)) 0))
        (6 * C1Loc R K d p J₀ C_vol L_loc * C0Loc R K d p J₀ C_vol L_loc * Real.exp (c₀ / 2))
        (c₀ / 6) := by
      have hset : F.edgeSupp ee ∪ (F.edgeSupp a ∪ F.edgeSupp b) =
          (F.edgeSupp a ∪ F.edgeSupp b) ∪ F.edgeSupp ee := Finset.union_comm _ _
      rw [hset]
      refine ⟨hdab_rev.nonnegC, by linarith [hdab_rev.nonnegα], ?_, ?_⟩
      · have hrev : Cmt (Hubbard.Ward.TraceJet.phi F.H (edgeDir ee v₄) 0)
            (Hubbard.Ward.TraceJet.δ (edgeDir b v₂) (Hubbard.Ward.TraceJet.phi F.H (edgeDir a v₁)) 0) =
            -Cmt (Hubbard.Ward.TraceJet.δ (edgeDir b v₂) (Hubbard.Ward.TraceJet.phi F.H (edgeDir a v₁)) 0)
              (Hubbard.Ward.TraceJet.phi F.H (edgeDir ee v₄) 0) := by simp [Cmt]
        rw [hrev, norm_neg]
        simpa [c₀, show (sliceDecay R K J₀ L_loc / 2) / 3 = sliceDecay R K J₀ L_loc / 6 by ring] using hdab_rev.norm_diam
      · intro r
        obtain ⟨B, hBmem, hBerr⟩ := hdab_rev.approx r
        refine ⟨-B, (LA.alg _).neg_mem hBmem, ?_⟩
        have hrev : Cmt (Hubbard.Ward.TraceJet.phi F.H (edgeDir ee v₄) 0)
            (Hubbard.Ward.TraceJet.δ (edgeDir b v₂) (Hubbard.Ward.TraceJet.phi F.H (edgeDir a v₁)) 0) - (-B) =
            -(Cmt (Hubbard.Ward.TraceJet.δ (edgeDir b v₂) (Hubbard.Ward.TraceJet.phi F.H (edgeDir a v₁)) 0)
              (Hubbard.Ward.TraceJet.phi F.H (edgeDir ee v₄) 0) - B) := by simp [Cmt]; abel
        rw [hrev, norm_neg]
        simpa [c₀, show (sliceDecay R K J₀ L_loc / 2) / 3 = sliceDecay R K J₀ L_loc / 6 by ring] using hBerr
    have hc := (F.phi0_quasiLocal hb c hv₃).mono le_rfl (by positivity) (by linarith : c₀ / 6 ≤ c₀)
    have hcdab := (hc.cmt (hne c) ((hne ee).mono Finset.subset_union_left) hdab).mono
      hB001_le (by positivity : 0 ≤ 2 * γ) (by unfold γ contactRate; linarith)
    have hset : F.edgeSupp c ∪ (F.edgeSupp ee ∪ (F.edgeSupp a ∪ F.edgeSupp b)) =
        F.edgeSupp c ∪ F.edgeSupp ee ∪ F.edgeSupp a ∪ F.edgeSupp b := by
      ext v; simp [or_assoc]
    rw [hset] at hcdab
    exact hcdab.norm_diam

/-- Main §3 Schur theorem: the unified exponential edge weight satisfies `Schur w M_w`
with volume-independent constant `contactSchurBound`. -/
theorem kernels_schur {R K d deg : ℕ} {J₀ C_vol L_loc : ℝ}
    (hb : F.UniformBound R K d deg J₀ C_vol L_loc) :
    Hubbard.Ward.Schur (F.contactWeight R K d p J₀ C_vol L_loc)
      (contactSchurBound R K d deg p J₀ C_vol L_loc) :=
  G.schur_exp_weight hb.poly_growth
    (by linarith [contactAmp_ge_one R K d p J₀ C_vol L_loc])
    (contactRate_pos hb.base_bound.posJ hb.posL)
    F.anchor hb.edge_deg

end ContactsAndSchur

end LocalGaugeFamily

section TorusInstantiation

open Hubbard.Ward.Torus

/-- Explicit `L`-independent locality package on the 2D square torus `Torus.Cell L` / `Torus.Bond L`:
proves `Contacts w`, `Conjugate`, `Schur w M`, and exact `eval = TraceJet.taps` with
constants `(C_w, γ_w, M_w)` completely independent of torus side length `L` and Hilbert space `ι`. -/
theorem torus_locality {L R K p : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι]
    {LA : LocalAlgebra (Cell L) ι}
    (F : LocalGaugeFamily (torusGraph L) LA (Bond L) p)
    {J₀ L_loc : ℝ} (hL_pos : 0 < L_loc) (hR : 1 ≤ R) (hK : 2 ≤ K)
    (hbase : F.base.UniformBound (torusGraph L) R K J₀)
    (hsupp : ∀ e : Bond L, F.edgeSupp e = {(G L).tail e, (G L).head e})
    (hanch : ∀ e : Bond L, F.anchor e = e.1)
    (hΔ : ∀ e (z : Fin p → ℂ) (r : ℝ), 0 ≤ r → r ≤ 1 →
      (∀ j, ‖z j‖ ≤ r) → ‖F.Δ e z‖ ≤ L_loc * r)
    {v₁ v₂ : Fin p → ℝ} (hv₁ : LocalGaugeFamily.UnitAxis v₁) (hv₂ : LocalGaugeFamily.UnitAxis v₂) :
    let w := F.contactWeight R K 2 p J₀ 4 L_loc
    let M := LocalGaugeFamily.contactSchurBound R K 2 2 p J₀ 4 L_loc
    (F.kernels v₁ v₂ v₁ v₂).Contacts w ∧
    (F.kernels v₁ v₂ v₁ v₂).Conjugate ∧
    Hubbard.Ward.Schur w M ∧
    (∀ a b c d : Bond L → ℝ,
      (F.kernels v₁ v₂ v₁ v₂).eval (fun e => (a e : ℂ)) (fun e => (b e : ℂ))
        (fun e => (c e : ℂ)) (fun e => (d e : ℂ)) =
      Hubbard.Ward.TraceJet.taps F.H (linField v₁ a) (linField v₂ b)
        (linField v₁ c) (linField v₂ d) 0) := by
  have hb : F.UniformBound R K 2 2 J₀ 4 L_loc := by
    refine ⟨hbase, torusGraph_polyGrowth L, ?_, ?_, ?_, hL_pos, hΔ⟩
    · intro e
      rw [hsupp e, (torusGraph L).diam_le_iff]
      intro x hx y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · simp [(torusGraph L).dist_self]
      · exact (torusBond_dist L e).trans hR
      · rw [(torusGraph L).dist_symm]; exact (torusBond_dist L e).trans hR
      · simp [(torusGraph L).dist_self]
    · intro e
      rw [hsupp e]
      exact (Finset.card_le_two).trans hK
    · intro v
      have hEq : (Finset.univ.filter fun e : Bond L => F.anchor e = v) =
          (Finset.univ.filter fun e : Bond L => e.1 = v) := by
        ext e; simp [hanch e]
      rw [hEq]
      exact torusBond_deg L v
  exact ⟨F.kernels_contacts hb hv₁ hv₂ hv₁ hv₂, F.kernels_conjugate v₁ v₂,
    F.kernels_schur hb, fun a b c d => F.eval_eq_taps v₁ v₂ v₁ v₂ a b c d⟩

end TorusInstantiation

#print axioms LocalGaugeFamily.phi0_quasiLocal
#print axioms LocalGaugeFamily.phi1_quasiLocal
#print axioms LocalGaugeFamily.phi2_diam_bound
#print axioms LocalGaugeFamily.phi3_diam_bound
#print axioms LocalGaugeFamily.kernels_contacts
#print axioms LocalGaugeFamily.kernels_schur
#print axioms torus_locality

end Hubbard.Ward.Locality
