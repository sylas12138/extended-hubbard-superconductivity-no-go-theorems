module

public import NoGo.LocalityQuasi

@[expose] public section

/-!
# Three-parameter QBP slices: uniform truncation and order-4 Cauchy bounds

For a `LocalGaugeFamily` with uniform microscopic bounds `(R, K, d, deg, J₀, C_vol, L_loc)`,
we consider the three-parameter slice
`param3(t) = t₀ • edgeDir e₀ v₀ + t₁ • edgeDir e₁ v₁ + t₂ • edgeDir e₂ v₂`
and prove:
1. Volume-independent 0th-order truncation error between `TraceJet.phi F.H` and
   `TraceJet.phi (F.HRegion U)` on the box `[-ρ/6, ρ/6]³`;
2. Volume-independent uniform bounds on all partial derivatives up to order 4 of
   both `TraceJet.phi F.H` and `TraceJet.phi (F.HRegion U)` on `[-ρ/6, ρ/6]³`;
3. Combined exponential interpolation bounds for 1st, 2nd, and 3rd mixed partial
   derivatives of the difference `phi F.H - phi (F.HRegion U)` at `0`.
-/

noncomputable section
namespace Hubbard.Ward.Locality

open Finset Matrix NormedSpace MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.L2Operator

namespace LocalGaugeFamily

variable {V E ι : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable [Fintype ι] [DecidableEq ι]
variable {G : MetricGraph V} {LA : LocalAlgebra V ι} {p : ℕ}

/-- Real gauge axis bounded by `1` in each coordinate. -/
def UnitAxis (v : Fin p → ℝ) : Prop := ∀ j : Fin p, |v j| ≤ 1

/-- Membership in any finite-dimensional complex subalgebra is preserved by real Fréchet
differentiation. -/
theorem fderiv_mem_subalgebra {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Subalgebra ℂ (Op ι)) {f : X → Op ι} {x : X}
    (hf : DifferentiableAt ℝ f x) (hmem : ∀ y, f y ∈ S) (u : X) :
    fderiv ℝ f x u ∈ S := by
  let b := Module.finBasis ℂ (Op ι ⧸ S.toSubmodule)
  let π : Op ι →L[ℂ] (Fin (Module.finrank ℂ (Op ι ⧸ S.toSubmodule)) → ℂ) :=
    (b.equivFun.toLinearMap.comp S.toSubmodule.mkQ).toContinuousLinearMap
  let πR : Op ι →L[ℝ] (Fin (Module.finrank ℂ (Op ι ⧸ S.toSubmodule)) → ℂ) :=
    π.restrictScalars ℝ
  have hcomp : πR ∘ f = 0 := by
    funext y
    change b.equivFun (S.toSubmodule.mkQ (f y)) = 0
    have hq : S.toSubmodule.mkQ (f y) = 0 := (Submodule.Quotient.mk_eq_zero S.toSubmodule).mpr (hmem y)
    rw [hq, map_zero]
  have hd := πR.hasFDerivAt.comp x hf.hasFDerivAt
  rw [hcomp] at hd
  have hzero : πR (fderiv ℝ f x u) = 0 := by
    have huniq := hd.unique (hasFDerivAt_const 0 x)
    exact congrArg (fun L : X →L[ℝ] _ => L u) huniq
  have hq0 : S.toSubmodule.mkQ (fderiv ℝ f x u) = 0 :=
    b.equivFun.injective (by simpa [πR, π] using hzero)
  exact (Submodule.Quotient.mk_eq_zero S.toSubmodule).mp hq0

variable (F : LocalGaugeFamily G LA E p)

/-- Local operator derivative `B₀(z) = D(Δ_{e₀})(z)[v₀]` on edge `e₀`. -/
def edgeDeriv (e₀ : E) (v₀ : Fin p → ℝ) (z : Fin p → ℂ) : Op ι :=
  fderiv ℂ (F.Δ e₀) z (ofRealVec v₀)

theorem edgeDeriv_holo (e₀ : E) (v₀ : Fin p → ℝ) :
    ContDiff ℂ ∞ (F.edgeDeriv e₀ v₀) := by
  let w : Fin p → ℂ := ofRealVec v₀
  have hw : ContDiff ℂ ∞ (fun _ : Fin p → ℂ => w) := contDiff_const
  exact ((F.Δ_holo e₀).contDiff_fderiv_apply (m := ∞) (by simp)).comp (contDiff_id.prodMk hw)

theorem edgeDeriv_mem_alg (e₀ : E) (v₀ : Fin p → ℝ) (z : Fin p → ℂ) :
    F.edgeDeriv e₀ v₀ z ∈ LA.alg (F.edgeSupp e₀) := by
  have hdiff : DifferentiableAt ℝ (F.Δ e₀) z :=
    ((F.Δ_holo e₀).restrict_scalars ℝ).differentiable (by simp) z
  have hEq : fderiv ℂ (F.Δ e₀) z (ofRealVec v₀) = fderiv ℝ (F.Δ e₀) z (ofRealVec v₀) := by
    have h1 := ((F.Δ_holo e₀).differentiable (by simp) z).hasFDerivAt.restrictScalars ℝ
    exact congrArg (fun L : (Fin p → ℂ) →L[ℝ] Op ι => L (ofRealVec v₀)) h1.fderiv.symm
  rw [edgeDeriv, hEq]
  exact fderiv_mem_subalgebra (LA.alg (F.edgeSupp e₀)) hdiff (F.Δ_local e₀) (ofRealVec v₀)

theorem edgeDeriv_norm_le {R K d deg : ℕ} {J₀ C_vol L_loc : ℝ}
    (hb : F.UniformBound R K d deg J₀ C_vol L_loc)
    (e₀ : E) {v₀ : Fin p → ℝ} (hv₀ : UnitAxis v₀)
    {z : Fin p → ℂ} (hz : ∀ j, ‖z j‖ ≤ 1 / 2) :
    ‖F.edgeDeriv e₀ v₀ z‖ ≤ 2 * (p : ℝ) * L_loc := by
  have hsum_v : ofRealVec v₀ = ∑ j : Fin p, (v₀ j : ℂ) • Pi.single j (1 : ℂ) := by
    funext i
    simp [ofRealVec, Finset.sum_apply, Pi.single_apply]
  unfold edgeDeriv
  rw [hsum_v, map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j : Fin p, ‖(fderiv ℂ (F.Δ e₀) z) ((v₀ j : ℂ) • Pi.single j 1)‖ ≤ 2 * L_loc := by
    intro j
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hc := norm_cpart_le_of_polydisc (F.Δ_holo e₀) (R := 1 / 2) (δ := 1 / 2)
      (M := L_loc) (by norm_num) (fun w hw => by
        have h1 := hb.Δ_bound e₀ w 1 zero_le_one le_rfl (fun i => by linarith [hw i])
        simpa using h1) j hz
    have hc' : ‖(fderiv ℂ (F.Δ e₀) z) (Pi.single j 1)‖ ≤ 2 * L_loc := by
      simpa [cpart] using hc.trans (le_of_eq (by ring))
    calc |v₀ j| * ‖(fderiv ℂ (F.Δ e₀) z) (Pi.single j 1)‖
        ≤ 1 * (2 * L_loc) := mul_le_mul (hv₀ j) hc' (norm_nonneg _) zero_le_one
      _ = 2 * L_loc := one_mul _
  calc (∑ j : Fin p, ‖(fderiv ℂ (F.Δ e₀) z) ((v₀ j : ℂ) • Pi.single j 1)‖)
      ≤ ∑ _j : Fin p, (2 * L_loc) := Finset.sum_le_sum fun j _ => hterm j
    _ = 2 * (p : ℝ) * L_loc := by simp [Finset.sum_const, nsmul_eq_mul]; ring

theorem delta_term_eq (e e₀ : E) (v₀ : Fin p → ℝ) (x : Param E p) :
    Hubbard.Ward.TraceJet.δ (edgeDir e₀ v₀) (fun y : Param E p => F.Δ e (ofRealVec (y e))) x =
      if e = e₀ then F.edgeDeriv e₀ v₀ (ofRealVec (x e₀)) else 0 := by
  have hcoord : HasFDerivAt (fun y : Param E p => ofRealVec (y e))
      ((ContinuousLinearMap.pi fun j : Fin p =>
        Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)).comp
        (ContinuousLinearMap.proj e)) x := by
    have h1 : HasFDerivAt (fun y : Param E p => y e) (ContinuousLinearMap.proj (R := ℝ) e) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E => Fin p → ℝ) e).hasFDerivAt
    have h2 : HasFDerivAt (ofRealVec (n := p))
        (ContinuousLinearMap.pi fun j : Fin p =>
          Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) j)) (x e) :=
      (ContinuousLinearMap.pi fun j : Fin p =>
        Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) j)).hasFDerivAt
    exact h2.comp x h1
  have hΔ : HasFDerivAt (F.Δ e) ((fderiv ℂ (F.Δ e) (ofRealVec (x e))).restrictScalars ℝ)
      (ofRealVec (x e)) :=
    ((F.Δ_holo e).differentiable (by simp) _).hasFDerivAt.restrictScalars ℝ
  have hcomp := hΔ.comp x hcoord
  change fderiv ℝ (F.Δ e ∘ fun y : Param E p => ofRealVec (y e)) x (edgeDir e₀ v₀) = _
  rw [hcomp.fderiv]
  change (fderiv ℂ (F.Δ e) (ofRealVec (x e))) (ofRealVec (edgeDir e₀ v₀ e)) = _
  by_cases h : e = e₀
  · subst h
    simp [edgeDir, edgeDeriv]
  · have hz : ofRealVec (0 : Fin p → ℝ)=0 := by funext j; simp [ofRealVec]
    simp [edgeDir,h,hz]

theorem delta_H_eq (e₀ : E) (v₀ : Fin p → ℝ) (x : Param E p) :
    Hubbard.Ward.TraceJet.δ (edgeDir e₀ v₀) F.H x = F.edgeDeriv e₀ v₀ (ofRealVec (x e₀)) := by
  change Hubbard.Ward.TraceJet.δ (edgeDir e₀ v₀) ((fun _ : Param E p => F.base.HFull) + fun y => ∑ e : E, F.Δ e (ofRealVec (y e))) x = _
  have hsum_s : ContDiff ℝ ∞ (fun y : Param E p => ∑ e : E, F.Δ e (ofRealVec (y e))) :=
    ContDiff.sum fun e _ => ((F.Δ_holo e).restrict_scalars ℝ).comp
      (ofRealVec_contDiff.comp (contDiff_apply ℝ (fun _ : E => Fin p → ℝ) e))
  rw [Hubbard.Ward.TraceJet.delta_add (edgeDir e₀ v₀) contDiff_const hsum_s]
  rw [Hubbard.Ward.TraceJet.delta_const, Pi.add_apply, Pi.zero_apply, zero_add]
  rw [delta_sum_fun (edgeDir e₀ v₀) (fun e y => F.Δ e (ofRealVec (y e)))
    (fun e => ((F.Δ_holo e).restrict_scalars ℝ).comp
      (ofRealVec_contDiff.comp (contDiff_apply ℝ (fun _ : E => Fin p → ℝ) e))) x]
  simp_rw [F.delta_term_eq]
  simp

theorem delta_HRegion_eq {U : Finset V} {e₀ : E} (he₀ : F.edgeSupp e₀ ⊆ U)
    (v₀ : Fin p → ℝ) (x : Param E p) :
    Hubbard.Ward.TraceJet.δ (edgeDir e₀ v₀) (F.HRegion U) x =
      F.edgeDeriv e₀ v₀ (ofRealVec (x e₀)) := by
  change Hubbard.Ward.TraceJet.δ (edgeDir e₀ v₀) ((fun _ : Param E p => F.base.HRegion U) + fun y => ∑ e ∈ Finset.univ.filter (fun e : E => F.edgeSupp e ⊆ U),F.Δ e (ofRealVec (y e))) x = _
  have hsum_s : ContDiff ℝ ∞ (fun y : Param E p =>
      ∑ e ∈ Finset.univ.filter (fun e : E => F.edgeSupp e ⊆ U), F.Δ e (ofRealVec (y e))) :=
    ContDiff.sum fun e _ => ((F.Δ_holo e).restrict_scalars ℝ).comp
      (ofRealVec_contDiff.comp (contDiff_apply ℝ (fun _ : E => Fin p → ℝ) e))
  rw [Hubbard.Ward.TraceJet.delta_add (edgeDir e₀ v₀) contDiff_const hsum_s,
    Hubbard.Ward.TraceJet.delta_const, Pi.add_apply, Pi.zero_apply, zero_add]
  have hf : HasFDerivAt (fun y : Param E p =>
      ∑ e ∈ Finset.univ.filter (fun e : E => F.edgeSupp e ⊆ U), F.Δ e (ofRealVec (y e)))
      (∑ e ∈ Finset.univ.filter (fun e : E => F.edgeSupp e ⊆ U),
        fderiv ℝ (fun y : Param E p => F.Δ e (ofRealVec (y e))) x) x :=
    HasFDerivAt.fun_sum fun e _ =>
      ((((F.Δ_holo e).restrict_scalars ℝ).comp
        (ofRealVec_contDiff.comp (contDiff_apply ℝ (fun _ : E => Fin p → ℝ) e))).differentiable (by simp) x).hasFDerivAt
  change fderiv ℝ (fun y : Param E p => ∑ e ∈ Finset.univ.filter (fun e : E => F.edgeSupp e ⊆ U), F.Δ e (ofRealVec (y e))) x (edgeDir e₀ v₀)=_
  rw [hf.fderiv]
  have he := map_sum (ContinuousLinearMap.apply ℝ (Op ι) (edgeDir e₀ v₀))
    (fun e => fderiv ℝ (fun y : Param E p => F.Δ e (ofRealVec (y e))) x)
    (Finset.univ.filter (fun e => F.edgeSupp e ⊆ U))
  change ((∑ e ∈ Finset.univ.filter (fun e => F.edgeSupp e ⊆ U), fderiv ℝ (fun y : Param E p => F.Δ e (ofRealVec (y e))) x) (edgeDir e₀ v₀)) = _ at he
  rw [he]
  change (∑ e ∈ Finset.univ.filter (fun e=>F.edgeSupp e ⊆ U),
    fderiv ℝ (fun y : Param E p => F.Δ e (ofRealVec (y e))) x (edgeDir e₀ v₀))=_
  have hcongr : ∀ e ∈ Finset.univ.filter (fun e : E => F.edgeSupp e ⊆ U),
      fderiv ℝ (fun y : Param E p => F.Δ e (ofRealVec (y e))) x (edgeDir e₀ v₀) =
        if e = e₀ then F.edgeDeriv e₀ v₀ (ofRealVec (x e₀)) else 0 :=
    fun e _ => F.delta_term_eq e e₀ v₀ x
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
  simp [Finset.mem_filter, he₀]

/-- Real 3-parameter slice in `Param E p`. -/
def param3 (e : Fin 3 → E) (v : Fin 3 → Fin p → ℝ) (t : Fin 3 → ℝ) : Param E p :=
  t 0 • edgeDir (e 0) (v 0) + t 1 • edgeDir (e 1) (v 1) + t 2 • edgeDir (e 2) (v 2)

/-- Complexified 3-parameter slice on each edge `e' : E`. -/
def param3C (e : Fin 3 → E) (v : Fin 3 → Fin p → ℝ) (z : Fin 3 → ℂ) (e' : E) : Fin p → ℂ :=
  fun j =>
    (if e' = e 0 then z 0 * (v 0 j : ℂ) else 0) +
    (if e' = e 1 then z 1 * (v 1 j : ℂ) else 0) +
    (if e' = e 2 then z 2 * (v 2 j : ℂ) else 0)

theorem param3C_ofReal (e : Fin 3 → E) (v : Fin 3 → Fin p → ℝ) (t : Fin 3 → ℝ) (e' : E) :
    param3C e v (ofRealVec t) e' = ofRealVec (param3 e v t e') := by
  funext j
  simp only [param3C, param3, ofRealVec, edgeDir, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Pi.single_apply,apply_ite,Pi.zero_apply,Complex.ofReal_add,Complex.ofReal_mul]
  split_ifs <;> simp

theorem param3C_holo (e : Fin 3 → E) (v : Fin 3 → Fin p → ℝ) (e' : E) :
    ContDiff ℂ ∞ (fun z : Fin 3 → ℂ => param3C e v z e') := by
  refine contDiff_pi.mpr fun j => ?_
  unfold param3C
  refine ((?_) : ContDiff ℂ ∞ _).add ?_
  · refine ((?_) : ContDiff ℂ ∞ _).add ?_
    · by_cases h : e' = e 0
      · simp only [h, ite_true]; exact (contDiff_apply ℂ (fun _ : Fin 3 => ℂ) 0).mul contDiff_const
      · simp only [h, ite_false]; exact contDiff_const
    · by_cases h : e' = e 1
      · simp only [h, ite_true]; exact (contDiff_apply ℂ (fun _ : Fin 3 => ℂ) 1).mul contDiff_const
      · simp only [h, ite_false]; exact contDiff_const
  · by_cases h : e' = e 2
    · simp only [h, ite_true]; exact (contDiff_apply ℂ (fun _ : Fin 3 => ℂ) 2).mul contDiff_const
    · simp only [h, ite_false]; exact contDiff_const

theorem param3C_norm_le (e : Fin 3 → E) {v : Fin 3 → Fin p → ℝ} (hv : ∀ k, UnitAxis (v k))
    {z : Fin 3 → ℂ} {r : ℝ} (hr : 0 ≤ r) (hz : ∀ k, ‖z k‖ ≤ r) (e' : E) (j : Fin p) :
    ‖param3C e v z e' j‖ ≤ 3 * r := by
  unfold param3C
  have hterm : ∀ k : Fin 3, ‖if e' = e k then z k * (v k j : ℂ) else 0‖ ≤ r := by
    intro k
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖z k‖ * |v k j| ≤ r * 1 := mul_le_mul (hz k) (hv k j) (abs_nonneg _) hr
        _ = r := mul_one r
    · rw [norm_zero]; exact hr
  calc ‖(if e' = e 0 then z 0 * (v 0 j : ℂ) else 0) +
        (if e' = e 1 then z 1 * (v 1 j : ℂ) else 0) +
        (if e' = e 2 then z 2 * (v 2 j : ℂ) else 0)‖
      ≤ ‖(if e' = e 0 then z 0 * (v 0 j : ℂ) else 0) +
          (if e' = e 1 then z 1 * (v 1 j : ℂ) else 0)‖ +
        ‖if e' = e 2 then z 2 * (v 2 j : ℂ) else 0‖ := norm_add_le _ _
    _ ≤ (‖if e' = e 0 then z 0 * (v 0 j : ℂ) else 0‖ +
          ‖if e' = e 1 then z 1 * (v 1 j : ℂ) else 0‖) +
        ‖if e' = e 2 then z 2 * (v 2 j : ℂ) else 0‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (r + r) + r := add_le_add (add_le_add (hterm 0) (hterm 1)) (hterm 2)
    _ = 3 * r := by ring

theorem param3_add_single (e : Fin 3 → E) (v : Fin 3 → Fin p → ℝ) (x : Fin 3 → ℝ)
    (k : Fin 3) (s : ℝ) :
    param3 e v (x + s • Pi.single k 1) = param3 e v x + s • edgeDir (e k) (v k) := by
  have hsum (t : Fin 3→ℝ) : param3 e v t = ∑ i : Fin 3, t i • edgeDir (e i) (v i) := by
    rw [Fin.sum_univ_three]
    rfl
  rw [hsum, hsum]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,Finset.sum_add_distrib]
  congr 1
  simp [Pi.single_apply,mul_ite,ite_smul, Finset.sum_ite_eq']

/-- The perturbed local Hamiltonian `F.H (param3 e v t)` packaged as a `LocalHam LA`. -/
def perturbedHam (e : Fin 3 → E) (v : Fin 3 → Fin p → ℝ) (t : Fin 3 → ℝ) : LocalHam LA where
  Λ := F.base.Λ ⊕ E
  supp := Sum.elim F.base.supp F.edgeSupp
  h := Sum.elim F.base.h fun e' => F.Δ e' (ofRealVec (param3 e v t e'))
  herm := fun α => by cases α with
    | inl a => exact F.base.herm a
    | inr e' => exact F.Δ_herm e' _
  local_mem := fun α => by cases α with
    | inl a => exact F.base.local_mem a
    | inr e' => exact F.Δ_local e' _

theorem perturbedHam_HFull (e : Fin 3 → E) (v : Fin 3 → Fin p → ℝ) (t : Fin 3 → ℝ) :
    (F.perturbedHam e v t).HFull = F.H (param3 e v t) := by
  unfold LocalHam.HFull LocalHam.HSub H perturbedHam
  rw [Fintype.sum_sum_type]
  rfl

theorem perturbedHam_HRegion (e : Fin 3 → E) (v : Fin 3 → Fin p → ℝ) (t : Fin 3 → ℝ)
    (U : Finset V) :
    (F.perturbedHam e v t).HRegion U = F.HRegion U (param3 e v t) := by
  unfold LocalHam.HRegion LocalHam.HSub LocalHam.regionSet HRegion perturbedHam
  simp [LocalHam.HRegion,LocalHam.HSub,LocalHam.regionSet,Finset.sum_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

theorem perturbedHam_uniformBound {R K d deg : ℕ} {J₀ C_vol L_loc : ℝ}
    (hb : F.UniformBound R K d deg J₀ C_vol L_loc)
    (e : Fin 3 → E) {v : Fin 3 → Fin p → ℝ} (hv : ∀ k, UnitAxis (v k))
    {t : Fin 3 → ℝ} (ht : ∀ k, |t k| ≤ 1 / 3) :
    (F.perturbedHam e v t).UniformBound G R K (J₀ + 6 * L_loc) := by
  refine ⟨by linarith [hb.base_bound.posJ, hb.posL], hb.base_bound.posK, ?_, ?_, ?_⟩
  · intro α; cases α with
    | inl a => exact hb.base_bound.diam_le a
    | inr e' => exact hb.edge_diam e'
  · intro α; cases α with
    | inl a => exact hb.base_bound.card_le a
    | inr e' => exact hb.edge_card e'
  · intro x
    change (∑ a ∈ Finset.univ.filter (fun a : F.base.Λ ⊕ E => x ∈ Sum.elim F.base.supp F.edgeSupp a), 2 * ‖Sum.elim F.base.h (fun e' => F.Δ e' (ofRealVec (param3 e v t e'))) a‖) ≤ _
    simp only [Finset.sum_filter,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    have h1 : (∑ a : F.base.Λ, if x ∈ F.base.supp a then 2 * ‖F.base.h a‖ else 0) ≤ J₀ := by
      simpa [Finset.sum_filter] using hb.base_bound.site_strength x
    let S3 : Finset E := {e 0, e 1, e 2}
    have h2 : (∑ e' : E, if x ∈ F.edgeSupp e' then 2 * ‖F.Δ e' (ofRealVec (param3 e v t e'))‖ else 0) ≤
        6 * L_loc := by
      have hzero : ∀ e' ∈ (Finset.univ : Finset E), e' ∉ S3 →
          (if x ∈ F.edgeSupp e' then 2 * ‖F.Δ e' (ofRealVec (param3 e v t e'))‖ else 0) = 0 := by
        intro e' _ hnot
        have hne0 : e' ≠ e 0 := fun h => hnot (by simp [S3, h])
        have hne1 : e' ≠ e 1 := fun h => hnot (by simp [S3, h])
        have hne2 : e' ≠ e 2 := fun h => hnot (by simp [S3, h])
        have hp0 : ofRealVec (param3 e v t e') = 0 := by
          rw [← param3C_ofReal]
          funext j
          simp [param3C, hne0, hne1, hne2]
        simp [hp0, F.Δ_zero]
      rw [← Finset.sum_subset (Finset.subset_univ S3) hzero]
      have hterm : ∀ e' ∈ S3,
          (if x ∈ F.edgeSupp e' then 2 * ‖F.Δ e' (ofRealVec (param3 e v t e'))‖ else 0) ≤
            2 * L_loc := by
        intro e' _
        split_ifs
        · have hnorm_z : ∀ j, ‖ofRealVec (param3 e v t e') j‖ ≤ 1 := by
            intro j
            rw [← param3C_ofReal]
            have h3 := param3C_norm_le e hv (z := ofRealVec t) (r := 1 / 3) (by norm_num)
              (fun k => by simpa [ofRealVec,Complex.norm_real,Real.norm_eq_abs] using ht k) e' j
            linarith
          have hd := hb.Δ_bound e' (ofRealVec (param3 e v t e')) 1 zero_le_one le_rfl hnorm_z
          linarith
        · linarith [hb.posL]
      have hcard : (S3.card : ℝ) ≤ 3 := by
        have hle : S3.card ≤ 3 := by
          calc S3.card ≤ ({e 0} : Finset E).card + ({e 1, e 2} : Finset E).card :=
                Finset.card_union_le {e 0} {e 1, e 2}
            _ ≤ 1 + (({e 1} : Finset E).card + ({e 2} : Finset E).card) := by
                have := Finset.card_union_le ({e 1} : Finset E) {e 2}
                simp at this ⊢; omega
            _ = 3 := by simp
        exact_mod_cast hle
      calc (∑ e' ∈ S3, if x ∈ F.edgeSupp e' then 2 * ‖F.Δ e' (ofRealVec (param3 e v t e'))‖ else 0)
          ≤ ∑ _e' ∈ S3, (2 * L_loc) := Finset.sum_le_sum hterm
        _ = (S3.card : ℝ) * (2 * L_loc) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 3 * (2 * L_loc) := mul_le_mul_of_nonneg_right hcard (by linarith [hb.posL])
        _ = 6 * L_loc := by ring
    exact add_le_add h1 h2

/-- Volume-independent complex polydisc radius for 3-parameter slices. -/
def sliceRadius (L_loc : ℝ) : ℝ :=
  min (1 / 6) (Real.pi / (36 * L_loc))

theorem sliceRadius_pos {L_loc : ℝ} (hL : 0 < L_loc) : 0 < sliceRadius L_loc := by
  unfold sliceRadius
  have := Real.pi_pos
  exact lt_min (by norm_num) (by positivity)

theorem sliceRadius_le_sixth (L_loc : ℝ) : sliceRadius L_loc ≤ 1 / 6 :=
  min_le_left _ _

/-- Volume-independent effective site strength for 3-parameter slices. -/
def effStrength (J₀ L_loc : ℝ) : ℝ := J₀ + 6 * L_loc

/-- Volume-independent 0th-order QBP decay rate for 3-parameter slices (with `μ = 1`). -/
def sliceDecay (R K : ℕ) (J₀ L_loc : ℝ) : ℝ :=
  qbpDecayRate R K (effStrength J₀ L_loc) 1

theorem sliceDecay_pos {R K : ℕ} {J₀ L_loc : ℝ} (hJ : 0 ≤ J₀) (hL : 0 < L_loc) :
    0 < sliceDecay R K J₀ L_loc :=
  qbpDecayRate_pos (by unfold effStrength; linarith) zero_lt_one

/-- Volume-independent order-`k` Cauchy bound for 3-parameter QBP slices. -/
def cauchyBound (p : ℕ) (L_loc : ℝ) (k : ℕ) : ℝ :=
  (5 / sliceRadius L_loc) ^ k * (2 * (p : ℝ) * L_loc) * qbpExpMoment

theorem cauchyBound_nonneg (p : ℕ) {L_loc : ℝ} (hL : 0 < L_loc) (k : ℕ) :
    0 ≤ cauchyBound p L_loc k := by
  unfold cauchyBound
  have hρ := sliceRadius_pos hL
  have hM := qbpExpMoment_nonneg
  positivity

/-- Volume-independent 0th-order truncation error on `[-ρ/5, ρ/5]³` for `phi F.H - phi (F.HRegion U)`. -/
theorem slice_truncation_bound {R K d deg : ℕ} {J₀ C_vol L_loc : ℝ}
    (hb : F.UniformBound R K d deg J₀ C_vol L_loc)
    (e₀ : E) {v₀ : Fin p → ℝ} (hv₀ : UnitAxis v₀)
    (e : Fin 3 → E) {v : Fin 3 → Fin p → ℝ} (hv : ∀ k, UnitAxis (v k))
    {S : Finset V} (he₀S : F.edgeSupp e₀ ⊆ S) (r : ℕ)
    {t : Fin 3 → ℝ} (ht : ∀ k, |t k| ≤ sliceRadius L_loc / 5) :
    ‖Hubbard.Ward.TraceJet.phi F.H (edgeDir e₀ v₀) (param3 e v t) -
      Hubbard.Ward.TraceJet.phi (F.HRegion (G.ballSet S r)) (edgeDir e₀ v₀) (param3 e v t)‖ ≤
      qbpTruncConst R K d (effStrength J₀ L_loc) C_vol 1 S.card * (2 * (p : ℝ) * L_loc) *
        Real.exp (-sliceDecay R K J₀ L_loc * (r : ℝ)) := by
  have hρ6 : sliceRadius L_loc ≤ 1 / 6 := sliceRadius_le_sixth L_loc
  have hρ0 : 0 < sliceRadius L_loc := sliceRadius_pos hb.posL
  have ht3 : ∀ k, |t k| ≤ 1 / 3 := fun k => (ht k).trans (by linarith)
  have hU_sub : F.edgeSupp e₀ ⊆ G.ballSet S r := he₀S.trans (G.subset_ballSet S r)
  rw [phi_eq_qbpInt F.H_smooth F.H_herm, phi_eq_qbpInt (F.HRegion_smooth _) (F.HRegion_herm _),
    F.delta_H_eq, F.delta_HRegion_eq hU_sub, ← F.perturbedHam_HFull e v t,
    ← F.perturbedHam_HRegion e v t]
  have hne : (F.edgeSupp e₀).Nonempty := ⟨F.anchor e₀, F.anchor_mem e₀⟩
  have htrunc := qbpInt_truncation (F.perturbedHam_uniformBound hb e hv ht3) hb.poly_growth
    zero_lt_one hne he₀S r (A:=F.edgeDeriv e₀ v₀ (ofRealVec (param3 e v t e₀))) (F.edgeDeriv_mem_alg e₀ v₀ _)
  have hz_half : ∀ j, ‖ofRealVec (param3 e v t e₀) j‖ ≤ 1 / 2 := by
    intro j
    rw [← param3C_ofReal]
    have h3 := param3C_norm_le e hv (z := ofRealVec t) (r := sliceRadius L_loc / 5) (by positivity)
      (fun k => by simpa [ofRealVec,Complex.norm_real,Real.norm_eq_abs] using ht k) e₀ j
    linarith
  have hBnorm := F.edgeDeriv_norm_le hb e₀ hv₀ hz_half
  refine htrunc.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  refine mul_le_mul_of_nonneg_left hBnorm ?_
  unfold qbpTruncConst
  have h1 := LocalHam.truncConst_nonneg (R := R) (K := K) (d := d) (S_card := S.card)
    (J := J₀+6*L_loc) (by linarith [hb.base_bound.posJ, hb.posL]) hb.poly_growth.posC zero_lt_one
  linarith [qbpExpMoment_nonneg]

/-- Uniform volume-independent bounds on all partial derivatives up to order 4 along
`param3 e v` for any Hamiltonian `K₀ + ∑_{e' ∈ Γ} Δ_{e'}` (covering both `F.H` and `F.HRegion U`). -/
theorem slice_deriv_bounds_general {R K d deg : ℕ} {J₀ C_vol L_loc : ℝ}
    (hb : F.UniformBound R K d deg J₀ C_vol L_loc)
    (e₀ : E) {v₀ : Fin p → ℝ} (hv₀ : UnitAxis v₀)
    (e : Fin 3 → E) {v : Fin 3 → Fin p → ℝ} (hv : ∀ k, UnitAxis (v k))
    {K₀ : Op ι} (hK₀ : K₀.IsHermitian)
    (Γ : Finset E) (he₀Γ : e₀ ∈ Γ)
    {Hmap : Param E p → Op ι}
    (hH_smooth : ContDiff ℝ ∞ Hmap)
    (hH_herm : ∀ x, (Hmap x).IsHermitian)
    (hH_slice : ∀ t : Fin 3 → ℝ,
      Hmap (param3 e v t) = K₀ + ∑ e' ∈ Γ, F.Δ e' (param3C e v (ofRealVec t) e'))
    (hH_delta : ∀ t : Fin 3 → ℝ,
      Hubbard.Ward.TraceJet.δ (edgeDir e₀ v₀) Hmap (param3 e v t) =
        F.edgeDeriv e₀ v₀ (param3C e v (ofRealVec t) e₀)) :
    let P : Param E p → Op ι := Hubbard.Ward.TraceJet.phi Hmap (edgeDir e₀ v₀)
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
  intro P D1 D2 D3 D4
  let ρ := sliceRadius L_loc
  have hρ : 0 < ρ := sliceRadius_pos hb.posL
  have hρ6 : ρ ≤ 1 / 6 := sliceRadius_le_sixth L_loc
  have hρπ : ρ ≤ Real.pi / (36 * L_loc) := min_le_right _ _
  let S3 : Finset E := {e 0, e 1, e 2}
  let VC : (Fin 3 → ℂ) → Op ι := fun z => ∑ e' ∈ Γ, F.Δ e' (param3C e v z e')
  let BC : (Fin 3 → ℂ) → Op ι := fun z => F.edgeDeriv e₀ v₀ (param3C e v z e₀)
  have hVC_holo : ContDiff ℂ ∞ VC :=
    ContDiff.sum fun e' _ => (F.Δ_holo e').comp (param3C_holo e v e')
  have hBC_holo : ContDiff ℂ ∞ BC :=
    (F.edgeDeriv_holo e₀ v₀).comp (param3C_holo e v e₀)
  have hVC_bound : ∀ z : Fin 3 → ℂ, (∀ k, ‖z k‖ ≤ ρ) → ‖VC z‖ ≤ Real.pi / 4 := by
    intro z hz
    unfold VC
    have hzero : ∀ e' ∈ Γ, e' ∉ Γ ∩ S3 → F.Δ e' (param3C e v z e') = 0 := by
      intro e' he' hnot
      have hnotS : e' ∉ S3 := fun h => hnot (Finset.mem_inter.mpr ⟨he', h⟩)
      have hne0 : e' ≠ e 0 := fun h => hnotS (by simp [S3, h])
      have hne1 : e' ≠ e 1 := fun h => hnotS (by simp [S3, h])
      have hne2 : e' ≠ e 2 := fun h => hnotS (by simp [S3, h])
      have hp0 : param3C e v z e' = 0 := by funext j; simp [param3C, hne0, hne1, hne2]
      rw [hp0, F.Δ_zero]
    rw [← Finset.sum_subset Finset.inter_subset_left hzero]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ e' ∈ Γ ∩ S3, ‖F.Δ e' (param3C e v z e')‖ ≤ Real.pi / 12 := by
      intro e' _
      have hz3 : ∀ j, ‖param3C e v z e' j‖ ≤ 3 * ρ :=
        fun j => param3C_norm_le e hv hρ.le hz e' j
      have h3ρ1 : 3 * ρ ≤ 1 := by linarith
      have hd := hb.Δ_bound e' (param3C e v z e') (3 * ρ) (by positivity) h3ρ1 hz3
      have hmul : L_loc * (3 * ρ) ≤ Real.pi / 12 := by
        have h1 : ρ * (36 * L_loc) ≤ Real.pi := (le_div_iff₀ (by linarith [hb.posL] : 0 < 36 * L_loc)).mp hρπ
        linarith
      exact hd.trans hmul
    have hcard : ((Γ ∩ S3).card : ℝ) ≤ 3 := by
      have hle : (Γ ∩ S3).card ≤ 3 := by
        calc (Γ ∩ S3).card ≤ S3.card := Finset.card_le_card Finset.inter_subset_right
          _ ≤ ({e 0} : Finset E).card + ({e 1, e 2} : Finset E).card :=
              Finset.card_union_le {e 0} {e 1, e 2}
          _ ≤ 1 + (({e 1} : Finset E).card + ({e 2} : Finset E).card) := by
              have := Finset.card_union_le ({e 1} : Finset E) {e 2}
              simp at this ⊢; omega
          _ = 3 := by simp
      exact_mod_cast hle
    calc (∑ e' ∈ Γ ∩ S3, ‖F.Δ e' (param3C e v z e')‖)
        ≤ ∑ _e' ∈ Γ ∩ S3, (Real.pi / 12) := Finset.sum_le_sum hterm
      _ = ((Γ ∩ S3).card : ℝ) * (Real.pi / 12) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * (Real.pi / 12) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = Real.pi / 4 := by ring
  have hBC_bound : ∀ z : Fin 3 → ℂ, (∀ k, ‖z k‖ ≤ ρ) → ‖BC z‖ ≤ 2 * (p : ℝ) * L_loc := by
    intro z hz
    refine F.edgeDeriv_norm_le hb e₀ hv₀ fun j => ?_
    have h3 := param3C_norm_le e hv hρ.le hz e₀ j
    linarith
  let G0 : (Fin 3 → ℂ) → ℝ → Op ι := fun z t => heis (K₀ + VC z) t (BC z)
  let G1 : Fin 3 → (Fin 3 → ℂ) → ℝ → Op ι := fun j₁ z t => cpart j₁ (fun w => G0 w t) z
  let G2 : Fin 3 → Fin 3 → (Fin 3 → ℂ) → ℝ → Op ι :=
    fun j₁ j₂ z t => cpart j₂ (fun w => G1 j₁ w t) z
  let G3 : Fin 3 → Fin 3 → Fin 3 → (Fin 3 → ℂ) → ℝ → Op ι :=
    fun j₁ j₂ j₃ z t => cpart j₃ (fun w => G2 j₁ j₂ w t) z
  let G4 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → (Fin 3 → ℂ) → ℝ → Op ι :=
    fun j₁ j₂ j₃ j₄ z t => cpart j₄ (fun w => G3 j₁ j₂ j₃ w t) z
  have hMB : 0 ≤ 2 * (p : ℝ) * L_loc := by have := hb.posL; positivity
  obtain ⟨hb0, hb1, hb2, hb3, hb4⟩ :=
    qbp_polydisc_deriv4_bounds hK₀ hVC_holo hBC_holo hρ hMB hVC_bound hBC_bound
  have h0_holo : ∀ t, ContDiff ℂ ∞ (fun z => G0 z t) :=
    heis_holo_in_z K₀ hVC_holo hBC_holo
  have h1_holo : ∀ j₁ t, ContDiff ℂ ∞ (fun z => G1 j₁ z t) :=
    fun j₁ t => contDiff_cpart (h0_holo t) j₁
  have h2_holo : ∀ j₁ j₂ t, ContDiff ℂ ∞ (fun z => G2 j₁ j₂ z t) :=
    fun j₁ j₂ t => contDiff_cpart (h1_holo j₁ t) j₂
  have h3_holo : ∀ j₁ j₂ j₃ t, ContDiff ℂ ∞ (fun z => G3 j₁ j₂ j₃ z t) :=
    fun j₁ j₂ j₃ t => contDiff_cpart (h2_holo j₁ j₂ t) j₃
  have h0_joint : ContDiff ℝ ∞ (fun q : (Fin 3 → ℂ) × ℝ => G0 q.1 q.2) :=
    heis_joint_smooth K₀ hVC_holo hBC_holo
  have h1_joint : ∀ j₁, ContDiff ℝ ∞ (fun q : (Fin 3 → ℂ) × ℝ => G1 j₁ q.1 q.2) :=
    fun j₁ => cpart_joint_smooth h0_holo h0_joint j₁
  have h2_joint : ∀ j₁ j₂, ContDiff ℝ ∞ (fun q : (Fin 3 → ℂ) × ℝ => G2 j₁ j₂ q.1 q.2) :=
    fun j₁ j₂ => cpart_joint_smooth (h1_holo j₁) (h1_joint j₁) j₂
  have h3_joint : ∀ j₁ j₂ j₃,
      ContDiff ℝ ∞ (fun q : (Fin 3 → ℂ) × ℝ => G3 j₁ j₂ j₃ q.1 q.2) :=
    fun j₁ j₂ j₃ => cpart_joint_smooth (h2_holo j₁ j₂) (h2_joint j₁ j₂) j₃
  have h4_joint : ∀ j₁ j₂ j₃ j₄,
      ContDiff ℝ ∞ (fun q : (Fin 3 → ℂ) × ℝ => G4 j₁ j₂ j₃ j₄ q.1 q.2) :=
    fun j₁ j₂ j₃ j₄ => cpart_joint_smooth (h3_holo j₁ j₂ j₃) (h3_joint j₁ j₂ j₃) j₄
  have hcont_t : ∀ {G : (Fin 3 → ℂ) → ℝ → Op ι},
      ContDiff ℝ ∞ (fun q : (Fin 3 → ℂ) × ℝ => G q.1 q.2) →
      ∀ z, Continuous (fun t => G z t) := fun hG z =>
    hG.continuous.comp (continuous_const.prodMk continuous_id)
  have hP_smooth : ContDiff ℝ ∞ P :=
    Hubbard.Ward.TraceJet.smooth_phi hH_smooth hH_herm _
  have hD1_smooth : ∀ j₁, ContDiff ℝ ∞ (D1 j₁) :=
    fun j₁ => Hubbard.Ward.TraceJet.smooth hP_smooth _
  have hD2_smooth : ∀ j₁ j₂, ContDiff ℝ ∞ (D2 j₁ j₂) :=
    fun j₁ j₂ => Hubbard.Ward.TraceJet.smooth (hD1_smooth j₁) _
  have hD3_smooth : ∀ j₁ j₂ j₃, ContDiff ℝ ∞ (D3 j₁ j₂ j₃) :=
    fun j₁ j₂ j₃ => Hubbard.Ward.TraceJet.smooth (hD2_smooth j₁ j₂) _
  have hδ_slice : ∀ {f : Param E p → Op ι}, ContDiff ℝ ∞ f →
      ∀ (j : Fin 3) (x : Fin 3 → ℝ),
      HasDerivAt (fun s : ℝ => f (param3 e v (x + s • Pi.single j 1)))
        (Hubbard.Ward.TraceJet.δ (edgeDir (e j) (v j)) f (param3 e v x)) 0 := by
    intro f hf j x
    have hfun : (fun s : ℝ => f (param3 e v (x + s • Pi.single j 1))) =
        fun s : ℝ => f (param3 e v x + s • edgeDir (e j) (v j)) :=
      funext fun s => by rw [param3_add_single]
    rw [hfun]
    have hline : HasDerivAt (fun s : ℝ => param3 e v x + s • edgeDir (e j) (v j))
        (edgeDir (e j) (v j)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (edgeDir (e j) (v j))).const_add (param3 e v x)
    have hcomp := (hf.differentiable (by simp) (param3 e v x + (0:ℝ) • edgeDir (e j) (v j))).hasFDerivAt.comp_hasDerivAt (0:ℝ) hline
    simpa [Hubbard.Ward.TraceJet.δ,Function.comp_def] using! hcomp
  have hEq0 : ∀ x : Fin 3 → ℝ, P (param3 e v x) = ∫ t : ℝ, (qbpKernel t : ℂ) • G0 (ofRealVec x) t := by
    intro x
    change Hubbard.Ward.TraceJet.phi Hmap (edgeDir e₀ v₀) (param3 e v x) = _
    rw [phi_eq_qbpInt hH_smooth hH_herm, hH_slice, hH_delta]
    rfl
  have hEq1 : ∀ j₁ (x : Fin 3 → ℝ), (∀ k, |x k| < 4 * ρ / 5) →
      D1 j₁ (param3 e v x) = ∫ t : ℝ, (qbpKernel t : ℂ) • G1 j₁ (ofRealVec x) t := by
    intro j₁ x hx
    have hd1 := hδ_slice hP_smooth j₁ x
    have hd2 := hasDerivAt_qbp_integral_coord h0_holo (hcont_t h0_joint)
      (fun j => hcont_t (h1_joint j)) (R := 4 * ρ / 5) hMB (by positivity)
      (fun t z hz => hb0 t z fun k => (hz k).trans (by linarith))
      (fun j t z hz => hb1 j t z hz) j₁ hx
    have heq : (fun s : ℝ => P (param3 e v (x + s • Pi.single j₁ 1))) =
        fun s : ℝ => ∫ t : ℝ, (qbpKernel t : ℂ) • G0 (ofRealVec (x + s • Pi.single j₁ 1)) t :=
      funext fun s => hEq0 _
    rw [heq] at hd1
    exact hd1.unique hd2
  have hEq2 : ∀ j₁ j₂ (x : Fin 3 → ℝ), (∀ k, |x k| < 3 * ρ / 5) →
      D2 j₁ j₂ (param3 e v x) = ∫ t : ℝ, (qbpKernel t : ℂ) • G2 j₁ j₂ (ofRealVec x) t := by
    intro j₁ j₂ x hx
    have hd1 := hδ_slice (hD1_smooth j₁) j₂ x
    have hd2 := hasDerivAt_qbp_integral_coord (h1_holo j₁) (hcont_t (h1_joint j₁))
      (fun j => hcont_t (h2_joint j₁ j)) (R := 3 * ρ / 5) (by positivity) (by positivity)
      (fun t z hz => hb1 j₁ t z fun k => (hz k).trans (by linarith))
      (fun j t z hz => hb2 j₁ j t z hz) j₂ hx
    have hε : 0 < 4 * ρ / 5 - 3 * ρ / 5 := by linarith
    have hev : (fun s : ℝ => D1 j₁ (param3 e v (x + s • Pi.single j₂ 1))) =ᶠ[𝓝 0]
        fun s : ℝ => ∫ t : ℝ, (qbpKernel t : ℂ) • G1 j₁ (ofRealVec (x + s • Pi.single j₂ 1)) t := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s hs
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
      refine hEq1 j₁ _ fun k => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k = j₂
      · subst hk; simp only [Pi.single_eq_same, mul_one]
        have := abs_add_le (x k) s; linarith [hx k]
      · simp only [Pi.single_eq_of_ne hk, mul_zero, add_zero]; linarith [hx k]
    exact (hd1.congr_of_eventuallyEq hev.symm).unique hd2
  have hEq3 : ∀ j₁ j₂ j₃ (x : Fin 3 → ℝ), (∀ k, |x k| < 2 * ρ / 5) →
      D3 j₁ j₂ j₃ (param3 e v x) = ∫ t : ℝ, (qbpKernel t : ℂ) • G3 j₁ j₂ j₃ (ofRealVec x) t := by
    intro j₁ j₂ j₃ x hx
    have hd1 := hδ_slice (hD2_smooth j₁ j₂) j₃ x
    have hd2 := hasDerivAt_qbp_integral_coord (h2_holo j₁ j₂) (hcont_t (h2_joint j₁ j₂))
      (fun j => hcont_t (h3_joint j₁ j₂ j)) (R := 2 * ρ / 5) (by positivity) (by positivity)
      (fun t z hz => hb2 j₁ j₂ t z fun k => (hz k).trans (by linarith))
      (fun j t z hz => hb3 j₁ j₂ j t z hz) j₃ hx
    have hε : 0 < 3 * ρ / 5 - 2 * ρ / 5 := by linarith
    have hev : (fun s : ℝ => D2 j₁ j₂ (param3 e v (x + s • Pi.single j₃ 1))) =ᶠ[𝓝 0]
        fun s : ℝ => ∫ t : ℝ, (qbpKernel t : ℂ) • G2 j₁ j₂ (ofRealVec (x + s • Pi.single j₃ 1)) t := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s hs
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
      refine hEq2 j₁ j₂ _ fun k => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k = j₃
      · subst hk; simp only [Pi.single_eq_same, mul_one]
        have := abs_add_le (x k) s; linarith [hx k]
      · simp only [Pi.single_eq_of_ne hk, mul_zero, add_zero]; linarith [hx k]
    exact (hd1.congr_of_eventuallyEq hev.symm).unique hd2
  have hEq4 : ∀ j₁ j₂ j₃ j₄ (x : Fin 3 → ℝ), (∀ k, |x k| < ρ / 5) →
      D4 j₁ j₂ j₃ j₄ (param3 e v x) = ∫ t : ℝ, (qbpKernel t : ℂ) • G4 j₁ j₂ j₃ j₄ (ofRealVec x) t := by
    intro j₁ j₂ j₃ j₄ x hx
    have hd1 := hδ_slice (hD3_smooth j₁ j₂ j₃) j₄ x
    have hd2 := hasDerivAt_qbp_integral_coord (h3_holo j₁ j₂ j₃) (hcont_t (h3_joint j₁ j₂ j₃))
      (fun j => hcont_t (h4_joint j₁ j₂ j₃ j)) (R := ρ / 5) (by positivity) (by positivity)
      (fun t z hz => hb3 j₁ j₂ j₃ t z fun k => (hz k).trans (by linarith))
      (fun j t z hz => hb4 j₁ j₂ j₃ j t z hz) j₄ hx
    have hε : 0 < 2 * ρ / 5 - ρ / 5 := by linarith
    have hev : (fun s : ℝ => D3 j₁ j₂ j₃ (param3 e v (x + s • Pi.single j₄ 1))) =ᶠ[𝓝 0]
        fun s : ℝ => ∫ t : ℝ, (qbpKernel t : ℂ) • G3 j₁ j₂ j₃ (ofRealVec (x + s • Pi.single j₄ 1)) t := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s hs
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
      refine hEq3 j₁ j₂ j₃ _ fun k => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k = j₄
      · subst hk; simp only [Pi.single_eq_same, mul_one]
        have := abs_add_le (x k) s; linarith [hx k]
      · simp only [Pi.single_eq_of_ne hk, mul_zero, add_zero]; linarith [hx k]
    exact (hd1.congr_of_eventuallyEq hev.symm).unique hd2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hEq0 x]
    simpa [cauchyBound] using norm_qbp_integral_le hMB (hcont_t h0_joint _)
      (fun t => hb0 t (ofRealVec x) fun k => by simpa [ofRealVec] using (hx k).trans (by linarith))
  · intro j₁ x hx
    rw [hEq1 j₁ x (fun k => lt_of_le_of_lt (hx k) (by linarith))]
    simpa [cauchyBound] using norm_qbp_integral_le (by positivity) (hcont_t (h1_joint j₁) _)
      (fun t => hb1 j₁ t (ofRealVec x) fun k => by simpa [ofRealVec] using (hx k).trans (by linarith))
  · intro j₁ j₂ x hx
    rw [hEq2 j₁ j₂ x (fun k => lt_of_le_of_lt (hx k) (by linarith))]
    simpa [cauchyBound] using norm_qbp_integral_le (by positivity) (hcont_t (h2_joint j₁ j₂) _)
      (fun t => hb2 j₁ j₂ t (ofRealVec x) fun k => by simpa [ofRealVec] using (hx k).trans (by linarith))
  · intro j₁ j₂ j₃ x hx
    rw [hEq3 j₁ j₂ j₃ x (fun k => lt_of_le_of_lt (hx k) (by linarith))]
    simpa [cauchyBound] using norm_qbp_integral_le (by positivity) (hcont_t (h3_joint j₁ j₂ j₃) _)
      (fun t => hb3 j₁ j₂ j₃ t (ofRealVec x) fun k => by simpa [ofRealVec] using (hx k).trans (by linarith))
  · intro j₁ j₂ j₃ j₄ x hx
    rw [hEq4 j₁ j₂ j₃ j₄ x (fun k => lt_of_le_of_lt (hx k) (by linarith))]
    simpa [cauchyBound] using norm_qbp_integral_le (by positivity) (hcont_t (h4_joint j₁ j₂ j₃ j₄) _)
      (fun t => hb4 j₁ j₂ j₃ j₄ t (ofRealVec x) fun k => by simpa [ofRealVec] using (hx k).trans (by linarith))

end LocalGaugeFamily

#print axioms LocalGaugeFamily.slice_truncation_bound
#print axioms LocalGaugeFamily.slice_deriv_bounds_general

end Hubbard.Ward.Locality

