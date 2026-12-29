module

public import NoGo.WardGibbs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

/-!
# Actual Fréchet differentiations for the unnormalized trace

The previously separated noncommutative polynomial is recovered from
ordinary directional derivatives of operator-valued C∞ functions.
-/

noncomputable section
namespace Hubbard.Ward.TraceJet

open scoped ContDiff Matrix.Norms.L2Operator
open Spectral Matrix

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

section Generic
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def δ (u : X) (F : X → Y) (x : X) := fderiv ℝ F x u

theorem smooth {F : X → Y} (h : ContDiff ℝ ∞ F) (u : X) : ContDiff ℝ ∞ (δ u F) :=
  (h.contDiff_fderiv_apply (m:=∞) (by simp)).comp
    (contDiff_id.prodMk (contDiff_const (c:=u)))

theorem delta_scale (u : X) (r : ℝ) (F : X → Y) :
    δ u (r • F) = r • δ u F := by
  funext x
  simp only [δ,fderiv_const_smul_field,Pi.smul_apply]
  rfl

theorem delta_add {F H : X → Y} (u : X) (hf : ContDiff ℝ ∞ F) (hh : ContDiff ℝ ∞ H) :
    δ u (F + H) = δ u F + δ u H := by
  funext x
  simp only [δ,Pi.add_apply,fderiv_add (hf.differentiable (by simp) x)
    (hh.differentiable (by simp) x)]
  rfl

theorem delta_const (u : X) (y : Y) : δ u (fun _ => y) = 0 := by
  funext x
  simp [δ]

end Generic

section Ring
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem delta_mul {F H : X → A} (u : X) (hf : ContDiff ℝ ∞ F) (hh : ContDiff ℝ ∞ H) :
    δ u (F * H) = δ u F * H + F * δ u H := by
  funext x
  simp only [δ,Pi.add_apply,Pi.mul_apply,fderiv_mul' (hf.differentiable (by simp) x)
    (hh.differentiable (by simp) x),add_comm]
  rfl

theorem smooth_J {F H : X → A} (hf : ContDiff ℝ ∞ F) (hh : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (J F H) := (hf.mul hh).add (hh.mul hf)

theorem delta_J {F H : X → A} (u : X) (hf : ContDiff ℝ ∞ F) (hh : ContDiff ℝ ∞ H) :
    δ u (J F H) = J (δ u F) H + J F (δ u H) := by
  rw [J,delta_add u (F:=F*H) (H:=H*F) (hf.mul hh) (hh.mul hf),delta_mul u hf hh,delta_mul u hh hf,J,J]
  abel

def step (u : X) (P O : X → A) := δ u O + δ u O + J P O

theorem smooth_step {P O : X → A} (u : X) (hp : ContDiff ℝ ∞ P)
    (ho : ContDiff ℝ ∞ O) : ContDiff ℝ ∞ (step u P O) :=
  ((smooth ho u).add (smooth ho u)).add (smooth_J hp ho)

def samples (P Q R S : X → A) (v w t x : X) : Jet4 A :=
  ⟨P x,Q x,R x,S x,δ v P x,δ w P x,δ t P x,δ w Q x,δ t Q x,δ t R x,
    δ w (δ v P) x,δ t (δ v P) x,δ t (δ w P) x,δ t (δ w Q) x,δ t (δ w (δ v P)) x⟩

theorem smooth_add {F H : X → A} (hf : ContDiff ℝ ∞ F) (hh : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (F+H) := hf.add hh

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAlgebra ℝ A] in
theorem step_J (F H : X → A) (x : X) : J F H x = J (F x) (H x) := rfl

theorem step_raw {P Q R S : X → A}
    (hp : ContDiff ℝ ∞ P) (hq : ContDiff ℝ ∞ Q) (hr : ContDiff ℝ ∞ R)
    (v w t x : X) :
    step t S (step w R (step v Q P)) x = (samples P Q R S v w t x).raw := by
  simp (disch := repeat' first | assumption | apply smooth | apply smooth_J |
    apply smooth_add) only [step,delta_add,delta_J]
  simp only [samples,Jet4.raw,Jet4.m₁₂,Jet4.m₃,Jet4.m₄,Jet4.m₃₄',P2,
    Pi.add_apply,step_J]
  simp only [J,add_mul,mul_add]
  abel
end Ring

section Matrices
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def tr : Op ι →L[ℝ] ℂ := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap

theorem delta_trace {F : X → Op ι} (u : X) (hf : ContDiff ℝ ∞ F) :
    δ u (fun x => trace (F x)) = fun x => trace (δ u F x) := by
  funext x
  have hF := ((tr (ι:=ι)).hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt)
  change fderiv ℝ (tr ∘ F) x u = tr (fderiv ℝ F x u)
  rw [hF.fderiv]
  rfl

def pair (O ρ : X → Op ι) (x : X) := trace (O x * ρ x)
def Law (u : X) (P ρ : X → Op ι) : Prop :=
  ∀ x, δ u ρ x + δ u ρ x = J (P x) (ρ x)

theorem cyclic_step (O P ρ Y Z : Op ι) (h : Z+Z = J P ρ) :
    2 * trace (Y * ρ + O * Z) = trace ((Y+Y + J P O) * ρ) := by
  rw [trace_add,mul_add,two_mul,two_mul,← trace_add,← trace_add,
    ← Matrix.add_mul,← Matrix.mul_add,h,J,J,
    Matrix.add_mul,trace_add,Matrix.mul_add,Matrix.add_mul,trace_add,trace_add,
    ← Matrix.mul_assoc O ρ,trace_mul_comm (O*ρ)]
  simp only [Matrix.add_mul,trace_add,Matrix.mul_assoc]
  abel

theorem delta_pair {O P ρ : X → Op ι} {u : X} (ho : ContDiff ℝ ∞ O)
    (hρ : ContDiff ℝ ∞ ρ) (hp : Law u P ρ) :
    δ u (pair O ρ) = (1/2:ℝ) • pair (step u P O) ρ := by
  change δ u (fun x => trace ((O*ρ) x)) = _
  rw [delta_trace u (F:=O*ρ) (ho.mul hρ),delta_mul u ho hρ]
  funext x
  simp only [Pi.smul_apply,Pi.add_apply,Pi.mul_apply,pair,step,step_J,Complex.real_smul]
  push_cast
  linear_combination (cyclic_step (O x) (P x) (ρ x) (δ u O x) (δ u ρ x) (hp x)) / 2

theorem delta_partition {P ρ : X → Op ι} {u : X}
    (hρ : ContDiff ℝ ∞ ρ) (hp : Law u P ρ) :
    δ u (fun x => trace (ρ x)) = pair P ρ := by
  rw [delta_trace _ hρ]
  funext x
  have h := congrArg trace (hp x)
  rw [trace_add,J,trace_add,trace_mul_comm (ρ x)] at h
  unfold pair
  linear_combination h / 2

def fourth (F : X → ℂ) (u v w t x : X) := δ t (δ w (δ v (δ u F))) x

/-- The fourth derivative identity with all scalar factors, before
evaluation at the Gibbs base point. -/
theorem fourth_trace {P Q R S ρ : X → Op ι} {u v w t : X}
    (hρ : ContDiff ℝ ∞ ρ) (hp : ContDiff ℝ ∞ P) (hq : ContDiff ℝ ∞ Q)
    (hr : ContDiff ℝ ∞ R)
    (h₁ : Law u P ρ) (h₂ : Law v Q ρ) (h₃ : Law w R ρ) (h₄ : Law t S ρ)
    (x : X) :
    8 * fourth (fun y => trace (ρ y)) u v w t x =
      trace ((samples P Q R S v w t x).raw * ρ x) := by
  rw [fourth,delta_partition hρ h₁,delta_pair hp hρ h₂,delta_scale,
    delta_pair (smooth_step v hq hp) hρ h₃,delta_scale,delta_scale,
    delta_pair (smooth_step w hr (smooth_step v hq hp)) hρ h₄]
  simp only [Pi.smul_apply,pair,step_raw hp hq hr,Complex.real_smul]
  push_cast
  ring

#print axioms step_raw
#print axioms fourth_trace

end Matrices
end Hubbard.Ward.TraceJet
