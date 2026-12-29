module
public import NoGo.ThermoCurvature

@[expose] public section
noncomputable section
namespace Hubbard.Ward.Spectral
open NormedSpace Matrix Finset Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Mixed derivative of the unnormalized trace. Path A differentiates in
one direction while B is the tangent in the other direction. -/
theorem trace_exp_mixed {A B : ℝ → Op ι} {Y T : Op ι} {t : ℝ}
    (h : HasDerivAt A Y t) (hB : HasDerivAt B T t) :
    HasDerivAt (fun s => trace (B s * exp (A s)))
      (trace (T * exp (A t) + B t * fderiv ℝ exp (A t) Y)) t := by
  exact (trCLM ι).hasFDerivAt.comp_hasDerivAt _
    (hB.mul ((exp_differentiable _).comp_hasDerivAt _ h))

theorem trace_diag (k : ι → ℝ) :
    trace (exp (diag k)) = (Z k:ℂ) := by
  rw [diag_exp]
  simp only [Z,trace,Matrix.diag_apply,diag,diagonal_apply_eq,Complex.ofReal_sum]

theorem trace_mean (k : ι → ℝ) (B : Op ι) :
    trace (B * exp (diag k)) / (Z k:ℂ) = state k B := by
  rw [diag_exp,state_apply]
  simp only [trace,Matrix.diag_apply,diag,mul_diagonal,prob,
    Complex.ofReal_div,sum_div]
  exact sum_congr rfl fun _ _ => by ring

theorem trace_dressed (k : ι → ℝ) (B : Op ι) :
    trace (Bᴴ * fderiv ℝ exp (diag k) B) / (Z k:ℂ) = (duhamel k B:ℂ) := by
  rw [trace_mul_comm]
  simp only [trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    frechet_exp,duhamel,sum_div,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_div,sqNormC]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem normalized_second (k : ι → ℝ) {B : Op ι} (hB : B.IsHermitian) (T : Op ι) :
    (trace (T * exp (diag k) + B * fderiv ℝ exp (diag k) B)).re / Z k =
      (state k T).re + duhamel k B := by
  have h := trace_dressed k B
  rw [hB.eq] at h
  rw [← Complex.div_ofReal_re,trace_add,add_div,trace_mean,h,Complex.add_re,Complex.ofReal_re]

/-- Real trace partition function in a fixed finite sector. -/
def part (A : ℝ → Op ι) (s : ℝ) := (trace (exp (A s))).re

theorem part_pos [Nonempty ι] {A : ℝ → Op ι} {s : ℝ} (h : (A s).IsHermitian) :
    0 < part A s := by
  have hz : A s = adjointBy h.eigenvectorUnitary (diag h.eigenvalues) := h.spectral_theorem
  rw [part,hz,exp_adjointBy,tr_adjointBy,trace_diag,Complex.ofReal_re]
  exact Z_pos _

lemma real_deriv {f : ℝ → ℂ} {b : ℂ} {t : ℝ} (h : HasDerivAt f b t) :
    HasDerivAt (fun s => (f s).re) b.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ h

/-- The symmetric curvature computed from finite matrices, allowing a
nonzero equilibrium current at nonzero flux. -/
theorem part_curvature [Nonempty ι] (β : ℝ) {A B : ℝ → Op ι} {T : Op ι}
    (ha : ∀ s, (A s).IsHermitian) (h : ∀ s, HasDerivAt A (B s) s)
    (hB : HasDerivAt B T 0) :
    Curvature (free β (part A))
      (-(((trace (T * exp (A 0) + B 0 * fderiv ℝ exp (A 0) (B 0))).re * part A 0 -
      (trace (B 0 * exp (A 0))).re * (trace (B 0 * exp (A 0))).re) / (part A 0)^2) / β) :=
  curvature_log (d:=fun s => (trace (B s * exp (A s))).re) β (fun s => part_pos (ha s))
    (fun s => real_deriv (trace_exp_hasDeriv (h s) (ha s)))
    (real_deriv (trace_exp_mixed (h 0) hB))

end Hubbard.Ward.Spectral
