module
public import NoGo.WardGibbs
public import NoGo.WardCharge

@[expose] public section
noncomputable section
namespace Hubbard.Ward.Spectral
open NormedSpace Matrix Finset Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section Basis

/-- A fixed change of basis. Differentiation never requires varying a basis
of eigenvectors through a spectral crossing. -/
abbrev adjointBy (U : unitary (Op ι)) := Unitary.conjStarAlgAut ℂ (Op ι) U

lemma tr_adjointBy (U : unitary (Op ι)) (A : Op ι) :
    trace (adjointBy U A) = trace A := by
  rw [adjointBy,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,U.property.1, Matrix.one_mul]

lemma exp_adjointBy (U : unitary (Op ι)) (A : Op ι) :
    exp (adjointBy U A) = adjointBy U (exp A) :=
  Matrix.exp_units_conj (Unitary.toUnits U) A

lemma d_adjointBy (U : unitary (Op ι)) {A : ℝ → Op ι} {B : Op ι} {t : ℝ}
    (h : HasDerivAt A B t) :
    HasDerivAt (fun s => adjointBy U (A s)) (adjointBy U B) t :=
  (h.const_mul (U : Op ι)).mul_const (star (U : Op ι))

theorem dexp_adjointBy (U : unitary (Op ι)) (A B : Op ι) :
    fderiv ℝ exp (adjointBy U A) (adjointBy U B) = adjointBy U (fderiv ℝ exp A B) := by
  let K (t : ℝ) := A + t • B
  have hK : HasDerivAt K B 0 := by simpa [K] using
    (((hasDerivAt_id' (0:ℝ)).smul_const B).const_add A)
  have hd := (exp_differentiable _).comp_hasDerivAt _ (d_adjointBy U hK)
  have h := d_adjointBy U ((exp_differentiable _).comp_hasDerivAt _ hK)
  simp only [Function.comp_def,K,zero_smul,add_zero,exp_adjointBy] at hd h
  exact hd.unique h

theorem trace_dexp_diag (k : ι → ℝ) (B : Op ι) :
    trace (fderiv ℝ exp (diag k) B) = trace (B * exp (diag k)) := by
  simp only [trace, Matrix.diag_apply, frechet_exp,diag_exp,quotientExp,ite_true]
  simp only [diag, mul_diagonal,mul_comm]

theorem trace_dexp {A : Op ι} (ha : A.IsHermitian) (B : Op ι) :
    trace (fderiv ℝ exp A B) = trace (B * exp A) := by
  let U := ha.eigenvectorUnitary
  have h : A = adjointBy U (diag ha.eigenvalues) := ha.spectral_theorem
  let X := (adjointBy U).symm B
  have hb : B = adjointBy U X := (StarAlgEquiv.apply_symm_apply _ _).symm
  rw [h,hb,dexp_adjointBy,tr_adjointBy,exp_adjointBy,← map_mul,tr_adjointBy,trace_dexp_diag]

end Basis

def trCLM (ι : Type) [Fintype ι] : Matrix ι ι ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.traceLinearMap ι ℝ ℂ)

theorem trace_exp_hasDeriv {A : ℝ → Op ι} {B : Op ι} {t : ℝ} (h : HasDerivAt A B t)
    (ha : (A t).IsHermitian) :
    HasDerivAt (fun s => trace (exp (A s))) (trace (B * exp (A t))) t := by
  rw [← trace_dexp ha]
  exact (trCLM ι).hasFDerivAt.comp_hasDerivAt _
    ((exp_differentiable _).comp_hasDerivAt _ h)

end Hubbard.Ward.Spectral
