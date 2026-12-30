module
public import NoGo.Range
public import NoGo.WardAlgebra
@[expose] public section

/-!
# Matching the Fock-space and matrix norms

The matrix indices here are the *full* spinful occupation configurations.
The operator norm uses the Euclidean, not the pointwise, norm on columns.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Matrix
open scoped Matrix.Norms.L2Operator

variable {Δ R : ℕ} {G : Graph Δ} {A B : Op G} {l u b w a : ℝ}

theorem stateLength_eq_L2 (x : State G) : stateLength x = ‖WithLp.toLp 2 x‖ := by
  rw [stateLength,dotR_eq_sum,PiLp.norm_eq_of_L2]

theorem opBound_iff_matrix (ha : 0 ≤ a) : OpBound A a ↔ ‖LinearMap.toMatrix' A‖ ≤ a := by
  constructor
  · intro h
    rw [Matrix.cstar_norm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ ha
    intro v
    have h' := h (WithLp.ofLp v)
    rw [stateLength_eq_L2,stateLength_eq_L2,← LinearMap.toMatrix'_mulVec] at h'
    exact h'
  · intro h v
    rw [stateLength_eq_L2,stateLength_eq_L2,← LinearMap.toMatrix'_mulVec]
    exact (Matrix.l2_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

theorem matrix_dag (A : Op G) :
    LinearMap.toMatrix' (dag A) = (LinearMap.toMatrix' A)ᴴ :=
  Matrix.toMatrix'_mulVecLin _

theorem matrix_bracket (A B : Op G) :
    LinearMap.toMatrix' (bracket A B) =
      Hubbard.Ward.Cmt (LinearMap.toMatrix' A) (LinearMap.toMatrix' B) := by
  rw [bracket,map_sub,LinearMap.toMatrix'_mul,LinearMap.toMatrix'_mul,Hubbard.Ward.Cmt]

theorem matrix_hermitian_iff (A : Op G) :
    (LinearMap.toMatrix' A).IsHermitian ↔ dag A = A := by
  rw [Matrix.IsHermitian,← matrix_dag,LinearMap.toMatrix'.injective.eq_iff]

theorem phys_matrix_hermitian (C : Couplings G l u b w R) (hb : 0 < b) :
    (LinearMap.toMatrix' (phys C.K C.K C.W)).IsHermitian :=
  (matrix_hermitian_iff _).mpr (dag_unique
    (phys_adjoint C.kHerm C.kHerm (psd_of_gap hb.le C.wGap).isHermitian))

#print axioms opBound_iff_matrix
#print axioms phys_matrix_hermitian
end Hubbard.GraphPair.Reflect.Extended.Triplet
