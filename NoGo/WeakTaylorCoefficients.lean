module
public import NoGo.LocalityTaylor4
public import NoGo.LocalitySlice
public import NoGo.WeakJoinDerivList
public import NoGo.WardBridgeJet

@[expose] public section
noncomputable section
namespace Hubbard.Ward.Locality
open Matrix Finset Spectral TraceJet Hubbard.Ward.Weak
open scoped ContDiff Matrix.Norms.L2Operator

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Iterated real derivatives stay inside any finite-dimensional local
operator algebra containing the actual real family. -/
theorem derivsList_mem_local (S : Subalgebra ℂ (Op ι))
    {f : X → Op ι} (hf : ContDiff ℝ ∞ f) (hm : ∀ x, f x ∈ S) (vs : List X) :
    ∀ x, derivsList vs f x ∈ S := by
  induction vs with
  | nil => exact hm
  | cons v vs ih =>
    intro x
    exact LocalGaugeFamily.fderiv_mem_subalgebra S ((derivsList_smooth hf vs).differentiable (by simp) x) ih v

/-- Real directional derivatives of Hermitian-valued maps remain Hermitian. -/
theorem derivsList_hermitian {f : X → Op ι}
    (hf : ContDiff ℝ ∞ f) (hm : ∀ x, (f x).IsHermitian) (vs : List X) :
    ∀ x, (derivsList vs f x).IsHermitian := by
  induction vs with
  | nil => exact hm
  | cons v vs ih =>
    intro x
    exact isHermitian_delta (derivsList_smooth hf vs) ih v x

theorem derivsList_ofFn_iterated {f : X → Op ι}
    (hf : ContDiff ℝ ∞ f) {k : ℕ} (v : Fin k → X) (x : X) :
    derivsList (List.ofFn v) f x = iteratedFDeriv ℝ k f x v := by
  let l := List.ofFn v
  have hl : l.length = k := List.length_ofFn
  have he : (fun i : Fin l.length => l[i]) = v ∘ Fin.cast hl := by
    funext i
    simp [l,Function.comp_def]
    apply congrArg v
    apply Fin.ext
    rfl
  have ht (j : ℕ) (hjk : j = k) :
      iteratedFDeriv ℝ j f x (v ∘ Fin.cast hjk) = iteratedFDeriv ℝ k f x v := by
    subst j
    rfl
  have h := derivsList_eq_iteratedFDeriv hf l x
  rw [he, ht l.length hl] at h
  exact h

theorem iteratedFDeriv_mem_local (S : Subalgebra ℂ (Op ι))
    {f : X → Op ι} (hf : ContDiff ℝ ∞ f) (hm : ∀ x, f x ∈ S)
    {k : ℕ} (v : Fin k → X) (x : X) :
    iteratedFDeriv ℝ k f x v ∈ S := by
  rw [← derivsList_ofFn_iterated hf v x]
  exact derivsList_mem_local S hf hm _ x

theorem iteratedFDeriv_hermitian {f : X → Op ι}
    (hf : ContDiff ℝ ∞ f) (hm : ∀ x, (f x).IsHermitian)
    {k : ℕ} (v : Fin k → X) (x : X) :
    (iteratedFDeriv ℝ k f x v).IsHermitian := by
  rw [← derivsList_ofFn_iterated hf v x]
  exact derivsList_hermitian hf hm _ x

variable {E : Type} {p : ℕ}

/-- Ordered basis Taylor coefficients. The normalization is exactly the
factorial used by KernelTaylorBasis.basisTaylor4_complexPoly_realJet. -/
def taylor4Coefficients (F : E → (Fin p → ℝ) → Op ι) : Taylor4Coeffs E p ι :=
  fun e n a => (((n.val+1).factorial : ℂ)⁻¹) •
    iteratedFDeriv ℝ (n.val+1) (F e) 0 (fun i => Pi.single (a i) (1:ℝ))

theorem taylor4Coefficients_local (F : E → (Fin p → ℝ) → Op ι)
    (S : E → Subalgebra ℂ (Op ι)) (hf : ∀ e, ContDiff ℝ ∞ (F e))
    (hm : ∀ e x, F e x ∈ S e) (e : E) (n : Fin 4) (a : Fin (n.val+1) → Fin p) :
    taylor4Coefficients F e n a ∈ S e :=
  (S e).smul_mem (iteratedFDeriv_mem_local (S e) (hf e) (hm e) _ _) _

theorem taylor4Coefficients_hermitian (F : E → (Fin p → ℝ) → Op ι)
    (hf : ∀ e, ContDiff ℝ ∞ (F e))
    (hm : ∀ e x, (F e x).IsHermitian) (e : E) (n : Fin 4) (a : Fin (n.val+1) → Fin p) :
    (taylor4Coefficients F e n a).IsHermitian := by
  unfold taylor4Coefficients
  exact (iteratedFDeriv_hermitian (hf e) (hm e) _ _).smul (by simp [IsSelfAdjoint,Complex.star_def])

theorem taylor4Coefficients_bound (F : E → (Fin p → ℝ) → Op ι)
    {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ e (n : Fin 4) (a : Fin (n.val+1) → Fin p),
      ‖iteratedFDeriv ℝ (n.val+1) (F e) 0 (fun i => Pi.single (a i) (1:ℝ))‖ ≤ B) :
    ∀ e n a, ‖taylor4Coefficients F e n a‖ ≤ B := by
  intro e n a
  unfold taylor4Coefficients
  rw [norm_smul,norm_inv,Complex.norm_natCast]
  have hk : (1:ℝ) ≤ (n.val+1).factorial := by exact_mod_cast Nat.factorial_pos (n.val+1)
  have hi : ((n.val+1).factorial : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk
  calc _ ≤ 1 * B := mul_le_mul hi (hb e n a) (norm_nonneg _) (by norm_num)
       _ = B := one_mul _

#print axioms iteratedFDeriv_mem_local
#print axioms iteratedFDeriv_hermitian
#print axioms taylor4Coefficients_local
#print axioms taylor4Coefficients_hermitian
#print axioms taylor4Coefficients_bound

end Hubbard.Ward.Locality

