module
public import NoGo.Paths
public import NoGo.Euler

@[expose] public section
noncomputable section
namespace Hubbard.GraphPair.Reflect
open Matrix SpinBasis Finset Filter
open scoped Topology

/-! # From finite CP steps to the exact finite-volume Gibbs exponential

A finite-dimensional coordinate equivalence is used in this module.
It is the up-particle / down-hole equivalence in the application. -/
variable {ι α κ V : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
  [Fintype κ] [DecidableEq κ] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V]

def represent (T : V ≃ₗ[ℂ] Mat ι) (G : EndM ι) : V →L[ℂ] V :=
  LinearMap.toContinuousLinearMap
    (T.symm.toLinearMap.comp (G.comp T.toLinearMap))

omit [Fintype ι] [DecidableEq ι] in
lemma represent_apply (T : V ≃ₗ[ℂ] Mat ι) (G : EndM ι) (v : V) :
    represent T G v = T.symm (G (T v)) := rfl

def inBasis (T : V ≃ₗ[ℂ] Mat ι) (H : V →L[ℂ] V) : EndM ι :=
  T.toLinearMap.comp (H.toLinearMap.comp T.symm.toLinearMap)

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional ℂ V] in
lemma inBasis_apply (T : V ≃ₗ[ℂ] Mat ι) (H : V →L[ℂ] V) (X : Mat ι) :
    inBasis T H X = T (H (T.symm X)) := rfl

lemma inBasis_pow (T : V ≃ₗ[ℂ] Mat ι) (G : EndM ι) (n : ℕ) :
    inBasis T (represent T G ^ n) = G ^ n := by
  apply LinearMap.ext
  intro X
  rw [inBasis_apply]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, represent_apply,
      T.apply_symm_apply, ih]

/-- The tagged trace is continuous because it is a linear functional on
a finite-dimensional space of endomorphisms. -/
def tagged (T : V ≃ₗ[ℂ] Mat ι) (label : ι → κ) : (V →L[ℂ] V) →ₗ[ℂ] ℂ where
  toFun H := projectedTrace label (inBasis T H)
  map_add' H G := by
    have eq (X : Mat ι) : inBasis T (H + G) X = inBasis T H X + inBasis T G X :=
      map_add T _ _
    simp only [projectedTrace,eq,Matrix.add_apply,← sum_add_distrib]
    refine Fintype.sum_congr _ _ fun k => Fintype.sum_congr _ _ fun i =>
      Fintype.sum_congr _ _ fun j => ?_
    split <;> simp
  map_smul' a H := by
    have eq (X : Mat ι) : inBasis T (a • H) X = a • inBasis T H X :=
      map_smul T _ _
    simp only [projectedTrace,eq,Matrix.smul_apply,RingHom.id_apply,Finset.smul_sum]
    refine Fintype.sum_congr _ _ fun k => Fintype.sum_congr _ _ fun i =>
      Fintype.sum_congr _ _ fun j => ?_
    split <;> simp

omit [FiniteDimensional ℂ V] in
lemma real_as_complex (r : ℝ) (v : V) : r • v = (r:ℂ) • v :=
  (IsScalarTower.algebraMap_smul ℂ r v).symm

lemma represent_step (T : V ≃ₗ[ℂ] Mat ι) {M : Mat ι} {W B : Matrix α α ℝ}
    (hm : M.IsHermitian) (hw : ∀ i j, W i j = ∑ a, B a i * B a j)
    (P : Mat ι) (N : α → Mat ι) {β : ℝ} (hb : 0 ≤ β) (n : ℕ) :
    represent T (wordMap (pathStep P (mix B N) ((n:ℝ)⁻¹ * β))
      (pathStep M (mix B N) ((n:ℝ)⁻¹ * β))) =
      1 + (n:ℝ)⁻¹ • ((-β) • represent T (splitGen P M N W)) +
        ((n:ℝ)⁻¹)^2 • (β^2 • represent T (squareTerm P M)) := by
  rw [wordMap_step hm hw P N (mul_nonneg (by positivity) hb)]
  apply ContinuousLinearMap.ext
  intro v
  change T.symm (((1:EndM ι) - _ + _) (T v)) =
    v + (n:ℝ)⁻¹ • ((-β) • represent T (splitGen P M N W) v) +
        ((n:ℝ)⁻¹)^2 • (β^2 • represent T (squareTerm P M) v)
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    map_add,map_sub,map_smul,T.symm_apply_apply,represent_apply]
  simp only [smul_smul,real_as_complex,mul_pow,Complex.ofReal_mul,Complex.ofReal_neg,
    neg_smul,smul_neg,sub_eq_add_neg]

variable [Nontrivial V] [CompleteSpace V]

/-- Projected real partition value for the generator. -/
def partitionR (T : V ≃ₗ[ℂ] Mat ι) (label : ι → κ) (β : ℝ) (G : EndM ι) : ℝ :=
  (tagged T label (NormedSpace.exp ((-β) • represent T G))).re

lemma path_limit (T : V ≃ₗ[ℂ] Mat ι) (label : ι → κ)
    {M : Mat ι} {W B : Matrix α α ℝ} (hm : M.IsHermitian)
    (hw : ∀ i j, W i j = ∑ a, B a i * B a j) (P : Mat ι) (N : α → Mat ι)
    {β : ℝ} (hb : 0 ≤ β) :
    Tendsto (fun n : ℕ => (projectedTrace label
      (wordMap (pathStep P (mix B N) ((n:ℝ)⁻¹ * β)) (pathStep M (mix B N) ((n:ℝ)⁻¹ * β)) ^ n)).re)
      atTop (𝓝 (partitionR T label β (splitGen P M N W))) := by
  have hq := Hubbard.Euler.quadratic ((-β) • represent T (splitGen P M N W))
    (β ^ 2 • represent T (squareTerm P M))
  have hc : Continuous (fun U : V →L[ℂ] V => (tagged T label U).re) :=
    Complex.continuous_re.comp (tagged T label).continuous_of_finiteDimensional
  refine ((hc.tendsto _).comp hq).congr ?_
  intro n
  simp only [Function.comp_apply, ← represent_step T hm hw P N hb n]
  change (projectedTrace label (inBasis T (represent T _ ^ n))).re = _
  rw [inBasis_pow]

/-- Reflection comparison at every finite volume for a merely positive
semidefinite charge kernel, including the zero kernel. -/
theorem partition_compare (T : V ≃ₗ[ℂ] Mat ι) (label : ι → κ)
    {P M : Mat ι} {W : Matrix α α ℝ} (hp : P.IsHermitian) (hm : M.IsHermitian)
    (hw : W.PosSemidef) (N : α → Mat ι) {β : ℝ} (hb : 0 ≤ β) :
    partitionR T label β (splitGen P M N W) ^ 2 ≤
      partitionR T label β (splitGen P P N W) * partitionR T label β (splitGen M M N W) := by
  obtain ⟨B,hB⟩ := gram_real hw
  apply le_of_tendsto_of_tendsto ((path_limit T label hm hB P N hb).pow 2)
    ((path_limit T label hp hB P N hb).mul (path_limit T label hm hB M N hb))
  exact Eventually.of_forall fun n =>
    projectedTrace_compare label (pathStep P (mix B N) ((n:ℝ)⁻¹ * β))
      (pathStep M (mix B N) ((n:ℝ)⁻¹ * β)) n

end Hubbard.GraphPair.Reflect
