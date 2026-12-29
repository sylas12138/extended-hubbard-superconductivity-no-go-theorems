module
public import NoGo.FilteredRowBound
public import NoGo.LocalityGraph
public import NoGo.WeakJoinNambu

@[expose] public section
noncomputable section
namespace Hubbard.Ward.Compressibility
open Matrix Finset Hubbard.Ward.Spectral Hubbard.Ward.Locality Hubbard.Ward.Torus
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- The actual spin-orbital labels of the square-torus Hubbard CAR.
The two spin labels multiply the spatial sum by exactly two. -/
theorem physicalMode_exp_row {L : ℕ} [NeZero L] {C η : ℝ}
    (hC : 0 ≤ C) (hη : 0 < η) (j : Cell L × Fin 2) :
    (∑ i : Cell L × Fin 2, C * Real.exp (-η * ((torusGraph L).dist i.1 j.1 : ℝ))) ≤
      C * 2 * MetricGraph.expSumBound 4 2 η := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ x : Cell L, (C*2) * Real.exp (-η * ((torusGraph L).dist j.1 x : ℝ)) := by
      apply Finset.sum_congr rfl
      intro x hx
      change (∑ _ : Fin 2, C * Real.exp (-η * ((torusGraph L).dist x j.1 : ℝ))) =
        C * 2 * Real.exp (-η * ((torusGraph L).dist j.1 x : ℝ))
      rw [(torusGraph L).dist_symm x j.1]
      simp [Finset.sum_const,nsmul_eq_mul]
      ring
    _ = (C*2) * (∑ x : Cell L, Real.exp (-η * ((torusGraph L).dist j.1 x : ℝ))) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((torusGraph L).sum_exp_dist_le (torusGraph_polyGrowth L) hη j.1) (by positivity)

/-- Strictly positive mode-operator bound after adding a harmless unit slack. -/
def filteredUniformP (mass : ℝ) : ℝ := 1 + mass

/-- Strictly positive volume-independent anticommutator row bound. -/
def filteredUniformR (C η : ℝ) : ℝ := 1 + C * 2 * MetricGraph.expSumBound 4 2 η

theorem filteredUniformP_pos {mass : ℝ} (hm : 0 ≤ mass) : 0 < filteredUniformP mass := by
  unfold filteredUniformP
  linarith

theorem filteredUniformR_pos {C η : ℝ} (hC : 0 ≤ C) (hη : 0 < η) :
    0 < filteredUniformR C η := by
  unfold filteredUniformR
  have h := MetricGraph.expSumBound_nonneg (by norm_num : (0:ℝ) ≤ 4) 2 hη
  positivity

theorem physicalMode_row_filtered {L : ℕ} [NeZero L] {C η : ℝ}
    (hC : 0 ≤ C) (hη : 0 < η) (j : Cell L × Fin 2) :
    (∑ i : Cell L × Fin 2, C * Real.exp (-η * ((torusGraph L).dist i.1 j.1 : ℝ))) ≤
      filteredUniformR C η :=
  (physicalMode_exp_row hC hη j).trans (by unfold filteredUniformR; linarith)

/-- Instantiation of the filtered CAR row package on actual physical mode labels.
The only inputs are the uniform single-operator norm and the microscopic
pair anticommutator decay, not an assumed row sum or variance. -/
theorem physical_filtered_rows {L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ι → ℝ) (a : Cell L × Fin 2 → Op ι)
    {mass C η : ℝ} (hm : 0 ≤ mass) (hC : 0 ≤ C) (hη : 0 < η)
    (hn : ∀ d i, ‖member k a d i‖ ≤ mass)
    (hanti : ∀ d s e i j, ‖anti (endpoint k a d s i) (member k a e j)‖ ≤
      C * Real.exp (-η * ((torusGraph L).dist i.1 j.1 : ℝ))) :
    0 < filteredUniformP mass ∧ 0 < filteredUniformR C η ∧
    (∀ d i, ‖member k a d i‖ ≤ filteredUniformP mass) ∧
    (∀ d s e i j, ‖anti (endpoint k a d s i) (member k a e j)‖ ≤
      C * Real.exp (-η * ((torusGraph L).dist i.1 j.1 : ℝ))) ∧
    (∀ j : Cell L × Fin 2, (∑ i : Cell L × Fin 2,
      C * Real.exp (-η * ((torusGraph L).dist i.1 j.1 : ℝ))) ≤ filteredUniformR C η) := by
  refine ⟨filteredUniformP_pos hm, filteredUniformR_pos hC hη, ?_, hanti, ?_⟩
  · intro d i
    exact (hn d i).trans (by unfold filteredUniformP; linarith)
  · intro j
    exact physicalMode_row_filtered hC hη j

/-- In particular the filtered balance operator has an extensive variance
bound with no additional spatial row-sum hypothesis. -/
theorem physical_filtered_balance_variance {L : ℕ} [NeZero L] {ι : Type}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (k : ι → ℝ) (a : Cell L × Fin 2 → Op ι)
    {mass C η : ℝ} (hm : 0 ≤ mass) (hC : 0 ≤ C) (hη : 0 < η)
    (hn : ∀ d i, ‖member k a d i‖ ≤ mass)
    (hanti : ∀ d s e i j, ‖anti (endpoint k a d s i) (member k a e j)‖ ≤
      C * Real.exp (-η * ((torusGraph L).dist i.1 j.1 : ℝ))) :
    ‖state k (balanceSum k a * balanceSum k a)‖ ≤
      (Fintype.card (Cell L × Fin 2) : ℝ) *
        (8 * (filteredUniformP mass)^2 * filteredUniformR C η) := by
  obtain ⟨hP,hR,hn',ha',hr'⟩ := physical_filtered_rows k a hm hC hη hn hanti
  exact balanceSum_variance_row_bound k a
    (fun i j => C * Real.exp (-η * ((torusGraph L).dist i.1 j.1 : ℝ)))
    hP.le hR.le hn' ha' hr'

/-- Row-sum constant for the actual two time-filter CAR estimate
2 exp(-dist) (kernelMoment v)^2. The time-filter moment is a real number
independent of volume, and no sign hypothesis on it is needed after squaring. -/
theorem physicalGaussian_row {L : ℕ} [NeZero L] (moment : ℝ)
    (j : Cell L × Fin 2) :
    (∑ i : Cell L × Fin 2,
      (2 * Real.exp (-((torusGraph L).dist i.1 j.1 : ℝ))) * moment^2) ≤
        filteredUniformR (2*moment^2) 1 := by
  have h := physicalMode_row_filtered (C := 2*moment^2) (η := 1)
    (by positivity) (by norm_num) j
  apply le_trans _ h
  apply Finset.sum_le_sum
  intro i _
  rw [neg_mul, one_mul]
  ring_nf
  exact le_rfl

#print axioms physicalGaussian_row
#print axioms physicalMode_exp_row
#print axioms physical_filtered_rows
#print axioms physical_filtered_balance_variance
end Hubbard.Ward.Compressibility

