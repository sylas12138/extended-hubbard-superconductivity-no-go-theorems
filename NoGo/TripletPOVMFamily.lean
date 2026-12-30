module
public import NoGo.TripletPOVMBase
@[expose] public section
/-! # A positive joint measurement for commuting Hermitian contractions -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Matrix Finset SpinBound Measurement
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {Δ : ℕ} {G : Graph Δ} {ι : Type}

variable [DecidableEq ι] [Fintype ι]

/-- Opening a fresh bit multiplies an effect by an unnormalized signed shift.
The outside bits already have the independent fair-coin distribution. -/
lemma povm_extend_sum (i : ι) (B : Op G) (A : (ι → Bool) → Op G)
    (ha : ∀ y, A (flipSign i y) = A y) :
    (∑ y, A y * (1 + (outcomeSign (y i) : ℂ) • B)) = ∑ y, A y := by
  simp only [mul_add, mul_one, mul_smul_comm, Finset.sum_add_distrib]
  rw [flipSign_sum i (fun y => A y * B) (fun y => by rw [ha]), add_zero]

lemma povm_extend_moment (i : ι) (B : Op G) (A : (ι → Bool) → Op G)
    (ha : ∀ y, A (flipSign i y) = A y) (hs : (∑ y, A y) = 1) :
    (∑ y, (outcomeSign (y i) : ℂ) • (A y * (1 + (outcomeSign (y i) : ℂ) • B))) = B := by
  have hsq (a : Bool) : (outcomeSign a : ℂ) * (outcomeSign a : ℂ) = 1 := by
    cases a <;> simp [outcomeSign]
  simp only [mul_add,mul_one,mul_smul_comm,smul_add,smul_smul,hsq,one_smul,
     Finset.sum_add_distrib]
  rw [flipSign_sum i A ha,← Finset.sum_mul,hs,one_mul,zero_add]


lemma povm_partial (H : ι → Op G)
    (hs : ∀ i u v, dotR u (H i v) = dotR v (H i u))
    (hb : ∀ i, OpBound (H i) 1) (hc : ∀ i j, Commute (H i) (H j)) (s : Finset ι) :
    ∃ F : (ι → Bool) → Op G,
      (∀ y, 0 ≤ LinearMap.toMatrix' (F y)) ∧
      (∑ y, F y) = 1 ∧
      (∀ i ∈ s, (∑ y, (outcomeSign (y i) : ℂ) • F y) = H i) ∧
      (∀ y A, (∀ i, Commute A (H i)) → Commute A (F y)) ∧
      ∀ i ∉ s, ∀ y, F (flipSign i y) = F y := by
  induction s using Finset.induction_on with
  | empty =>
    let n := Fintype.card (ι → Bool)
    have hn : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
    let c : ℂ := ↑((n : ℝ)⁻¹)
    have hc' : 0 ≤ c := Complex.nonneg_iff.mpr ⟨(inv_pos.mpr hn).le,rfl⟩
    refine ⟨fun _ => c • (1 : Op G), ?_, ?_, ?_, ?_, ?_⟩
    · intro y
      rw [map_smul,LinearMap.toMatrix'_one]
      exact smul_nonneg hc' zero_le_one
    · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
      change ((n : ℂ) * c) • (1 : Op G) = 1
      rw [show c = (n : ℂ)⁻¹ by simp [c],mul_inv_cancel₀ hn',one_smul]
    · simp
    · exact fun _ A _ => (Commute.one_right A).smul_right c
    · exact fun _ _ _ => rfl
  | @insert i s hi ih =>
    obtain ⟨F, hF, hsum, hm, hcom, hinv⟩ := ih
    refine ⟨fun y => F y * (1 + (outcomeSign (y i) : ℂ) • H i), ?_, ?_, ?_, ?_, ?_⟩
    · intro y
      have h₁ : Commute (F y) (H i) := (hcom y (H i) (hc i)).symm
      exact op_mul_nonneg (hF y) (signed_shift_nonneg (H i) (hs i) (hb i) _)
        ((Commute.one_right (F y)).add_right (h₁.smul_right _))
    · exact (povm_extend_sum i (H i) F (hinv i hi)).trans hsum
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact povm_extend_moment _ _ F (hinv _ hi) hsum
      · have hji : j ≠ i := fun hij => hi (hij ▸ hj')
        have hflip (y : ι → Bool) : flipSign i y j = y j := by simp [flipSign, hji]
        simp only [← smul_mul_assoc]
        exact (povm_extend_sum i (H i) (fun y => (outcomeSign (y j) : ℂ) • F y)
          (fun y => by rw [hflip,hinv i hi])).trans (hm j hj')
    · intro y A hA
      exact (hcom y A hA).mul_right
        ((Commute.one_right A).add_right ((hA i).smul_right _))
    · intro j hj y
      have hji : i ≠ j := Ne.symm (fun h => hj (Finset.mem_insert.mpr (.inl h)))
      have hj' : j ∉ s := fun h => hj (Finset.mem_insert.mpr (.inr h))
      simp only [hinv j hj',show flipSign j y i = y i by simp [flipSign,hji]]

/-- A joint POVM on the full space of bit strings, in the bicommutant of
the commuting Hermitian contractions. Repeated and zero tests are allowed. -/
theorem exists_povm (H : ι → Op G)
    (hs : ∀ i u v, dotR u (H i v) = dotR v (H i u))
    (hb : ∀ i, OpBound (H i) 1) (hc : ∀ i j, Commute (H i) (H j)) :
    ∃ F : (ι → Bool) → Op G,
      (∀ y, 0 ≤ LinearMap.toMatrix' (F y)) ∧
      (∀ y, LinearMap.toMatrix' (F y) ≤ 1) ∧
      (∀ y, OpBound (F y) 1) ∧
      (∑ y, F y) = 1 ∧
      (∀ i, (∑ y, (outcomeSign (y i) : ℂ) • F y) = H i) ∧
      ∀ y A, (∀ i, Commute A (H i)) → Commute A (F y) := by
  obtain ⟨F,hf,h1,hm,hc',_⟩ := povm_partial H hs hb hc Finset.univ
  have hu (y) : LinearMap.toMatrix' (F y) ≤ 1 := by
    have hh := Finset.single_le_sum (f := fun j => LinearMap.toMatrix' (F j))
      (fun j _ => hf j) (Finset.mem_univ y)
    rw [← map_sum,h1,LinearMap.toMatrix'_one] at hh
    exact hh
  exact ⟨F,hf,hu,fun y => effect_opbound (hf y) (hu y),h1,fun i => hm i (mem_univ i),hc'⟩

#print axioms exists_povm
end Hubbard.GraphPair.Reflect.Extended.Triplet
