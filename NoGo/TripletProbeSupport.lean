module
public import NoGo.TripletProbe
@[expose] public section
/-! # The effect and the test retain their respective supports -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Matrix Finset SpinBound Measurement
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {Δ : ℕ} {G : Graph Δ} {ι : Type}

variable {K B : ℕ} {X : Finset (Site G)}

/-- A joint effect remains in the prescribed even local algebra. -/
lemma povm_effect_at {H : ι → Op G} {A : Op G}
    (h : ∀ i, EvenAt X (H i)) (hc : ∀ Q, (∀ i, Commute Q (H i)) → Commute Q A) :
    EvenAt X A := by
  refine ⟨?_,fun Q hQ => hc Q (fun i => (h i).test Q hQ)⟩
  intro j hj s
  exact ⟨(hc _ (fun i => ((h i).away j hj s).1.symm)).symm,
    (hc _ (fun i => ((h i).away j hj s).2.symm)).symm⟩

lemma povm_probe_at [Fintype ι] {T : ι → Op G} (h : ∀ i, EvenAt X (T i))
    (y : ι → Bool) : EvenAt X (povmProbe T y) :=
  (EvenAt.sum (fun i => (h i).scale (outcomeSign (y i) : ℂ))).scale _

lemma Frame.test_at (F : Frame G K B) (e : ι ↪ Fin K) (f : ι → ι) (u v : Bool)
    (h : ∀ i, lineSite F.o (e i) ∈ X) (i : ι) : EvenAt X (F.test e f u v i) :=
  (((OddAt.destroy (h i) F.s).join (OddAt.destroy (h (f i)) F.s)).scale _).real false

#print axioms povm_effect_at
#print axioms povm_probe_at
#print axioms Frame.test_at
end Hubbard.GraphPair.Reflect.Extended.Triplet
