module
public import NoGo.TripletProbeBase
@[expose] public section
/-! # Represent each joint outcome by an actual bounded segment of the graph -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Matrix Finset SpinBound Measurement
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {Δ : ℕ} {G : Graph Δ} {ι : Type}

variable {K B q k : ℕ}

lemma signed_quadrature (a : Bool) (z : ℂ) (A : Op G) :
    (outcomeSign a : ℂ) • quadrature false (z • A) =
      quadrature false (((outcomeSign a : ℂ) * z) • A) := by
  have h : star (outcomeSign a : ℂ) = (outcomeSign a : ℂ) := by simp
  simp only [quadrature,Bool.false_eq_true,ite_false,dag_smul,star_mul,h]
  module

lemma Frame.offset (F : Frame G K B) (e : Fin q × Fin k ↪ Fin K)
    (hcon : Consecutive (finProdFinEquiv.symm.toEmbedding.trans e)) :
    ∃ o : Site G, ∀ i, F.c (e i) = ann (lineSite o (finProdFinEquiv i), F.s) := by
  obtain ⟨a, ha⟩ := hcon
  refine ⟨lineSite F.o a, fun i => ?_⟩
  have h : (e i).val = a + (finProdFinEquiv i).val := by
    have h := ha (finProdFinEquiv i)
    change (e (finProdFinEquiv.symm (finProdFinEquiv i))).val = _ at h
    rw [Equiv.symm_apply_apply] at h
    exact h
  unfold Frame.c
  rw [h, Nat.add_comm a, lineSite_add]

def testCoeff (u v : Bool) (y : Fin q × Fin k → Bool) (i : Fin (q*k)) :=
  (outcomeSign (y (finProdFinEquiv.symm i)) : ℂ) * (iPhase u * iPhase v)

lemma testCoeff_bound (u v : Bool) (y : Fin q × Fin k → Bool) (i : Fin (q*k)) :
    ‖testCoeff u v y i‖ ≤ 1 := by
  simp only [testCoeff,norm_mul,outcomeSign_norm,phase_unit,one_mul,le_refl]


/-- Flatten the child labels while preserving every bit of the measurement.
No disjointness or involutivity of the partners is required here. -/
theorem Frame.test_probe (F : Frame G K B) (e : Fin q × Fin k ↪ Fin K)
    (f : Fin q → Fin k → Fin k) (u v : Bool)
    (hcon : Consecutive (finProdFinEquiv.symm.toEmbedding.trans e)) :
    ∃ (o : Site G) (z : ((Fin q × Fin k) → Bool) → Fin (q*k) → ℂ),
      (∀ i j, ‖z i j‖ ≤ 1) ∧ ∀ y,
      povmProbe (F.test e (perm f) u v) y = probeS o F.s f (z y) := by
  obtain ⟨o,ho⟩ := F.offset e hcon
  refine ⟨o,testCoeff u v,testCoeff_bound u v, fun y => ?_⟩
  let A (i : Fin (q*k)) :=
    testCoeff u v y i • (ann (lineSite o i,F.s) * ann (internalPartner o f i,F.s))
  change povmProbe _ y = quadrature false (average A)
  rw [quadrature_average]
  unfold povmProbe average
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Complex.ofReal_inv,
    Complex.ofReal_natCast]
  congr 1
  rw [← Equiv.sum_comp finProdFinEquiv (fun i => quadrature false (A i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [A,Frame.test,testCoeff,internalPartner,perm,ho,Equiv.symm_apply_apply]
  exact signed_quadrature _ _ _

#print axioms Frame.test_probe
end Hubbard.GraphPair.Reflect.Extended.Triplet
