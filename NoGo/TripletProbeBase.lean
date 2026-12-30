module
public import NoGo.TripletPOVM
public import NoGo.TripletAxes
@[expose] public section
/-! # Hermitian probes on an oriented matching -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Matrix Finset SpinBound Measurement
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {Δ : ℕ} {G : Graph Δ} {ι : Type}

variable {K B q k : ℕ}

def Frame.test (F : Frame G K B) (e : ι ↪ Fin K) (f : ι → ι) (u v : Bool) (i : ι) :=
  quadrature false ((iPhase u * iPhase v) • (F.c (e i) * F.c (e (f i))))

def perm (f : Fin q → Fin k → Fin k) (a : Fin q × Fin k) : Fin q × Fin k :=
  (a.1, f a.1 a.2)

lemma phase_unit (a : Bool) : ‖iPhase a‖ = 1 := by
  cases a <;> simp [iPhase]

lemma Frame.test_bound (F : Frame G K B) (e : ι ↪ Fin K) (f : ι → ι)
    (u v : Bool) (i : ι) : OpBound (F.test e f u v i) 1 := by
  apply quadrature_bound
  have h : Contract (F.c (e i) * F.c (e (f i))) :=
    (ann_contract _).mul (ann_contract _)
  simpa only [norm_mul,phase_unit,one_mul] using
    (SpinBound.unit h).smul (iPhase u * iPhase v)

#print axioms Frame.test_bound
end Hubbard.GraphPair.Reflect.Extended.Triplet
