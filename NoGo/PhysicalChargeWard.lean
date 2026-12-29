module
public import NoGo.SpinResponseSU2
public import NoGo.SpinResponseTorus
public import NoGo.WardBridgeWard
public import NoGo.PhysicalGaugeModel
public import NoGo.LocalityKernels
@[expose] public section

/-! Exact identification of the physical CAR charge partition function and spin
ray in the general nonabelian Ward bridge. -/
noncomputable section
namespace Hubbard.Ward.SpinResponse

open Hubbard.Ward Hubbard.Ward.Spectral Hubbard.Ward.TraceJet Hubbard.Ward.Geometry
open Hubbard.GraphPair Hubbard.GraphPair.Reflect
open Matrix NormedSpace Finset Filter Topology
open scoped ContDiff Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TorusHubbard

variable {Δ L : ℕ} {G : Graph Δ} [NeZero L] {b : ℝ}
variable (H : TorusHubbard Δ G L b)

/-- The spin Lie ray in the general nonabelian gauge model has exactly the
opposite orientation to the original Peierls convention. No approximation,
normalisation or equality of eigenbases is needed. -/
theorem spinZ_gauge_eq (half : Bool) (β : ℝ) (n : ℕ)
    (m : GaugeModel (ι := SecConfig G (halfPred G half)) (Torus.G L))
    (hH : m.H = su2K (Torus.G L) H.σ H.κ H.W (halfPred G half) β)
    (t : ℝ) :
    m.Zs (Torus.probe L n) t = H.spinZ half β n (-t) := by
  change (trace (NormedSpace.exp (m.H (linkExp
    (t • linRe dirZ (Torus.probe L n)))))).re = _
  rw [hH, linkExp_ray_z, ← ofReal_probeR]
  change (trace (NormedSpace.exp
    (su2K (Torus.G L) H.σ H.κ H.W (halfPred G half) β
      (zPath (ofReal (probeR L n)) t)))).re = _
  rw [su2K_zPath_eq (Torus.G L) H.σ H.κ H.W H.charge.isHermitian
    (halfPred G half) (spinSector_half G half) b H.pos_b H.bound_κ]
  rfl

/-- Actual charge path satisfies every charge comparison hypothesis, by
reflection in the microscopic Hubbard Fock space and the exact spin-ray
identification. This does not assume any fourth-contact estimate. -/
def chargeContract_of_gauge (hbip : G.Bipartite) (half : Bool)
    {β : ℝ} (hβ : 0 ≤ β) (n : ℕ)
    (m : GaugeModel (ι := SecConfig G (halfPred G half)) (Torus.G L))
    (hH : m.H = su2K (Torus.G L) H.σ H.κ H.W (halfPred G half) β) :
    ChargeContract m β n (H.chargeCurv half β n) where
  Zc := H.chargeZ half β n
  chargePos := H.chargeZ_pos half β n
  zero := by
    rw [H.spinZ_gauge_eq half β n m hH, neg_zero]
    exact H.zero_eq half β n
  reflected := fun t => by
    rw [H.spinZ_gauge_eq half β n m hH]
    have hp := H.reflected hbip half hβ n (-t)
    have harg : -(-2*t) = -2*(-t) := by ring
    rw [harg, mul_comm (H.chargeZ half β n t) (H.chargeZ half β n (-t))]
    simpa only [neg_neg] using hp
  chargeCurv := H.charge_curvature half β n

/-- The physical curvature is bounded by the actual nonabelian model if
the latter's physical contact kernels admit the volume-uniform Schur bound.
This is the precise remaining locality interface, rather than an assumed
physical charge curvature or fourth Ward identity. -/
theorem charge_finite_of_gauge (hbip : G.Bipartite) (half : Bool)
    {β : ℝ} (hβ : 0 < β) (n : ℕ)
    (m : GaugeModel (ι := SecConfig G (halfPred G half)) (Torus.G L))
    (hH : m.H = su2K (Torus.G L) H.σ H.κ H.W (halfPred G half) β)
    (loc : LocalityContract m) :
    LogBound (4 * Torus.spinConst β m.C
      (Kernels.contactCost loc.M (Real.sqrt (2 * m.C))))
      (finiteCut L n) (H.chargeCurv half β n) :=
  m.finite_charge loc hβ (H.chargeContract_of_gauge hbip half hβ.le n m hH)

#print axioms spinZ_gauge_eq
#print axioms chargeContract_of_gauge
#print axioms charge_finite_of_gauge

/-- Fully explicit physical gauge model on the torus's actual Fock sector. -/
def gaugeModel (half : Bool) {β : ℝ} (hβ : 0 ≤ β) :
    GaugeModel (ι := SecConfig G (halfPred G half)) (Torus.G L) :=
  actualGaugeModel (Torus.G L) H.σ H.κ H.W H.charge.isHermitian
    (halfPred G half) (spinSector_half G half) b H.pos_b H.bound_κ hβ

@[simp] theorem gaugeModel_H (half : Bool) {β : ℝ} (hβ : 0 ≤ β) :
    (H.gaugeModel half hβ).H =
      su2K (Torus.G L) H.σ H.κ H.W (halfPred G half) β := rfl

@[simp] theorem gaugeModel_C (half : Bool) {β : ℝ} (hβ : 0 ≤ β) :
    (H.gaugeModel half hβ).C = β * b := rfl

/-- No remaining charge Ward/reflection assumption: the actual partition
function satisfies the generic bridge's ChargeContract. -/
def actualChargeContract (hbip : G.Bipartite) (half : Bool)
    {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    ChargeContract (H.gaugeModel half hβ) β n (H.chargeCurv half β n) :=
  H.chargeContract_of_gauge hbip half hβ n (H.gaugeModel half hβ) rfl

/-- Microscopically normalised logarithmic curvature, with only the
actual uniform connected-kernel locality estimate to supply. -/
theorem charge_finite_of_locality (hbip : G.Bipartite) (half : Bool)
    {β : ℝ} (hβ : 0 < β) (n : ℕ) (loc : LocalityContract (H.gaugeModel half hβ.le)) :
    LogBound (4 * Torus.spinConst β (β*b)
      (Kernels.contactCost loc.M (Real.sqrt (2 * (β*b)))))
      (finiteCut L n) (H.chargeCurv half β n) := by
  simpa only [gaugeModel_C] using
    (H.gaugeModel half hβ.le).finite_charge loc hβ (H.actualChargeContract hbip half hβ.le n)

end TorusHubbard

/-- Physical family formulation of #104, accepting only a volume-uniform
actual locality package for the source model; no abstract charge curvature
or Ward4 equality inputs. The physical normalisation is the twist probe
cos(q y)/L, not a total extensive response. -/
theorem charge_iterated_of_physical_locality
    {α κ : Type} {l : Filter α} [l.NeBot] {m_f : Filter κ} [m_f.NeBot]
    {β b M : ℝ} (hβ : 0 < β) (hb : 0 ≤ b) (hM : 0 ≤ M)
    {Δ : ℕ} {size mode : α → κ → ℕ} [∀ i k, NeZero (size i k)]
    (Gph : α → κ → Graph Δ) (H : ∀ i k, TorusHubbard Δ (Gph i k) (size i k) b)
    (hbip : ∀ i k, (Gph i k).Bipartite) (half : Bool)
    (loc : ∀ i k, LocalityContract ((H i k).gaugeModel half hβ.le))
    (hloc : ∀ i k, (loc i k).M ≤ M)
    {q : α → ℝ} (hq : Tendsto q l (𝓝 0))
    (hq0 : ∀ᶠ i in l, 0 ≤ q i)
    (hL : ∀ᶠ i in l, Tendsto (size i) m_f atTop)
    (hn : ∀ᶠ i in l, Tendsto (fun k => (mode i k : ℝ) / size i k) m_f (𝓝 (q i))) :
    limsup (fun i => limsup (fun k => ((H i k).chargeCurv half β (mode i k) : EReal)) m_f) l ≤ 0 := by
  refine charge_iterated_of_models hβ (mul_nonneg hβ.le hb) hM hq hq0 hL hn ?_
  exact Filter.Eventually.of_forall fun i => Filter.Eventually.of_forall fun k =>
    ⟨SecConfig (Gph i k) (halfPred (Gph i k) half), inferInstance, inferInstance, inferInstance,
      (H i k).gaugeModel half hβ.le, loc i k,
      le_rfl, hloc i k, ⟨(H i k).actualChargeContract (hbip i k) half hβ.le (mode i k)⟩⟩

#print axioms TorusHubbard.gaugeModel
#print axioms TorusHubbard.actualChargeContract
#print axioms TorusHubbard.charge_finite_of_locality
#print axioms charge_iterated_of_physical_locality

end Hubbard.Ward.SpinResponse

noncomputable section
namespace Hubbard.Ward.Locality

open Hubbard.Ward Hubbard.Ward.Spectral Hubbard.Ward.TraceJet Hubbard.Ward.Geometry
open Matrix NormedSpace Finset
open scoped ContDiff Matrix.Norms.L2Operator MatrixOrder ComplexOrder

section
variable {V E ι : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Exact identification of single-edge coordinate directions in the Ward
model and local holomorphic-source family. -/
theorem dirX_eq_edgeDir : (dirX : E → Lie E) =
    fun e => edgeDir e (![1,0,0] : Fin 3 → ℝ) := by
  funext e e' i
  by_cases he : e'=e
  · subst e'; fin_cases i <;> simp [dirX,edgeDir]
  · simp [dirX,edgeDir,Pi.single_eq_of_ne he,he]

theorem dirY_eq_edgeDir : (dirY : E → Lie E) =
    fun e => edgeDir e (![0,1,0] : Fin 3 → ℝ) := by
  funext e e' i
  by_cases he : e'=e
  · subst e'; fin_cases i <;> simp [dirY,edgeDir]
  · simp [dirY,edgeDir,Pi.single_eq_of_ne he,he]

theorem unitAxisX : LocalGaugeFamily.UnitAxis (![1,0,0] : Fin 3 → ℝ) := by
  intro j; fin_cases j <;> norm_num

theorem unitAxisY : LocalGaugeFamily.UnitAxis (![0,1,0] : Fin 3 → ℝ) := by
  intro j; fin_cases j <;> norm_num

/-- No basis or state change occurs: the full QBP contact kernels agree
definitionally once the actual Hamiltonian function agrees. -/
theorem gaugeModel_ker_eq_family {G : Links V E} {MG : MetricGraph V}
    {LA : LocalAlgebra V ι} (m : GaugeModel (ι:=ι) G)
    (F : LocalGaugeFamily MG LA E 3) (hH : F.H = m.Hlie) :
    m.ker = F.kernels ![1,0,0] ![0,1,0] ![1,0,0] ![0,1,0] := by
  unfold GaugeModel.ker
  rw [← hH, dirX_eq_edgeDir, dirY_eq_edgeDir]
  rfl

/-- Convert the local family estimates directly into the exact Ward model
locality contract, with the same volume-independent Schur constant. -/
def gaugeModel_locality_of_family {G : Links V E} {MG : MetricGraph V}
    {LA : LocalAlgebra V ι} (m : GaugeModel (ι:=ι) G)
    (F : LocalGaugeFamily MG LA E 3) (hH : F.H = m.Hlie)
    {R K d deg : ℕ} {J₀ C_vol L_loc : ℝ}
    (hb : F.UniformBound R K d deg J₀ C_vol L_loc) :
    LocalityContract m where
  w := F.contactWeight R K d 3 J₀ C_vol L_loc
  M := LocalGaugeFamily.contactSchurBound R K d deg 3 J₀ C_vol L_loc
  schur := F.kernels_schur hb
  contacts := by
    rw [gaugeModel_ker_eq_family m F hH]
    exact F.kernels_contacts hb unitAxisX unitAxisY unitAxisX unitAxisY

#print axioms gaugeModel_ker_eq_family
#print axioms gaugeModel_locality_of_family
end
end Hubbard.Ward.Locality
