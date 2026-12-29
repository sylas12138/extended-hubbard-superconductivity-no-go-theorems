module
public import NoGo.PhysicalChargeWard
public import NoGo.PhysicalGaugeLocality
@[expose] public section

namespace Hubbard.Ward.SpinResponse
open Hubbard.Ward Hubbard.Ward.Spectral Hubbard.Ward.TraceJet Hubbard.Ward.Geometry
open Hubbard.Ward.Locality Hubbard.Ward.Locality.PhysicalGauge
open Hubbard.GraphPair Hubbard.GraphPair.Reflect
open Matrix NormedSpace Finset Filter Topology
open scoped ContDiff Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

namespace TorusHubbard
variable {Δ L : ℕ} {G : Graph Δ} [NeZero L] {b : ℝ} (H : TorusHubbard Δ G L b)

/-- Actual physical family from the CAR Hamiltonian, with precisely the same
nonabelian source function as the Ward bridge. The inputs are ordinary
finite-range and row-sum interaction hypotheses. -/
def actualLocality (half : Bool) {β : ℝ} (hβ : 0 ≤ β)
    {R : ℕ} (hR : 1 ≤ R) {w : ℝ} (hw : 0 ≤ w)
    (hRange : ∀ x y : Torus.Cell L, H.W (H.σ x) (H.σ y) ≠ 0 →
      (torusGraph L).dist x y ≤ R)
    (hrow : ∀ x : Torus.Cell L, ∑ y : Torus.Cell L, |H.W (H.σ x) (H.σ y)| ≤ w)
    {C : ℝ} (hC : 0 < C)
    (hS : ∀ z : Fin 3 → ℂ, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      (∀ j, ‖z j‖ ≤ r) → ‖matPlus z‖ ≤ C*r ∧ ‖matMinus z‖ ≤ C*r) :
    LocalityContract (H.gaugeModel half hβ) :=
  gaugeModel_locality_of_family (H.gaugeModel half hβ)
    (physicalFamily H (halfPred G half) (spinSector_half G half) β)
    (funext fun θ => physicalFamily_eq H (halfPred G half) (spinSector_half G half) β θ)
    (physicalFamily_uniformBound H (halfPred G half) (spinSector_half G half) β
      hR hβ hw hRange hrow hC hS)

@[simp] theorem actualLocality_M (half : Bool) {β : ℝ} (hβ : 0 ≤ β)
    {R : ℕ} (hR : 1 ≤ R) {w : ℝ} (hw : 0 ≤ w)
    (hRange : ∀ x y : Torus.Cell L, H.W (H.σ x) (H.σ y) ≠ 0 →
      (torusGraph L).dist x y ≤ R)
    (hrow : ∀ x : Torus.Cell L, ∑ y : Torus.Cell L, |H.W (H.σ x) (H.σ y)| ≤ w)
    {C : ℝ} (hC : 0 < C)
    (hS : ∀ z : Fin 3 → ℂ, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      (∀ j, ‖z j‖ ≤ r) → ‖matPlus z‖ ≤ C*r ∧ ‖matMinus z‖ ≤ C*r) :
    (H.actualLocality half hβ hR hw hRange hrow hC hS).M =
      LocalGaugeFamily.contactSchurBound R 2 2 2 3 (64*β*b+2*β*w) 4
        (8*β*b*C+1) := rfl

end TorusHubbard

/-- #104 actual physical square-torus two-limit theorem: no Ward, QBP,
stiffness, or locality estimates are hypotheses. Only fixed microscopic
interaction range, bounded hopping and interaction row sum, PSD charge
interaction (inside H), graph bipartition and thermodynamic mode sequence.
Applies to the total half-filled sector (half=true) and full Fock trace
(half=false). The result is a one-sided upper bound on free-energy curvature,
not a lower bound or a claim on every thermodynamic correlation function. -/
theorem charge_iterated_physical
    {α κ : Type} {l : Filter α} [l.NeBot] {m_f : Filter κ} [m_f.NeBot]
    {β b w : ℝ} (hβ : 0 < β) (hb : 0 ≤ b) (hw : 0 ≤ w) {R : ℕ} (hR : 1 ≤ R)
    {Δ : ℕ} {size mode : α → κ → ℕ} [∀ i k, NeZero (size i k)]
    (Gph : α → κ → Graph Δ) (H : ∀ i k, TorusHubbard Δ (Gph i k) (size i k) b)
    (hbip : ∀ i k, (Gph i k).Bipartite) (half : Bool)
    (hRange : ∀ i k (x y : Torus.Cell (size i k)),
      (H i k).W ((H i k).σ x) ((H i k).σ y) ≠ 0 →
        (torusGraph (size i k)).dist x y ≤ R)
    (hrow : ∀ i k (x : Torus.Cell (size i k)),
      ∑ y : Torus.Cell (size i k), |(H i k).W ((H i k).σ x) ((H i k).σ y)| ≤ w)
    {q : α → ℝ} (hq : Tendsto q l (𝓝 0)) (hq0 : ∀ᶠ i in l, 0 ≤ q i)
    (hL : ∀ᶠ i in l, Tendsto (size i) m_f atTop)
    (hn : ∀ᶠ i in l, Tendsto (fun k => (mode i k : ℝ) / size i k) m_f (𝓝 (q i))) :
    limsup (fun i => limsup (fun k => ((H i k).chargeCurv half β (mode i k) : EReal)) m_f) l ≤ 0 := by
  obtain ⟨C,hC,hS⟩ := bothCompactSlope
  let A := LocalGaugeFamily.contactSchurBound R 2 2 2 3 (64*β*b+2*β*w) 4 (8*β*b*C+1)
  let M := max A 0
  let loc : ∀ i k, LocalityContract ((H i k).gaugeModel half hβ.le) :=
    fun i k => (H i k).actualLocality half hβ.le hR hw (hRange i k) (hrow i k) hC hS
  have hloc : ∀ i k, (loc i k).M ≤ M := fun i k => le_max_left _ _
  exact charge_iterated_of_physical_locality hβ hb (le_max_right _ _) Gph H hbip half loc hloc hq hq0 hL hn

#print axioms TorusHubbard.actualLocality
#print axioms charge_iterated_physical
end
end Hubbard.Ward.SpinResponse
