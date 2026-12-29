module

public import NoGo.SpinResponseFock
public import NoGo.WardRemainder

@[expose] public section

/-!
# Physical nearest-neighbor square-torus Hubbard model and conditional `Torus.Volume`

This module instantiates the physical CAR Fock-space Peierls spin response
(`NoGo.SpinResponseFock`) on the nearest-neighbor square torus `(Torus.G L)` via a
bijection `Cell L ≃ Site G` and the exact transverse/uniform probe
`Torus.probe L n` (`(cos(q y)/L, 0)` from `Torus.probe_eq`).

We keep the unconditional/conditional boundary completely explicit:
- **Unconditional** on the physical CAR torus model (for arbitrary complex orbital
  phases `κ` with `‖κ e‖ ≤ b`, arbitrary PSD density interaction `W`, canonical
  half filling or centered grand canonical, and any mode `n`, including `L = 2`):
  - `Curvature` of both the spin and charge free energies (`spin_curvature`,
    `charge_curvature`).
  - Exact `spinEq : β * spin = diagR R (Torus.probe L n)`.
  - `Links.Response` with constant `C = β * b` (`second`).
  - Gibbs gradient-current control `Current` with constant `√(2 β b)` (`gibbsCurrent`).
  - Reflection comparison `chargeCurv ≤ 4 * spinCurv` (`charge_le_four_spin`, when
    `G.Bipartite`).
- **Explicitly conditional** ONLY on the true fourth-order contact / Ward lower bound
  (`FourthLower`, or `FourthContactData` fed through `WardRemainder.derived_fourth`):
  - Construction of a single physical `Torus.Volume` (`volume_of_fourth`,
    `volume_of_contacts`), finite-volume `LogBound` (`finite_spin_of_fourth`,
    `finite_charge_of_contacts`), and single/iterated `limsup ≤ 0` bounds
    (`charge_single_of_contacts`, `charge_iterated_of_contacts`).
-/

noncomputable section

namespace Hubbard.Ward.SpinResponse

open Hubbard.Ward Hubbard.Ward.Spectral Hubbard.Ward.Torus
open Hubbard.GraphPair Hubbard.GraphPair.Reflect
open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

section TorusProbe

variable (L n : ℕ) [NeZero L]

/-- Real-valued transverse/uniform torus probe matching `Torus.probe L n`. -/
def probeR (e : Bond L) : ℝ :=
  if e.2 then 0 else Real.cos (angle L n * e.1.2.val) / L

/-- Exact equality between the real lift `ofReal (probeR L n)` and `Torus.probe L n`
via `Torus.probe_eq`. -/
theorem ofReal_probeR : ofReal (probeR L n) = probe L n := by
  funext ⟨z, b⟩
  cases b
  · simp only [ofReal, probeR, Bool.false_eq_true, ↓reduceIte, (probe_eq (L := L) n z).1]
  · simp only [ofReal, probeR, ↓reduceIte, Complex.ofReal_zero, (probe_eq (L := L) n z).2]

theorem realField_probe : RealField (probe L n) := by
  rw [← ofReal_probeR L n]
  exact realField_ofReal _

end TorusProbe

section TorusHubbard

/-- Physical nearest-neighbor square-torus Hubbard data: a graph `G` with a
bijection `Cell L ≃ Site G` sending torus bonds to graph edges, arbitrary
complex bond hopping amplitudes `κ` uniformly bounded by `b`, and a positive
semidefinite real density interaction matrix `W`. -/
structure TorusHubbard (Δ : ℕ) (G : Graph Δ) (L : ℕ) [NeZero L] (b : ℝ) where
  σ : Cell L ≃ Site G
  hEdge : ∀ e : Bond L, σ ((Torus.G L).tail e) ∈ G.adj (σ ((Torus.G L).head e))
  κ : Bond L → ℂ
  W : Matrix (Site G) (Site G) ℝ
  pos_b : 0 ≤ b
  bound_κ : ∀ e, ‖κ e‖ ≤ b
  charge : W.PosSemidef

namespace TorusHubbard

variable {Δ L : ℕ} {G : Graph Δ} [NeZero L] {b : ℝ} (H : TorusHubbard Δ G L b)

/-- Physical CAR Fock-space `AbstractPeierls` instantiation on `SecConfig G (halfPred G half)`. -/
def peierls (half : Bool) :
    AbstractPeierls (Torus.G L) (SecConfig G (halfPred G half)) b :=
  fockPeierls (Torus.G L) H.σ H.κ H.W H.charge.isHermitian
    (halfPred G half) (spinSector_half G half) b H.pos_b H.bound_κ

/-- Physical spin-twisted partition function along `probeR L n`. -/
def spinZ (half : Bool) (β : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (H.peierls half).spinZ β (probeR L n) t

/-- Physical charge-twisted partition function along `probeR L n`. -/
def chargeZ (half : Bool) (β : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (H.peierls half).chargeZ β (probeR L n) t

/-- Exact spin response bilinear form on `Bond L → ℂ`. -/
def spinForm (half : Bool) {β : ℝ} (hβ : 0 ≤ β) : Form (Bond L) :=
  (H.peierls half).spinForm hβ

/-- Eigenvalues of the ungauged physical Boltzmann operator `-β H(0)`. -/
def eigenvals (half : Bool) {β : ℝ} (hβ : 0 ≤ β) :
    SecConfig G (halfPred G half) → ℝ :=
  ((H.peierls half).spinFamily hβ).eigenvals

/-- Spin-axis edge current operators transported once to the eigenbasis of `-β H(0)`. -/
def X_spin_diag (half : Bool) {β : ℝ} (hβ : 0 ≤ β) (e : Bond L) :
    Spectral.Op (SecConfig G (halfPred G half)) :=
  ((H.peierls half).spinFamily hβ).X_diag e

/-- Exact spin free-energy curvature at zero twist along `Torus.probe L n`. -/
def spinCurv (half : Bool) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) : ℝ :=
  diagR (H.spinForm half hβ) (probe L n) / β

/-- Exact charge free-energy curvature at zero twist along `Torus.probe L n`. -/
def chargeCurv (half : Bool) (β : ℝ) (n : ℕ) : ℝ :=
  (H.peierls half).chargeCurvVal β (probeR L n)

theorem spinZ_eq_thermalZ (half : Bool) (β : ℝ) (n : ℕ) (t : ℝ) :
    H.spinZ half β n t =
      thermalZ half β
        (phys (bondMat (Torus.G L) H.σ H.κ (probeR L n) (-t / 2))
              (bondMat (Torus.G L) H.σ H.κ (probeR L n) (t / 2)) H.W) :=
  fockPeierls_spinZ_eq (Torus.G L) H.σ H.κ H.W H.charge.isHermitian
    half b H.pos_b H.bound_κ β (probeR L n) t

theorem chargeZ_eq_thermalZ (half : Bool) (β : ℝ) (n : ℕ) (t : ℝ) :
    H.chargeZ half β n t =
      thermalZ half β
        (phys (bondMat (Torus.G L) H.σ H.κ (probeR L n) t)
              (bondMat (Torus.G L) H.σ H.κ (probeR L n) t) H.W) :=
  fockPeierls_chargeZ_eq (Torus.G L) H.σ H.κ H.W H.charge.isHermitian
    half b H.pos_b H.bound_κ β (probeR L n) t

theorem spinZ_pos (half : Bool) (β : ℝ) (n : ℕ) (t : ℝ) : 0 < H.spinZ half β n t :=
  (H.peierls half).spinZ_pos β (probeR L n) t

theorem chargeZ_pos (half : Bool) (β : ℝ) (n : ℕ) (t : ℝ) : 0 < H.chargeZ half β n t :=
  (H.peierls half).chargeZ_pos β (probeR L n) t

theorem zero_eq (half : Bool) (β : ℝ) (n : ℕ) :
    H.chargeZ half β n 0 = H.spinZ half β n 0 :=
  (H.peierls half).chargeZ_zero_eq_spinZ_zero β (probeR L n)

/-- Unconditional spin free-energy curvature along `Torus.probe L n`. -/
theorem spin_curvature (half : Bool) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    Curvature (free β (H.spinZ half β n)) (H.spinCurv half hβ n) := by
  have h := (H.peierls half).spin_curvature hβ (probeR L n)
  rw [ofReal_probeR] at h
  exact h

/-- Unconditional charge free-energy curvature along `Torus.probe L n`. -/
theorem charge_curvature (half : Bool) (β : ℝ) (n : ℕ) :
    Curvature (free β (H.chargeZ half β n)) (H.chargeCurv half β n) :=
  (H.peierls half).charge_curvature β (probeR L n)

/-- Unconditional `Links.Response` on the square torus with constant `C = β * b`. -/
theorem second (half : Bool) {β : ℝ} (hβ : 0 ≤ β) :
    (Torus.G L).Response (H.spinForm half hβ) (β * b) :=
  (H.peierls half).spin_linksResponse hβ

/-- Unconditional exact normalization `β * spin = diagR R (probe L n)`. -/
theorem spinEq (half : Bool) {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    β * H.spinCurv half hβ.le n = diagR (H.spinForm half hβ.le) (probe L n) :=
  mul_div_cancel₀ _ hβ.ne'

/-- Unconditional Gibbs gradient-current bound for the dressed spin-axis edge currents. -/
theorem gibbsCurrent (half : Bool) {β : ℝ} (hβ : 0 ≤ β) :
    Current (Torus.G L).fields (state (H.eigenvals half hβ)) (Real.sqrt (2 * (β * b)))
      (fun e => dress (H.eigenvals half hβ) (H.X_spin_diag half hβ e)) :=
  (H.peierls half).spin_gibbsCurrent hβ

/-- Unconditional reflection comparison on a bipartite square torus. -/
theorem reflected (hbip : G.Bipartite) (half : Bool) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) (t : ℝ) :
    H.spinZ half β n (-2 * t) ^ 2 ≤ H.chargeZ half β n t * H.chargeZ half β n (-t) :=
  fockPeierls_reflected (Torus.G L) H.σ H.hEdge hbip H.κ H.W H.charge
    half b H.pos_b H.bound_κ hβ (probeR L n) t

/-- Unconditional charge-vs-spin curvature inequality `chargeCurv ≤ 4 * spinCurv`. -/
theorem charge_le_four_spin (hbip : G.Bipartite) (half : Bool) {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    H.chargeCurv half β n ≤ 4 * H.spinCurv half hβ.le n := by
  have h := fockPeierls_charge_le_four_spin (Torus.G L) H.σ H.hEdge hbip H.κ H.W H.charge
    half b H.pos_b H.bound_κ hβ (probeR L n)
  dsimp only at h
  rw [ofReal_probeR] at h
  exact h

/-! ### Conditional `Torus.Volume` construction (explicit fourth-order inputs) -/

/-- Single physical `Torus.Volume`, conditional **only** on the fourth-order
`FourthLower` family inequality for the Fourier test modes. -/
def volume_of_fourth (hbip : G.Bipartite) (half : Bool) {β D : ℝ} (hβ : 0 < β) (n : ℕ)
    (hfourth : 16 * max 1 n ≤ L →
      FourthLower (Torus.G L) (H.spinForm half hβ.le) D
        (test (u := max 1 n) (v := L / 8) n)) :
    Torus.Volume β (β * b) D L n (H.chargeCurv half β n) where
  response := H.spinForm half hβ.le
  spin := H.spinCurv half hβ.le n
  Zc := H.chargeZ half β n
  Zs := H.spinZ half β n
  chargePos := H.chargeZ_pos half β n
  spinPos := H.spinZ_pos half β n
  zero := H.zero_eq half β n
  reflected := H.reflected hbip half hβ.le n
  chargeCurv := H.charge_curvature half β n
  spinCurv := H.spin_curvature half hβ.le n
  second := H.second half hβ.le
  spinEq := H.spinEq half hβ n
  fourth := hfourth

/-- Explicit fourth-order contact-bound package feeding `WardRemainder.derived_fourth`.
This isolates the remaining QBP locality + fourth-derivative Ward inputs cleanly from
the already-proved physical Fock-space second-variation and reflection machinery. -/
structure FourthContactData (half : Bool) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) (M : ℝ) where
  w : Bond L → Bond L → ℝ
  kernels : Kernels (Bond L) (Spectral.Op (SecConfig G (halfPred G half)))
  schur : Schur w M
  contacts : kernels.Contacts w
  conjugate : kernels.Conjugate
  currents : kernels.Currents (Torus.G L).fields (state (H.eigenvals half hβ))
    (Real.sqrt (2 * (β * b)))
  ward4 : 16 * max 1 n ≤ L →
    let f := test (u := max 1 n) (v := L / 8) n
    ∀ i j, 8 * (Torus.G L).paired (H.spinForm half hβ)
      (f i) (star (f i)) (star (f j)) (f j) =
      reτ (state (H.eigenvals half hβ))
        (kernels.pairedJet (fun m => (Torus.G L).d (f m)) i j).raw

/-- Derive `FourthLower` from `FourthContactData` via `WardRemainder.derived_fourth`. -/
theorem fourthLower_of_contacts (half : Bool) {β M : ℝ} (hβ : 0 ≤ β) (n : ℕ)
    (hc : H.FourthContactData half hβ n M) (h16 : 16 * max 1 n ≤ L) :
    FourthLower (Torus.G L) (H.spinForm half hβ)
      (Kernels.contactCost M (Real.sqrt (2 * (β * b))))
      (test (u := max 1 n) (v := L / 8) n) :=
  derived_fourth hc.schur (state_one (H.eigenvals half hβ)) (Real.sqrt_nonneg _)
    hc.contacts hc.conjugate hc.currents _ (hc.ward4 h16)

/-- Single physical `Torus.Volume` conditional **only** on true fourth-order contact
bounds (`FourthContactData`), wired through `WardRemainder.derived_fourth`. -/
def volume_of_contacts (hbip : G.Bipartite) (half : Bool) {β M : ℝ} (hβ : 0 < β) (n : ℕ)
    (hc : H.FourthContactData half hβ.le n M) :
    Torus.Volume β (β * b) (Kernels.contactCost M (Real.sqrt (2 * (β * b))))
      L n (H.chargeCurv half β n) :=
  H.volume_of_fourth hbip half hβ n (H.fourthLower_of_contacts half hβ.le n hc)

/-- Finite-volume logarithmic upper bound on the physical spin curvature, conditional
on `FourthContactData` (note: does NOT require bipartiteness!). -/
theorem finite_spin_of_contacts (half : Bool) {β M : ℝ} (hβ : 0 < β) (n : ℕ)
    (hc : H.FourthContactData half hβ.le n M) :
    LogBound (spinConst β (β * b) (Kernels.contactCost M (Real.sqrt (2 * (β * b)))))
      (finiteCut L n) (H.spinCurv half hβ.le n) :=
  finite_spin (H.second half hβ.le)
    (Kernels.cost_nonneg hc.schur.nonneg (Real.sqrt_nonneg _))
    n (H.fourthLower_of_contacts half hβ.le n hc) hβ (H.spinEq half hβ n)

/-- Finite-volume logarithmic upper bound on the physical charge curvature on a
bipartite torus, conditional on `FourthContactData`. -/
theorem finite_charge_of_contacts (hbip : G.Bipartite) (half : Bool) {β M : ℝ} (hβ : 0 < β) (n : ℕ)
    (hc : H.FourthContactData half hβ.le n M) :
    LogBound (4 * spinConst β (β * b) (Kernels.contactCost M (Real.sqrt (2 * (β * b)))))
      (finiteCut L n) (H.chargeCurv half β n) :=
  finite_charge hβ (Kernels.cost_nonneg hc.schur.nonneg (Real.sqrt_nonneg _))
    (H.volume_of_contacts hbip half hβ n hc)

end TorusHubbard

section Limits

/-- Single-limit `limsup ≤ 0` for the physical CAR torus charge curvature along any
sequence `mode / size → 0`, conditional on uniform `FourthContactData`. -/
theorem charge_single_of_contacts {ι : Type*} {l : Filter ι} [l.NeBot]
    {Δ : ℕ} {β b M : ℝ} (hβ : 0 < β) (hb : 0 ≤ b) (hM : 0 ≤ M) (half : Bool)
    {size mode : ι → ℕ} [∀ i, NeZero (size i)]
    {G : ∀ i, Graph Δ} (hbip : ∀ i, (G i).Bipartite)
    (H : ∀ i, TorusHubbard Δ (G i) (size i) b)
    (hL : Tendsto size l atTop)
    (hn : Tendsto (fun i => (mode i : ℝ) / size i) l (𝓝 0))
    (hc : ∀ᶠ i in l, Nonempty ((H i).FourthContactData half hβ.le (mode i) M)) :
    limsup (fun i => ((H i).chargeCurv half β (mode i) : EReal)) l ≤ 0 :=
  Torus.charge_single hβ (mul_nonneg hβ.le hb)
    (Kernels.cost_nonneg hM (Real.sqrt_nonneg _)) hL hn
    (hc.mono fun i hi => ⟨(H i).volume_of_contacts (hbip i) half hβ (mode i) hi.some⟩)

/-- Iterated `limsup ≤ 0` (thermodynamic limit at fixed `q`, followed by `q → 0`)
for the physical CAR torus charge curvature, conditional on uniform `FourthContactData`. -/
theorem charge_iterated_of_contacts {ι κ : Type*} {l : Filter ι} [l.NeBot]
    {m : Filter κ} [m.NeBot]
    {Δ : ℕ} {β b M : ℝ} (hβ : 0 < β) (hb : 0 ≤ b) (hM : 0 ≤ M) (half : Bool)
    {size mode : ι → κ → ℕ} [∀ i k, NeZero (size i k)]
    {G : ∀ i k, Graph Δ} (hbip : ∀ i k, (G i k).Bipartite)
    (H : ∀ i k, TorusHubbard Δ (G i k) (size i k) b)
    {q : ι → ℝ} (hq : Tendsto q l (𝓝 0)) (hq0 : ∀ᶠ i in l, 0 ≤ q i)
    (hL : ∀ᶠ i in l, Tendsto (size i) m atTop)
    (hn : ∀ᶠ i in l, Tendsto (fun k => (mode i k : ℝ) / size i k) m (𝓝 (q i)))
    (hc : ∀ᶠ i in l, ∀ᶠ k in m,
      Nonempty ((H i k).FourthContactData half hβ.le (mode i k) M)) :
    limsup (fun i => limsup (fun k => ((H i k).chargeCurv half β (mode i k) : EReal)) m) l ≤ 0 :=
  Torus.charge_iterated hβ (mul_nonneg hβ.le hb)
    (Kernels.cost_nonneg hM (Real.sqrt_nonneg _)) hq hq0 hL hn
    (hc.mono fun i hi => hi.mono fun k hk =>
      ⟨(H i k).volume_of_contacts (hbip i k) half hβ (mode i k) hk.some⟩)

end Limits

end TorusHubbard

#print axioms ofReal_probeR
#print axioms TorusHubbard.spin_curvature
#print axioms TorusHubbard.charge_curvature
#print axioms TorusHubbard.second
#print axioms TorusHubbard.spinEq
#print axioms TorusHubbard.gibbsCurrent
#print axioms TorusHubbard.charge_le_four_spin
#print axioms TorusHubbard.volume_of_contacts
#print axioms TorusHubbard.finite_spin_of_contacts
#print axioms TorusHubbard.finite_charge_of_contacts
#print axioms charge_single_of_contacts
#print axioms charge_iterated_of_contacts

end Hubbard.Ward.SpinResponse
