module
public import NoGo.TripletAmplify
@[expose] public section
/-! # Choosing a certified outcome and converting its filtered effect to a physical trial -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound Measurement
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {Δ R p k : ℕ} {G : Graph Δ} {l u b w : ℝ}

def probeS (o : Site G) (s : Spin) (f : Fin p → Fin k → Fin k) (z : Fin (p*k) → ℂ) :=
  quadrature false (directedTest o s (internalPartner o f) z)

theorem probeS_bound (o : Site G) (s : Spin) (f : Fin p → Fin k → Fin k)
    (z : Fin (p*k) → ℂ) (h0 : 0 < p*k) (hm : p*k ≤ G.n) (hz : ∀ i, ‖z i‖ ≤ 1) :
    OpBound (probeS o s f z) 1 := by
  obtain ⟨F,hF⟩ := directed_as_line o s (internalPartner o f) z hm (r:=3*k)
    (child_distance o f) hz
  apply quadrature_bound
  rw [← hF]
  exact line_bound (F.D_unit (s,s)) h0 o

/-- A finite family of numbers (outcome mass and joint score) suffices if
the selected outcome admits a sufficiently accurate positive time average.
Only the selected outcome has to be filtered. -/
theorem hit_of_outcomes {ι : Type} [Fintype ι]
    (C : Couplings G l u b w R) (hb : 0 < b) (x : State G)
    (hx : overlap x x = 1) (hbot : AtBottom (phys C.K C.K C.W) x)
    {N : ℕ → ℕ} {ε : ℕ → ℝ} (hε : ∀ i, 0 < ε i)
    (o : Site G) (s : Spin) (f : Fin p → Fin k → Fin k) (z : ι → Fin (p*k) → ℂ)
    (hN : N (3*k) ≤ p*k) (h0 : 0 < p*k) (hm : p*k ≤ G.n) (hz : ∀ i j, ‖z i j‖ ≤ 1)
    (mass val : ι → ℝ) {g pmin α : ℝ} (hg : 0 < g) (h1 : g ≤ 1)
    (hmn : 0 < pmin) (hsize : (Fintype.card ι : ℝ)*pmin ≤ g/2)
    (ha : 0 < α) (ha1 : 32 ≤ α*g*pmin)
    (hp : (∑ i, mass i) = 1) (hu : ∀ i, val i ≤ mass i) (hn : ∀ i, 0 ≤ mass i)
    (hscore : g ≤ ∑ i, val i)
    (hfilter : ∀ i, pmin ≤ mass i → g/2 * mass i ≤ val i →
      ∃ Q : Op G, 0 ≤ LinearMap.toMatrix' Q ∧ OpBound Q 1 ∧ dotR x (Q x) = mass i ∧
        OpBound (bracket Q (phys C.K C.K C.W)) (8*ε (3*k)/α^2) ∧
        OpBound (bracket Q (probeS o s f (z i))) (8/α^2) ∧
        val i - 1/α ≤ dotR (probeS o s f (z i) x) (Q x)) :
    Hit C x (g/4) N ε := by
  obtain ⟨i,hi,hl⟩ := select_effect mass val hp hg hsize hmn hu hn hscore
  obtain ⟨Q,hQ,hq,hp',hE,hC,hv⟩ := hfilter i hi hl
  have hH := phys_symm C.kHerm C.kHerm (psd_of_gap hb.le C.wGap).isHermitian
  have hlarge := ha1.trans (mul_le_mul_of_nonneg_left hi (mul_pos ha hg).le)
  have hval : g * mass i / 2 - 1/α ≤ dotR (probeS o s f (z i) x) (Q x) := by
    linarith only [hl,hv]
  obtain ⟨y,hy,he,hs⟩ := smoothed_trial _ Q (probeS o s f (z i)) x (hε (3*k)) ha h1 hlarge
    hx hbot hH (quadrature_symm _ _) (probeS_bound _ _ _ _ h0 hm (hz i)) hQ hq hp' hE hC hval
  refine hit_of_directed o s f (z i) hN hm (hz i) hy he ?_
  rw [probeS,quadrature_mean] at hs
  exact hs
#print axioms probeS_bound
#print axioms hit_of_outcomes
end Hubbard.GraphPair.Reflect.Extended.Triplet
