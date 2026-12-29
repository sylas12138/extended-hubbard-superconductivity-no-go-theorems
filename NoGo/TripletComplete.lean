module
public import NoGo.DressedSynth
public import NoGo.TripletGram
@[expose] public section

/-!
# PR 110, joint statement and the dressed-scalar route to the triplet estimate
Both arguments use the same charge grading, spin action, support and site orbitals.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Matrix Finset Filter SpinBound
open scoped ComplexOrder Topology
variable {Δ R : ℕ} {l u b w : ℝ}

/-- A, uniform in the choice of both the half-filled ground state and the family.
In particular the scalar may contain any number of neutral creation-annihilation pairs. -/
theorem dressed_sup_limit (r : ℕ) (k : ℤ) (hk : k ≠ 0) (hl : 0 < l) (hb : 0 < b)
    (G : ℕ → Graph Δ) (C : ∀ n, Couplings (G n) l u b w R)
    (he : ∀ n, (G n).Bipartite) (hn : Tendsto (fun n => (G n).n) atTop atTop) :
    Tendsto (fun n =>
      sSup {y : ℝ | ∃ (x : State (G n)) (O : Site (G n) → Op (G n)),
        Canonical (phys (C n).K (C n).K (C n).W) x ∧
        (∀ i, LocalUnit i r (O i) ∧ Grade (2 * k) (O i) ∧ Scalar (O i)) ∧
        y = occupation O x} / ((G n).n : ℝ)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨N, hN⟩ := dressed_gram_small Δ r R hk (u := u) (w := w) hl hb (half_pos hε)
  filter_upwards [hn.eventually (eventually_ge_atTop N)] with n hn'
  obtain ⟨x, hx⟩ := canonical_exists_triplet (phys (C n).K (C n).K (C n).W)
  refine normalized_sup_bound (Nat.cast_pos.mpr (G n).pos) hε
    ⟨_, x, fun _ => 0, hx, fun i => ⟨local_zero i r, Grade.zero _, Scalar.zero⟩, rfl⟩ ?_
  rintro y ⟨z, O, hz, hO, rfl⟩
  exact (hN (C n) z O hn' (he n) hz hO).imp_right (fun ht => ((div_lt_iff₀ (Nat.cast_pos.mpr (G n).pos)).mp ht).le)

/-- B via the general charge-four scalar law. The alternative proof in
`triplet_gram_bound` synthesizes only the two scalar witnesses. -/
theorem triplet_via_charge_four (Δ R r : ℕ) {l u b w ρ : ℝ}
    (hl : 0 < l) (hb : 0 < b) (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x : State G),
      N ≤ G.n → G.Bipartite → Canonical (phys C.K C.K C.W) x →
      0 ≤ tripletLambda r x ∧ tripletLambda r x < ρ * (G.n : ℝ) :=
  triplet_gram_of_dressed Δ R r hl hb hρ
    (fun r' => dressed_quiet Δ r' R (by norm_num : (2 : ℤ) ≠ 0) hl hb)

#print axioms dressed_sup_limit
#print axioms triplet_via_charge_four
end Hubbard.GraphPair.Reflect.Extended.Triplet
