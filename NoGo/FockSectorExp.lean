module

public import NoGo.FockSector
public import NoGo.ThermoHessian

@[expose] public section
noncomputable section

/-!
# Exponential restriction and physical partition function as restricted trace

Shows that `restrict P` intertwines the full-Fock Banach-algebra exponential
`thermal β H` with the L2-operator matrix exponential `NormedSpace.exp` on the
configuration subtype `SubConfig L P`, and hence that `thermalZ` (and the
general fixed-particle-number `sectorZ`) equals the real trace of `exp` on that
subtype.
-/

namespace Hubbard.GraphPair.Reflect
open Matrix SpinBasis Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {Δ : ℕ} {L : Graph Δ}

section Exponential

variable {P : Finset (Mode L) → Prop}

/-- `restrict P` on continuous endomorphisms of `State L`, as a continuous linear map
into the L2-operator matrix algebra on `SubConfig L P`. -/
def restrictCLM (P : Finset (Mode L) → Prop) :
    (State L →L[ℂ] State L) →L[ℂ] Matrix (SubConfig L P) (SubConfig L P) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T => restrict P T.toLinearMap
      map_add' := fun T S => restrict_add T.toLinearMap S.toLinearMap
      map_smul' := fun c T => restrict_smul c T.toLinearMap }

lemma restrictCLM_apply (T : State L →L[ℂ] State L) :
    restrictCLM P T = restrict P T.toLinearMap := rfl

lemma clm_pow_toLinearMap (T : State L →L[ℂ] State L) (n : ℕ) :
    (T ^ n).toLinearMap = T.toLinearMap ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    apply LinearMap.ext
    intro ψ
    change T ((T ^ n).toLinearMap ψ) = T.toLinearMap ((T.toLinearMap ^ n) ψ)
    rw [ih]
    rfl

/-- Restricting the full-Fock exponential of a sector-preserving operator gives the
matrix exponential of its sector restriction. -/
theorem restrict_exp [DecidablePred P] {A : Op L} (hA : Preserves P A) :
    restrict P (NormedSpace.exp (LinearMap.toContinuousLinearMap A)).toLinearMap =
      NormedSpace.exp (restrict P A) := by
  by_cases hne : Nonempty (SubConfig L P)
  · have : Nonempty (SubConfig L P) := hne
    have : NormOneClass (Matrix (SubConfig L P) (SubConfig L P) ℂ) :=
      ⟨by
        rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
        simp⟩
    let Ac : State L →L[ℂ] State L := LinearMap.toContinuousLinearMap A
    let F (n : ℕ) : State L →L[ℂ] State L := 1 + (n : ℝ)⁻¹ • Ac
    let G (n : ℕ) : Matrix (SubConfig L P) (SubConfig L P) ℂ := 1 + (n : ℝ)⁻¹ • restrict P A
    have hF_lin (n : ℕ) : (F n).toLinearMap = 1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) • A := by
      apply LinearMap.ext
      intro ψ
      change ψ + (n : ℝ)⁻¹ • A ψ = ψ + (((n : ℝ)⁻¹ : ℝ) : ℂ) • A ψ
      rw [real_as_complex]
    have hF (n : ℕ) : Preserves P (F n).toLinearMap := by
      rw [hF_lin]
      exact preserves_add preserves_one (preserves_smul hA _)
    have hFG (n : ℕ) : restrictCLM P (F n ^ n) = G n ^ n := by
      rw [restrictCLM_apply, clm_pow_toLinearMap, restrict_pow (hF n), hF_lin,
        restrict_add, restrict_one, restrict_real_smul]
    have h1 : Filter.Tendsto (fun n => F n ^ n) Filter.atTop (nhds (NormedSpace.exp Ac)) := by
      simpa only [F, smul_zero, add_zero] using Hubbard.Euler.quadratic Ac 0
    have h2 : Filter.Tendsto (fun n => G n ^ n) Filter.atTop
        (nhds (NormedSpace.exp (restrict P A))) := by
      simpa only [G, smul_zero, add_zero] using Hubbard.Euler.quadratic (restrict P A) 0
    refine tendsto_nhds_unique (((restrictCLM P).continuous.tendsto _).comp h1) ?_
    simpa only [Function.comp_def, hFG] using h2
  · ext S T
    exact absurd ⟨S⟩ hne

lemma smul_toContinuousLinearMap (r : ℝ) (H : Op L) :
    r • LinearMap.toContinuousLinearMap H =
      LinearMap.toContinuousLinearMap ((r : ℂ) • H) := by
  apply ContinuousLinearMap.ext
  intro ψ
  change r • H ψ = (r : ℂ) • H ψ
  exact real_as_complex r (H ψ)

/-- The Boltzmann operator `thermal β H` restricted to any `H`-invariant sector equals
the matrix exponential of `(-β) • restrict P H`. -/
theorem restrict_thermal [DecidablePred P] (β : ℝ) {H : Op L} (hH : Preserves P H) :
    restrict P (thermal β H).toLinearMap = NormedSpace.exp ((-β : ℝ) • restrict P H) := by
  rw [thermal, smul_toContinuousLinearMap,
    restrict_exp (preserves_smul hH ((-β : ℝ) : ℂ)), restrict_real_smul]

/-- Filtered diagonal sum over configurations equals the matrix trace of the restriction. -/
theorem sum_ite_eq_trace_restrict [DecidablePred P] (T : State L →L[ℂ] State L) :
    (∑ S : Finset (Mode L), if P S then T (basisKet S) S else 0) =
      Matrix.trace (restrict P T.toLinearMap) := by
  rw [Matrix.trace, ← sum_ite_subconfig (P := P) (fun S => T (basisKet S) S)]
  rfl

/-- Complex trace of `thermal β H` over an invariant sector equals the matrix trace of `exp`. -/
theorem trace_thermal_eq_trace_exp [DecidablePred P] (β : ℝ) {H : Op L} (hH : Preserves P H) :
    (∑ S : Finset (Mode L), if P S then thermal β H (basisKet S) S else 0) =
      Matrix.trace (NormedSpace.exp ((-β : ℝ) • restrict P H)) := by
  rw [sum_ite_eq_trace_restrict, restrict_thermal β hH]

end Exponential

section PartitionTrace

/-- Physical partition function on the sector `sec : Option ℕ` (`none` = all configurations,
`some N` = fixed total particle number `N`). -/
def sectorZ (sec : Option ℕ) (β : ℝ) (H : Op L) : ℝ :=
  (∑ S : Finset (Mode L), if sectorPred L sec S then
    thermal β H (basisKet S) S else 0 : ℂ).re

lemma thermalZ_eq_sectorZ (half : Bool) (β : ℝ) (H : Op L) :
    thermalZ half β H = sectorZ (halfSector L half) β H := by
  unfold thermalZ sectorZ
  congr 1
  refine Fintype.sum_congr _ _ fun S => ?_
  by_cases h : sectorPred L (halfSector L half) S
  · have h' : half = false ∨ S.card = L.n := (sectorPred_halfSector half S).mp h
    simp [h, h']
  · have h' : ¬ (half = false ∨ S.card = L.n) := fun hh => h ((sectorPred_halfSector half S).mpr hh)
    simp [h, h']

/-- `sectorZ` equals the real trace of the matrix exponential on `SectorConfig L sec`
(either all configurations for `sec = none` or fixed particle number `N` for `sec = some N`). -/
theorem sectorZ_eq_trace_exp (sec : Option ℕ) (β : ℝ) {H : Op L}
    (hH : Preserves (sectorPred L sec) H) :
    sectorZ sec β H =
      (Matrix.trace (NormedSpace.exp ((-β : ℝ) • restrictSector sec H))).re := by
  rw [sectorZ, trace_thermal_eq_trace_exp β hH]

/-- `Partition.thermalZ` equals the real trace of the matrix exponential on the subtype
of all configurations (`half = false`) or half-filled configurations (`half = true`). -/
theorem thermalZ_eq_trace_exp (half : Bool) (β : ℝ) {H : Op L}
    (hH : Preserves (sectorPred L (halfSector L half)) H) :
    thermalZ half β H =
      (Matrix.trace (NormedSpace.exp ((-β : ℝ) • restrictHalf half H))).re := by
  rw [thermalZ_eq_sectorZ, sectorZ_eq_trace_exp _ β hH]

/-- Grand-canonical specialization (`half = false`, all configurations): no sector-preservation
assumption on `H` is needed. -/
theorem thermalZ_full_eq_trace_exp (β : ℝ) (H : Op L) :
    thermalZ false β H =
      (Matrix.trace (NormedSpace.exp ((-β : ℝ) • restrictSector none H))).re :=
  thermalZ_eq_trace_exp false β (preserves_none H)

/-- Canonical half-filled specialization (`half = true`, fixed particle number `L.n`). -/
theorem thermalZ_half_eq_trace_exp (β : ℝ) {H : Op L}
    (hH : ∀ ψ, Sector L.n ψ → Sector L.n (H ψ)) :
    thermalZ true β H =
      (Matrix.trace (NormedSpace.exp ((-β : ℝ) • restrictSector (some L.n) H))).re :=
  thermalZ_eq_trace_exp true β hH

/-- Exact specialization to the physical Hubbard Hamiltonian `phys P M W` of `NoGo.Physical`. -/
theorem thermalZ_phys_eq_trace_exp (half : Bool) (β : ℝ)
    (P M : Mat (Site L)) (W : Matrix (Site L) (Site L) ℝ) :
    thermalZ half β (phys P M W) =
      (Matrix.trace (NormedSpace.exp ((-β : ℝ) • restrictHalf half (phys P M W)))).re :=
  thermalZ_eq_trace_exp half β (preserves_phys P M W _)

/-- Exact match with `Hubbard.Ward.Spectral.part` on any family of sector-preserving
Hamiltonians. -/
theorem sectorZ_eq_part (sec : Option ℕ) (β : ℝ) (H : ℝ → Op L)
    (hH : ∀ s, Preserves (sectorPred L sec) (H s)) (s : ℝ) :
    sectorZ sec β (H s) =
      Hubbard.Ward.Spectral.part (fun t => (-β : ℝ) • restrictSector sec (H t)) s :=
  sectorZ_eq_trace_exp sec β (hH s)

theorem thermalZ_eq_part (half : Bool) (β : ℝ) (H : ℝ → Op L)
    (hH : ∀ s, Preserves (sectorPred L (halfSector L half)) (H s)) (s : ℝ) :
    thermalZ half β (H s) =
      Hubbard.Ward.Spectral.part (fun t => (-β : ℝ) • restrictHalf half (H t)) s :=
  thermalZ_eq_trace_exp half β (hH s)

/-- Positivity of `sectorZ` for every nonempty sector and `dotR`-symmetric Hamiltonian. -/
theorem sectorZ_pos (sec : Option ℕ) [Nonempty (SectorConfig L sec)] (β : ℝ) {H : Op L}
    (hs : ∀ x y, dotR x (H y) = dotR y (H x)) : 0 < sectorZ sec β H := by
  have hp (S : Finset (Mode L)) : 0 < (thermal β H (basisKet S) S).re := by
    rw [ket_diagonal]
    exact thermal_pos β hs _ (fun h => by simpa [basisKet] using congrFun h S)
  rw [sectorZ, Complex.re_sum]
  apply sum_pos'
  · intro S _
    split
    · exact (hp S).le
    · exact le_rfl
  · obtain ⟨⟨S, hS⟩⟩ := ‹Nonempty (SectorConfig L sec)›
    exact ⟨S, mem_univ S, by rw [ite_eq_left hS]; exact hp S⟩

end PartitionTrace

#print axioms restrict_exp
#print axioms sectorZ_eq_trace_exp
#print axioms thermalZ_eq_trace_exp
#print axioms thermalZ_phys_eq_trace_exp

end Hubbard.GraphPair.Reflect
