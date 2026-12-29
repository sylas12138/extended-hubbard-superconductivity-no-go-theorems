module

public import NoGo.Gibbs

@[expose] public section
noncomputable section

namespace Hubbard.GraphPair.Reflect
open Matrix SpinBasis Finset
open scoped MatrixOrder ComplexOrder

variable {Δ : ℕ} {L : Graph Δ}

/-- The temperature exponential in the *original spinful Fock basis*.
The inverse temperature is measured in the same units as the Hamiltonian. -/
def thermal (β : ℝ) (H : Op L) : State L →L[ℂ] State L :=
  NormedSpace.exp ((-β) • LinearMap.toContinuousLinearMap H)

def basisKet (S : Finset (Mode L)) : State L := fun R => if R = S then 1 else 0

/-- true = canonical half filling with every spin sector, false = centered
grand canonical. The operator H acts on the physical Fock space. -/
def thermalZ (half : Bool) (β : ℝ) (H : Op L) : ℝ :=
  (∑ S : Finset (Mode L), if half = false ∨ S.card = L.n then
    thermal β H (basisKet S) S else 0 : ℂ).re

def occupationTag (half : Bool) (a : SpinSet L) : Fin (L.n + 1) :=
  if half then ⟨a.card,by
    have hh : a.card ≤ L.n := by simpa [Site] using Finset.card_le_univ a
    omega⟩ else 0

lemma tag_eq (half : Bool) (a b : SpinSet L) :
    occupationTag half a = occupationTag half b ↔ half = false ∨ (config a b).card = L.n := by
  have hn : b.card + bᶜ.card = L.n := by simp [Site]
  cases half
  · simp [occupationTag]
  · simp [occupationTag, Fin.ext_iff, config_card]
    omega

lemma basis_ph (a b : SpinSet L) :
    (transform L).symm (single a b 1) = gauge a b • basisKet (config a b) := by
  apply (transform L).injective
  rw [LinearEquiv.apply_symm_apply]
  ext i j
  have hc : config i j = config a b ↔ i = a ∧ j = b := by
    change (configEquiv L) (i,j) = (configEquiv L) (a,b) ↔ _
    rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  rw [transform_apply, Pi.smul_apply, basisKet, Matrix.single_apply,smul_eq_mul]
  simp only [hc]
  by_cases hi : i = a
  · subst i
    by_cases hj : j = b
    · subst j
      simp [gauge_sq]
    · simp [hj,Ne.symm hj]
  · simp [hi,Ne.symm hi]

lemma diagonal_ph (H : State L →L[ℂ] State L) (a b : SpinSet L) :
    inBasis (transform L) H (single a b 1) a b = H (basisKet (config a b)) (config a b) := by
  rw [inBasis_apply,transform_apply,basis_ph,map_smul,Pi.smul_apply,smul_eq_mul,
    ← mul_assoc,gauge_sq,one_mul]

theorem trace_ph (half : Bool) (H : State L →L[ℂ] State L) :
    tagged (transform L) (occupationTag half) H =
    ∑ S : Finset (Mode L), if half = false ∨ S.card = L.n then H (basisKet S) S else 0 := by
  change projectedTrace (occupationTag half) (inBasis (transform L) H) = _
  rw [projectedTrace, ← Equiv.sum_comp (configEquiv L), Fintype.sum_prod_type, sum_comm]
  apply Fintype.sum_congr
  intro i
  rw [sum_comm]
  apply Fintype.sum_congr
  intro j
  change (∑ k, if occupationTag half i = k ∧ occupationTag half j = k then
    inBasis (transform L) H (single i j 1) i j else 0) =
    if half = false ∨ (config i j).card = L.n then H (basisKet (config i j)) (config i j) else 0
  simp [ite_and,diagonal_ph,eq_comm]
  simp [tag_eq,eq_comm]

variable {P M : Mat (Site L)} {W : Matrix (Site L) (Site L) ℝ}

lemma represent_ph (hb : L.Bipartite) (hm : Supported M) (hw : W.IsHermitian)
    (P : Mat (Site L)) :
    represent (transform L) (splitGen (wT P W 0) (wT M W 0) occ W) =
      LinearMap.toContinuousLinearMap (phys P M W) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [represent_apply,ph_split hb hm hw,LinearEquiv.symm_apply_apply]
  simp only [Complex.ofReal_zero,zero_smul,sub_zero]
  rfl

lemma partition_ph (hb : L.Bipartite) (hm : Supported M) (hw : W.IsHermitian)
    (P : Mat (Site L)) (half : Bool) (β : ℝ) :
    partitionR (transform L) (occupationTag half) β
      (splitGen (wT P W 0) (wT M W 0) occ W) =
    thermalZ half β (phys P M W) := by
  rw [partitionR,represent_ph hb hm hw,trace_ph]
  rfl

/-- The finite-volume partition comparison on physical Fock space.
No assumption relating partition functions or about path integrals.
Background phases need not be zero. -/
theorem partition_spinful (hb : L.Bipartite)
    (hp : P.IsHermitian) (hm : M.IsHermitian) (hps : Supported P) (hms : Supported M)
    (hw : W.PosSemidef) (half : Bool) {β : ℝ} (hβ : 0 ≤ β) :
    thermalZ half β (phys P M W) ^ 2 ≤
      thermalZ half β (phys P P W) * thermalZ half β (phys M M W) := by
  have h := partition_compare (transform L) (occupationTag half)
    (wT_hermitian hp hw.isHermitian 0) (wT_hermitian hm hw.isHermitian 0) hw occ hβ
  rw [partition_ph hb hms hw.isHermitian,partition_ph hb hps hw.isHermitian,
    partition_ph hb hms hw.isHermitian] at h
  exact h

end Hubbard.GraphPair.Reflect
