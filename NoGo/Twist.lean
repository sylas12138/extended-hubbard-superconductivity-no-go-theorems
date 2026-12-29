module

public import NoGo.Thermal

@[expose] public section
noncomputable section

namespace Hubbard.GraphPair.Reflect
open Matrix SpinBasis Finset
open scoped MatrixOrder ComplexOrder

variable {Δ : ℕ} {L : Graph Δ}

open Hubbard.Ward

/-- For a fixed real oriented link field h, multiply *each* hopping
element by its Peierls phase, leaving the background flux in K. -/
def twisted (K : Mat (Site L)) (h : Site L → Site L → ℝ) (t : ℝ) : Mat (Site L) :=
  Matrix.of fun i j => K i j * Complex.exp ((t:ℂ) * h i j * Complex.I)

structure LinkSystem (L : Graph Δ) where
  K : Mat (Site L)
  W : Matrix (Site L) (Site L) ℝ
  h : Site L → Site L → ℝ
  herm : K.IsHermitian
  edges : Supported K
  charge : W.PosSemidef
  oriented : ∀ i j, h j i = -h i j

namespace LinkSystem
variable (D : LinkSystem L)

abbrev Q (t : ℝ) := twisted D.K D.h t

lemma phase_hermitian (t : ℝ) : (D.Q t).IsHermitian := by
  change (D.Q t)ᴴ = D.Q t
  ext i j
  rw [conjTranspose_apply]
  simp only [Q, twisted, Matrix.of_apply, star_mul, D.herm.apply]
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I, D.oriented i j, Complex.ofReal_neg]
  ring_nf

lemma phase_support (t : ℝ) : Supported (D.Q t) := by
  intro i j h
  simp [Q,twisted,D.edges i j h]

def Z (half : Bool) (β s t : ℝ) : ℝ := thermalZ half β (phys (D.Q s) (D.Q t) D.W)

def chargeZ (half : Bool) (β t : ℝ) := D.Z half β t t

def spinZ (half : Bool) (β t : ℝ) := D.Z half β (-t / 2) (t / 2)

lemma Z_pos (half : Bool) (β s t : ℝ) : 0 < D.Z half β s t :=
  thermalZ_pos half β
    (phys_symm (D.phase_hermitian s) (D.phase_hermitian t) D.charge.isHermitian)

lemma equal_zero (half : Bool) (β : ℝ) :
    D.chargeZ half β 0 = D.spinZ half β 0 := by
  simp [chargeZ,spinZ]

theorem reflected (hb : L.Bipartite) (half : Bool) {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    D.spinZ half β (-2 * t) ^ 2 ≤ D.chargeZ half β t * D.chargeZ half β (-t) := by
  rw [spinZ, show -(-2 * t) / 2 = t by ring,show -2 * t / 2 = -t by ring]
  exact partition_spinful hb (D.phase_hermitian _) (D.phase_hermitian _)
    (D.phase_support _) (D.phase_support _) D.charge half hβ

/-- §7. On either trace space, for all real link profiles. This uses
the actual CAR Hamiltonian. No hypothesis about the sign of the
curvature at zero, no reflection inequality as a premise. -/
theorem curvature (hb : L.Bipartite) (half : Bool) {β rc rs : ℝ} (hβ : 0 < β)
    (hc : Curvature (free β (D.chargeZ half β)) rc)
    (hs : Curvature (free β (D.spinZ half β)) rs) :
    rc ≤ 4 * rs :=
  charge_spin_of_compare hβ
    (fun t => D.Z_pos half β t t)
    (fun t => D.Z_pos half β (-t/2) (t/2))
    (D.equal_zero half β) (D.reflected hb half hβ.le) hc hs

end LinkSystem

#print axioms partition_spinful
#print axioms LinkSystem.curvature
end Hubbard.GraphPair.Reflect
