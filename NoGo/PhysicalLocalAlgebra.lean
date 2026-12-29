module
public import NoGo.BilinearLocalAlgebra
public import NoGo.SpinResponseSU2
@[expose] public section
noncomputable section
namespace Hubbard.Ward.Locality
open Finset Matrix
open scoped Matrix.Norms.L2Operator
variable {V : Type}
section ActualSector

open Hubbard.Ward.Spectral Hubbard.Ward.SpinResponse Hubbard.GraphPair Hubbard.GraphPair.Reflect
variable {Δ : ℕ} {G : Graph Δ}
variable (σ : V ≃ Site G) (P : Finset (Mode G) → Prop) [DecidablePred P]
variable (U : unitary (Op (SecConfig G P)))

def sectorBilinear (a b : Mode G) : Op (SecConfig G P) :=
  adjointBy U (toMat P (cre a * ann b))

theorem sectorBilinear_commute (hP : SpinSector G P) (a b c d : Mode G)
    (hbc : σ.symm b.1 ≠ σ.symm c.1) (had : σ.symm a.1 ≠ σ.symm d.1) :
    Commute (sectorBilinear P U a b) (sectorBilinear P U c d) := by
  have hbc' : b ≠ c := fun h => hbc (congrArg (fun q : Mode G => σ.symm q.1) h)
  have had' : a ≠ d := fun h => had (congrArg (fun q : Mode G => σ.symm q.1) h)
  have h := cre_ann_comm a b c d
  rw [if_neg hbc',if_neg had',sub_zero] at h
  have hh := sub_eq_zero.mp h
  show sectorBilinear P U a b * sectorBilinear P U c d =
    sectorBilinear P U c d * sectorBilinear P U a b
  unfold sectorBilinear
  rw [← map_mul,← map_mul,← toMat_mul (hP.hop c d),← toMat_mul (hP.hop a b),hh]

def sectorLocalAlgebra (hP : SpinSector G P) : LocalAlgebra V (SecConfig G P) :=
  bilinearLocalAlgebra (fun a : Mode G => σ.symm a.1) (sectorBilinear P U)
     (sectorBilinear_commute σ P U hP)

theorem sectorBilinear_mem (hP : SpinSector G P) {S : Finset V} {a b : Mode G}
    (ha : σ.symm a.1 ∈ S) (hb : σ.symm b.1 ∈ S) :
    sectorBilinear P U a b ∈ (sectorLocalAlgebra σ P U hP).alg S :=
  bilinear_mem_alg _ _ ha hb

theorem sectorCharge_mem (hP : SpinSector G P) {S : Finset V} {i : Site G}
    (hi : σ.symm i ∈ S) :
    adjointBy U (toMat P (centeredCharge i)) ∈ (sectorLocalAlgebra σ P U hP).alg S := by
  unfold centeredCharge number
  have he : toMat P (cre (i,0) * ann (i,0) + cre (i,1) * ann (i,1) - 1) =
      toMat P (cre (i,0)*ann (i,0)) + toMat P (cre (i,1)*ann (i,1)) - 1 := by
    have hn : toMat P (-1 : GraphPair.Op G) = -1 := by
      rw [← neg_one_smul ℂ (1 : GraphPair.Op G),toMat_smul,toMat_one,neg_one_smul]
    rw [sub_eq_add_neg,toMat_add,toMat_add,hn]
    rfl
  rw [he,map_sub,map_add,map_one]
  exact ((sectorLocalAlgebra σ P U hP).alg S).sub_mem
    (((sectorLocalAlgebra σ P U hP).alg S).add_mem
       (sectorBilinear_mem σ P U hP hi hi) (sectorBilinear_mem σ P U hP hi hi))
    ((sectorLocalAlgebra σ P U hP).alg S).one_mem

theorem sectorChargeProduct_mem (hP : SpinSector G P) {S : Finset V} {i j : Site G}
    (hi : σ.symm i ∈ S) (hj : σ.symm j ∈ S) :
    adjointBy U (toMat P (centeredCharge i*centeredCharge j)) ∈
       (sectorLocalAlgebra σ P U hP).alg S := by
  rw [toMat_mul (preservesSec_centeredCharge hP j),map_mul]
  exact ((sectorLocalAlgebra σ P U hP).alg S).mul_mem
    (sectorCharge_mem σ P U hP hi) (sectorCharge_mem σ P U hP hj)

end ActualSector
#print axioms sectorLocalAlgebra
#print axioms sectorChargeProduct_mem
end Hubbard.Ward.Locality
