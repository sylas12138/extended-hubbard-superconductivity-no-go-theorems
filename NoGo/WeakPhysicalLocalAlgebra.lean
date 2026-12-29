module

public import NoGo.WeakJoinResponse
public import NoGo.BilinearLocalAlgebra

@[expose] public section
noncomputable section
namespace Hubbard.Ward.Weak
open Matrix Finset Torus Spectral Locality
open scoped Matrix.Norms.L2Operator

variable {L : ℕ} [NeZero L]

def nambuBilinear (β t t' U_int μ : ℝ) (a b : Cell L × Fin 2) : Spectral.Op (FockL L) :=
  toDiag (L := L) β t t' U_int μ ((nambu a)ᴴ*nambu b)

theorem nambuBilinear_disjoint (β t t' U_int μ : ℝ) (a b c d : Cell L × Fin 2)
    (hb : b.1 ≠ c.1) (ha : a.1 ≠ d.1) :
    Commute (nambuBilinear β t t' U_int μ a b) (nambuBilinear β t t' U_int μ c d) := by
  have hbc : b ≠ c := fun h => hb (congrArg Prod.fst h)
  have had : a ≠ d := fun h => ha (congrArg Prod.fst h)
  have h := (nambu_car (L := L)).comm_bilin a b c d
  rw [if_neg hbc,if_neg had,sub_zero] at h
  have hcomm : Commute ((nambu a)ᴴ*nambu b) ((nambu c)ᴴ*nambu d) :=
    sub_eq_zero.mp h
  unfold nambuBilinear
  exact hcomm.map (toDiag (L := L) β t t' U_int μ).toAlgEquiv.toMonoidHom

def nambuLocalAlgebra (β t t' U_int μ : ℝ) : LocalAlgebra (Cell L) (FockL L) :=
  bilinearLocalAlgebra Prod.fst (nambuBilinear (L := L) β t t' U_int μ)
    (nambuBilinear_disjoint β t t' U_int μ)

theorem nambuBilinear_mem (β t t' U_int μ : ℝ) {S : Finset (Cell L)}
    {a b : Cell L × Fin 2} (ha : a.1 ∈ S) (hb : b.1 ∈ S) :
    nambuBilinear β t t' U_int μ a b ∈ (nambuLocalAlgebra β t t' U_int μ).alg S :=
  bilinear_mem_alg Prod.fst _ ha hb

theorem siteBilin_diag_mem (β t t' U_int μ : ℝ) {S : Finset (Cell L)}
    {x y : Cell L} (hx : x ∈ S) (hy : y ∈ S) (M : Geometry.M₂) :
    toDiag (L:=L) β t t' U_int μ (siteBilin x y M) ∈
      (nambuLocalAlgebra β t t' U_int μ).alg S := by
  unfold siteBilin
  simp only [map_sum,map_smul]
  apply Subalgebra.sum_mem
  intro i hi
  apply Subalgebra.sum_mem
  intro j hj
  apply Subalgebra.smul_mem
  exact nambuBilinear_mem _ _ _ _ _ hx hy

#print axioms nambuBilinear_disjoint
#print axioms nambuLocalAlgebra
#print axioms nambuBilinear_mem
#print axioms siteBilin_diag_mem
end Hubbard.Ward.Weak
