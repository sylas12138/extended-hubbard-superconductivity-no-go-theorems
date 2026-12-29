module

public import NoGo.DensityHubbard
public import NoGo.WeakJoinNambu
public import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public section

noncomputable section
namespace Hubbard.Density
open Matrix Finset NormedSpace Hubbard.Ward.Spectral Hubbard.Ward.Torus
open scoped Matrix.Norms.L2Operator
namespace FockBridge
open Hubbard.Ward.Weak

variable {L : ℕ} [NeZero L]

/-- Actual ordered spin-orbital equivalence, not just equality of Fock dimension. -/
theorem modeEquiv_val (a : Mode L) : (modeEquiv L a).val = modeKey a := by
  rcases a with ⟨⟨x,y⟩,s⟩
  simp [modeEquiv, zmodFin, finProdFinEquiv, modeKey]
  ring

def occupationEquiv : Hubbard.Density.Fock L ≃ FockL L :=
  (modeEquiv L).finsetCongr

theorem occupationEquiv_sign (a : Mode L) (S : Hubbard.Density.Fock L) :
    Hubbard.Ward.Weak.jwSign (modeEquiv L a) (occupationEquiv S) =
      Hubbard.Density.jwSign a S := by
  unfold Hubbard.Ward.Weak.jwSign Hubbard.Density.jwSign
  congr 1
  have h : (occupationEquiv S).filter (· < modeEquiv L a) =
      (S.filter fun b => modeKey b < modeKey a).map (modeEquiv L).toEmbedding := by
    ext x
    obtain ⟨b,rfl⟩ := (modeEquiv L).surjective x
    simp [occupationEquiv, Equiv.finsetCongr_apply, Finset.mem_map_equiv, Fin.lt_def, modeEquiv_val]
  rw [h,Finset.card_map]

def reindexOp : Op (Hubbard.Density.Fock L) ≃ₐ[ℂ] Op (FockL L) :=
  Matrix.reindexAlgEquiv ℂ ℂ occupationEquiv

theorem reindex_ann (a : Mode L) :
    reindexOp (Hubbard.Density.ann a) = cPhys a.1 a.2 := by
  ext i j
  obtain ⟨S,rfl⟩ := occupationEquiv.surjective i
  obtain ⟨T,rfl⟩ := occupationEquiv.surjective j
  rw [show reindexOp (Hubbard.Density.ann a) (occupationEquiv S) (occupationEquiv T) =
      Hubbard.Density.ann a S T by simp [reindexOp, Matrix.reindexAlgEquiv_apply]]
  rw [cPhys,cOp_apply, Hubbard.Density.ann,Matrix.of_apply,occupationEquiv_sign]
  have hmem : modeEquiv L a ∈ occupationEquiv S ↔ a ∈ S := by
    simp [occupationEquiv, Equiv.finsetCongr_apply, Finset.mem_map_equiv]
  have hins : occupationEquiv (insert a S) = insert (modeEquiv L a) (occupationEquiv S) := by
    simp [occupationEquiv, Equiv.finsetCongr_apply, Finset.map_insert]
  simp only [← hins, occupationEquiv.injective.eq_iff, hmem]
  have hiff : (a ∈ T ∧ S=T.erase a) ↔ (a ∉ S ∧ T=insert a S) := by
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨Finset.notMem_erase _ _, (Finset.insert_erase h).symm⟩
    · rintro ⟨h,rfl⟩
      exact ⟨Finset.mem_insert_self _ _,(Finset.erase_insert h).symm⟩
  simp only [hiff]
  split_ifs with h
  · rw [h.2, Hubbard.Density.jwSign_insert_self]
  · rfl

theorem reindex_star (A : Op (Hubbard.Density.Fock L)) :
    reindexOp Aᴴ = (reindexOp A)ᴴ := by
  simp [reindexOp, Matrix.reindexAlgEquiv_apply, Matrix.conjTranspose_reindex]

theorem reindex_cre (a : Mode L) : reindexOp (Hubbard.Density.cre a) = (cPhys a.1 a.2)ᴴ := by
  rw [Hubbard.Density.cre,reindex_star,reindex_ann]

theorem reindex_num (a : Mode L) : reindexOp (Hubbard.Density.num a) = physNum a.1 a.2 := by
  simp [Hubbard.Density.num,physNum,reindex_cre,reindex_ann]

theorem reindex_siteCharge (z : Hubbard.Ward.Torus.Cell L) :
    reindexOp (Hubbard.Density.siteCharge z) = physCharge z := by
  simp [Hubbard.Density.siteCharge,physCharge,reindex_num]

theorem reindex_hopTerm (i j : Hubbard.Ward.Torus.Cell L) (s : Hubbard.Density.Spin) :
    reindexOp (Hubbard.Density.hopTerm i j s) =
      (cPhys i s)ᴴ * cPhys j s + (cPhys j s)ᴴ * cPhys i s := by
  simp [Hubbard.Density.hopTerm,reindex_cre,reindex_ann]

theorem reindex_rsmul (r : ℝ) (A : Op (Hubbard.Density.Fock L)) :
    reindexOp (r • A) = r • reindexOp A := by
  rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul]

theorem reindex_trace (A : Op (Hubbard.Density.Fock L)) :
    Matrix.trace (reindexOp A) = Matrix.trace A := by
  unfold Matrix.trace
  exact Fintype.sum_equiv occupationEquiv.symm _ _ (fun x=>by
    simp [reindexOp,Matrix.reindexAlgEquiv_apply,Matrix.diag_apply])

theorem reindex_exp (A : Op (Hubbard.Density.Fock L)) :
    NormedSpace.exp (reindexOp A) = reindexOp (NormedSpace.exp A) := by
  let +nondep : NormedAlgebra ℚ (Op (Hubbard.Density.Fock L)) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Op (Hubbard.Density.Fock L))
  let +nondep : NormedAlgebra ℚ (Op (FockL L)) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Op (FockL L))
  have hc : Continuous (reindexOp (L:=L)) :=
    (reindexOp (L:=L)).toLinearEquiv.continuous_of_finiteDimensional
  exact (map_exp ((reindexOp (L:=L)).toAlgHom.restrictScalars ℚ) hc A).symm

/-- Same hopping count and centered charge in both independently
implemented finite Hamiltonians, including both diagonals at every L. -/
theorem reindex_hubbard_zeroField (t U μ t' : ℝ) (h : Edge L → ℝ) :
    reindexOp (hubbardH0 L t U + t' • hubbardDiag L - μ • totalCharge L) =
      H_phys (L:=L) t t' U μ h 0 := by
  simp only [hubbardH0,hubbardDiag,totalCharge,map_add,map_sub,map_neg,
    reindex_rsmul,map_sum,map_mul,reindex_siteCharge,reindex_hopTerm,H_phys,
    physHopEdge,hopCoeff,Complex.ofReal_zero,zero_mul,mul_zero,Complex.exp_zero,mul_one,
    map_neg,map_one,Complex.star_def,Complex.conj_ofReal]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,ite_true,ite_false,
    Bool.false_eq_true, disp,diagStep,Hubbard.Ward.Torus.step]
  simp only [Fin.sum_univ_two]
  simp [Prod.add_def]
  simp only [← Complex.coe_smul, Complex.ofReal_neg, map_smul, map_sum,map_mul,
    reindex_siteCharge,reindex_hopTerm,map_neg]
  simp only [Finset.smul_sum,Finset.sum_add_distrib,Finset.sum_neg_distrib,smul_neg,
    neg_smul,sub_eq_add_neg]
  simp_rw [← Finset.smul_sum]
  push_cast
  module

theorem zeroField_pressure_eq (t U T μ t' : ℝ) (h : Edge L→ℝ) :
    hubbardPressure L t U T μ t' =
      (T/(L:ℝ)^2)*Real.log (Z_phys (L:=L) (1/T) t t' U μ h 0) := by
  unfold hubbardPressure gcPressure pressure partOp Z_phys part
  have hh := reindex_trace ((NormedSpace.exp ((-(1/T)) •
    (hubbardH0 L t U + t' • hubbardDiag L - μ • totalCharge L))))
  rw [← reindex_exp,reindex_rsmul,reindex_hubbard_zeroField t U μ t' h] at hh
  rw [← hh]

#print axioms reindex_hubbard_zeroField
#print axioms zeroField_pressure_eq
#print axioms reindex_star
#print axioms reindex_cre
#print axioms reindex_num
#print axioms reindex_siteCharge
#print axioms reindex_hopTerm
#print axioms reindex_trace
#print axioms reindex_exp
#print axioms modeEquiv_val
#print axioms occupationEquiv_sign
#print axioms reindex_ann

end FockBridge
end Hubbard.Density
