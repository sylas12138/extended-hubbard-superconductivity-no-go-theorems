module
public import NoGo.WeakPhysicalLocalAlgebra
public import NoGo.WeakJoinSource

@[expose] public section
noncomputable section
namespace Hubbard.Ward.Weak
open Matrix Finset Torus Spectral Locality Geometry
open scoped Matrix.Norms.L2Operator

variable {L : ℕ} [NeZero L]

def weakTermSupp : Edge L ⊕ Cell L → Finset (Cell L)
  | .inl e => {e.1,e.1+disp e.2}
  | .inr z => {z}

def weakTerm (β t t' U_int μ : ℝ) : Edge L ⊕ Cell L → Spectral.Op (FockL L)
  | .inl e => toDiag β t t' U_int μ ((-β) • auxHopEdge t t' 1 0 e)
  | .inr z => toDiag β t t' U_int μ ((-β) • auxSite (L:=L) U_int μ 0 z)

theorem weakTerm_herm (β t t' U_int μ : ℝ) (a : Edge L ⊕ Cell L) :
    (weakTerm β t t' U_int μ a).IsHermitian := by
  cases a with
  | inl e => exact toDiag_herm _ _ _ _ _ (isHermitian_rsmul (auxHopEdge_herm t t' 1 0 e) _)
  | inr z => exact toDiag_herm _ _ _ _ _ (isHermitian_rsmul
      (auxSite_herm U_int μ (F:=0) (by simp) z) _)

theorem weakTerm_mem (β t t' U_int μ : ℝ) (a : Edge L ⊕ Cell L) :
    weakTerm β t t' U_int μ a ∈ (nambuLocalAlgebra β t t' U_int μ).alg (weakTermSupp a) := by
  cases a with
  | inl e =>
    simp only [weakTerm,weakTermSupp,toDiag_rsmul,auxHopEdge,map_add,siteBilin_conjTranspose]
    rw [← Complex.coe_smul]
    apply Subalgebra.smul_mem
    exact Subalgebra.add_mem _ (siteBilin_diag_mem _ _ _ _ _ (by simp) (by simp) _)
      (siteBilin_diag_mem _ _ _ _ _ (by simp) (by simp) _)
  | inr z =>
    simp only [weakTerm,weakTermSupp,toDiag_rsmul,auxSite,map_add,map_smul,map_mul]
    rw [← Complex.coe_smul]
    apply Subalgebra.smul_mem
    apply Subalgebra.add_mem
    · apply Subalgebra.smul_mem
      apply Subalgebra.mul_mem
      all_goals rw [physCharge_eq_siteBilin]
      all_goals exact siteBilin_diag_mem _ _ _ _ _ (by simp) (by simp) _
    · exact siteBilin_diag_mem _ _ _ _ _ (by simp) (by simp) _

def weakLocalHam (β t t' U_int μ : ℝ) : LocalHam (nambuLocalAlgebra (L:=L) β t t' U_int μ) where
  Λ := Edge L ⊕ Cell L
  supp := weakTermSupp
  h := weakTerm β t t' U_int μ
  herm := weakTerm_herm β t t' U_int μ
  local_mem := weakTerm_mem β t t' U_int μ

theorem weakLocalHam_full (β t t' U_int μ : ℝ) :
    (weakLocalHam (L:=L) β t t' U_int μ).HFull = Spectral.diag (eig (L:=L) β t t' U_int μ) := by
  change (∑ a : Edge L ⊕ Cell L, weakTerm β t t' U_int μ a) = _
  rw [Fintype.sum_sum_type,← toDiag_K0]
  simp only [weakTerm,K0,H_aux,toDiag_rsmul,map_add,map_sum,smul_add,Finset.smul_sum]

#print axioms weakTerm_herm
#print axioms weakTerm_mem
#print axioms weakLocalHam
#print axioms weakLocalHam_full
end Hubbard.Ward.Weak
