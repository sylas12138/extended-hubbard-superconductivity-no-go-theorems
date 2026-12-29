module
public import NoGo.WeakGroupParamLinear
public import NoGo.WeakRealAnalytic
public import NoGo.WeakJoinLocalJets
public import NoGo.WeakPhysicalLocalAlgebra

@[expose] public section
noncomputable section
namespace Hubbard.Ward.Weak
open Matrix Finset Torus Spectral Locality Geometry NormedSpace Bridge
open scoped ContDiff Matrix.Norms.L2Operator

variable {L : ℕ} [NeZero L]

/-- All four outgoing bonds and onsite term based at a cell. -/
def realCell (β t t' U_int μ γ : ℝ) (z : Cell L) (x : Src (Label L)) :
    Spectral.Op (FockL L) :=
  toDiag β t t' U_int μ ((-β) •
    ((∑ d : Dir,srcEdgeOp t t' γ (z,d) x) + auxSite U_int μ (siteGen γ x) z))

theorem K_diag_realCell (β t t' U_int μ γ : ℝ) (x : Src (Label L)) :
    K_diag β t t' U_int μ γ x = ∑ z : Cell L,realCell β t t' U_int μ γ z x := by
  simp only [realCell,K_diag,K_src,H_aux,Fintype.sum_prod_type,srcEdgeOp,smul_add,
    Finset.smul_sum,map_add,map_sum,Finset.sum_add_distrib]

theorem source_at_cellEmbed (z : Cell L) (u : Fin 10→ℝ) :
    cellEmbed z u = ungroupParam (Pi.single z u) := by
  rw [← ungroup_group (cellEmbed z u),groupParam_cellEmbed]

theorem realCell_cellEmbed_match (β t t' U_int μ γ : ℝ) (z : Cell L) (x : Src (Label L)) :
    realCell β t t' U_int μ γ z (cellEmbed z (groupParam x z)) =
      realCell β t t' U_int μ γ z x := by
  rw [source_at_cellEmbed]
  have hl (d : Dir) : linkGen (ungroupParam (Pi.single z (groupParam x z))) (z,d)=linkGen x (z,d) := by
    simp [linkGen,ungroupParam,groupParam,Pi.single_apply]
  have hs : siteGen γ (ungroupParam (Pi.single z (groupParam x z))) z=siteGen γ x z := by
    simp [siteGen,ungroupParam,groupParam,Pi.single_apply]
  unfold realCell srcEdgeOp auxHopEdge auxSite
  simp [hs,hl]

theorem realCell_cellEmbed_other (β t t' U_int μ γ : ℝ) {z w : Cell L} (hne : w≠z) (u : Fin 10→ℝ) :
    realCell β t t' U_int μ γ w (cellEmbed z u) = realCell β t t' U_int μ γ w 0 := by
  rw [source_at_cellEmbed]
  have hl (d : Dir) : linkGen (ungroupParam (Pi.single z u)) (w,d)=linkGen 0 (w,d) := by
    simp [linkGen,ungroupParam,Pi.single_apply,hne]
  have hs : siteGen γ (ungroupParam (Pi.single z u)) w=siteGen γ 0 w := by
    simp [siteGen,ungroupParam,Pi.single_apply,hne]
  unfold realCell srcEdgeOp auxHopEdge auxSite
  simp [hs,hl]

/-- Actual real grouped source perturbation, using the original Hamiltonian
restricted to one anchor cell. Analytic in the REAL variables. -/
def realGroupedDelta (β t t' U_int μ γ : ℝ) (z : Cell L) (u : Fin 10→ℝ) :
    Spectral.Op (FockL L) :=
  K_diag β t t' U_int μ γ (cellEmbed z u) - K_diag β t t' U_int μ γ 0

theorem realGroupedDelta_cell (β t t' U_int μ γ : ℝ) (z : Cell L) (u : Fin 10→ℝ) :
    realGroupedDelta β t t' U_int μ γ z u =
      realCell β t t' U_int μ γ z (cellEmbed z u)-realCell β t t' U_int μ γ z 0 := by
  unfold realGroupedDelta
  rw [K_diag_realCell,K_diag_realCell,←Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single z]
  · intro w _ hw
    rw [realCell_cellEmbed_other β t t' U_int μ γ hw u,sub_self]
  · simp

theorem K_diag_grouped_real (β t t' U_int μ γ : ℝ) (x : Src (Label L)) :
    K_diag β t t' U_int μ γ x =
      K_diag β t t' U_int μ γ 0 + ∑ z:Cell L,realGroupedDelta β t t' U_int μ γ z (groupParam x z) := by
  simp only [realGroupedDelta_cell,realCell_cellEmbed_match,K_diag_realCell,Finset.sum_sub_distrib]
  abel

theorem realGroupedDelta_zero (β t t' U_int μ γ : ℝ) (z : Cell L) :
    realGroupedDelta β t t' U_int μ γ z 0=0 := by
  simp [realGroupedDelta]

theorem realGroupedDelta_analytic (β t t' U_int μ γ : ℝ) (z : Cell L) :
    ContDiff ℝ ω (realGroupedDelta β t t' U_int μ γ z) :=
  ((K_diag_realAnalytic β t t' U_int μ γ).comp (cellEmbed z).contDiff).sub contDiff_const

theorem realGroupedDelta_herm (β t t' U_int μ γ : ℝ) (z : Cell L) (u : Fin 10→ℝ) :
    (realGroupedDelta β t t' U_int μ γ z u).IsHermitian :=
  (K_diag_herm β t t' U_int μ γ (cellEmbed z u)).sub (K_diag_herm β t t' U_int μ γ 0)

def realGroupSupp (z : Cell L) : Finset (Cell L) :=
  insert z (Finset.univ.image fun d : Dir=>z+disp d)

theorem realGroupSupp_self (z : Cell L) : z ∈ realGroupSupp z := by simp [realGroupSupp]

theorem realGroupSupp_edge (z : Cell L) (d : Dir) : z+disp d∈realGroupSupp z := by
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨d,Finset.mem_univ _,rfl⟩

theorem realGroupSupp_card (z : Cell L) : (realGroupSupp z).card≤5 := by
  unfold realGroupSupp
  calc _≤(Finset.univ.image (fun d : Dir=>z+disp d)).card+1 := Finset.card_insert_le z _
       _≤(Finset.univ : Finset Dir).card+1 := by gcongr; exact Finset.card_image_le
       _=5 := by simp [Dir]

theorem realCell_mem (β t t' U_int μ γ : ℝ) (z : Cell L) (x : Src (Label L)) :
    realCell β t t' U_int μ γ z x ∈
      (nambuLocalAlgebra β t t' U_int μ).alg (realGroupSupp z) := by
  simp only [realCell,toDiag_rsmul,map_add,map_sum]
  rw [← Complex.coe_smul]
  apply Subalgebra.smul_mem
  apply Subalgebra.add_mem
  · apply Subalgebra.sum_mem
    intro d hd
    simp only [srcEdgeOp,auxHopEdge,map_add,siteBilin_conjTranspose]
    exact Subalgebra.add_mem _
      (siteBilin_diag_mem _ _ _ _ _ (realGroupSupp_self z) (realGroupSupp_edge z d) _)
      (siteBilin_diag_mem _ _ _ _ _ (realGroupSupp_edge z d) (realGroupSupp_self z) _)
  · simp only [auxSite,map_add,map_smul,map_mul]
    apply Subalgebra.add_mem
    · apply Subalgebra.smul_mem
      apply Subalgebra.mul_mem
      all_goals rw [physCharge_eq_siteBilin]
      all_goals exact siteBilin_diag_mem _ _ _ _ _ (realGroupSupp_self z) (realGroupSupp_self z) _
    · exact siteBilin_diag_mem _ _ _ _ _ (realGroupSupp_self z) (realGroupSupp_self z) _

theorem realGroupedDelta_mem (β t t' U_int μ γ : ℝ) (z : Cell L) (u : Fin 10→ℝ) :
    realGroupedDelta β t t' U_int μ γ z u ∈
      (nambuLocalAlgebra β t t' U_int μ).alg (realGroupSupp z) := by
  rw [realGroupedDelta_cell]
  exact Subalgebra.sub_mem _ (realCell_mem β t t' U_int μ γ z (cellEmbed z u))
    (realCell_mem β t t' U_int μ γ z 0)

#print axioms realGroupSupp_card
#print axioms realCell_mem
#print axioms realGroupedDelta_mem

/-- Ordered list derivatives and fixed-length basis tuples, with no
dependent casts leaking into the actual n-multilinear map. -/
theorem derivsList_ofFn_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E→F} (hf : ContDiff ℝ ∞ f) (n : ℕ) (w : Fin n→E) (x : E) :
    derivsList (List.ofFn w) f x = iteratedFDeriv ℝ n f x w := by
  induction n generalizing x with
  | zero => simp [derivsList,iteratedFDeriv_zero_apply]
  | succ n ih =>
    rw [List.ofFn_succ,derivsList_cons]
    have hfun : derivsList (List.ofFn (fun i : Fin n => w i.succ)) f =
        fun y=>iteratedFDeriv ℝ n f y (Fin.tail w) := funext (ih (Fin.tail w))
    rw [hfun,TraceJet.δ]
    have hcd : ContDiff ℝ (1 : ℕ∞) (iteratedFDeriv ℝ n f) :=
      hf.iteratedFDeriv_right (by simp)
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
      hcd.differentiable (by simp) x
    let evalCLM : ContinuousMultilinearMap ℝ (fun _ : Fin n=>E) F →L[ℝ] F :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin n=>E) F (Fin.tail w)
    have hcomp : HasFDerivAt (fun y=>evalCLM (iteratedFDeriv ℝ n f y))
        (evalCLM.comp (fderiv ℝ (iteratedFDeriv ℝ n f) x)) x :=
      evalCLM.hasFDerivAt.comp x hdiff.hasFDerivAt
    change fderiv ℝ (fun y=>evalCLM (iteratedFDeriv ℝ n f y)) x (w 0) = _
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, evalCLM,ContinuousMultilinearMap.apply_apply]
    exact (iteratedFDeriv_succ_apply_left (𝕜:=ℝ) (f:=f) (x:=x) (n:=n) w).symm

/-- Every ordered local basis derivative has the same γ-independent
bound as the actual global coordinate derivative. -/
theorem realGroupedDelta_basis_bound {β t t' U_int μ γ J : ℝ}
    (hβ : 0≤β) (hγ0 : 0≤γ) (hγ1 : γ≤1)
    (ht : |t|≤J) (ht' : |t'|≤J*γ^4) (hμ : |μ|≤J*γ^4)
    (z : Cell L) {n : ℕ} (hn : 1≤n) (hn4 : n≤4)
    (a : Fin n→Fin 10) :
    ‖iteratedFDeriv ℝ n (realGroupedDelta β t t' U_int μ γ z) 0
      (fun i=>Pi.single (a i) (1:ℝ))‖ ≤ 20*β*J := by
  unfold realGroupedDelta
  rw [iteratedFDeriv_sub_const_apply hn]
  change ‖iteratedFDeriv ℝ n ((K_diag β t t' U_int μ γ) ∘ cellEmbed z) 0
    (fun i=>Pi.single (a i) (1:ℝ))‖ ≤ _
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right (cellEmbed z)
    (K_diag_smooth β t t' U_int μ γ) 0 (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply,map_zero]
  simp_rw [cellEmbed_groupedBasis]
  let ls : List (Bool × Label L) :=
    List.ofFn fun i : Fin n=>((groupIndex.symm (a i)).1,(z,(groupIndex.symm (a i)).2))
  have hne : ls≠[] := by
    intro hh
    have hl := congrArg List.length hh
    simp [ls] at hl
    omega
  have hlen : ls.length≤4 := by simpa [ls] using hn4
  have h := norm_derivsList_K_diag_le (L:=L) (U_int:=U_int) hβ hγ0 hγ1 ht ht' hμ hne hlen
  have hEq : basisList ls = List.ofFn (fun i : Fin n=>
      axisBasis ((groupIndex.symm (a i)).1) (z,(groupIndex.symm (a i)).2)) := by
    simp only [basisList,ls,List.map_ofFn,Function.comp_def]
  rw [hEq,derivsList_ofFn_eq (K_diag_smooth β t t' U_int μ γ)] at h
  exact h

#print axioms realGroupedDelta_basis_bound
#print axioms K_diag_realCell
#print axioms realGroupedDelta_cell
#print axioms K_diag_grouped_real
#print axioms realGroupedDelta_analytic
#print axioms realGroupedDelta_herm
end Hubbard.Ward.Weak
