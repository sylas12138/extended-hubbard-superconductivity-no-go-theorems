module
public import NoGo.WeakJoinSource
public import NoGo.LocalitySlice

@[expose] public section
noncomputable section
namespace Hubbard.Ward.Weak
open Finset Torus Geometry Locality Bridge
open scoped ContDiff

variable {L : ℕ} [NeZero L]

/-- Exactly ten real coordinates per anchor cell. -/
def groupIndex : Bool × Option Dir ≃ Fin 10 :=
  Fintype.equivOfCardEq (by simp [Dir])

def groupParam (x : Src (Label L)) : Param (Cell L) 10 :=
  fun z i => let a := groupIndex.symm i
    if a.1 then x.2 (z,a.2) else x.1 (z,a.2)

def ungroupParam (x : Param (Cell L) 10) : Src (Label L) :=
  (fun l => x l.1 (groupIndex (false,l.2)), fun l => x l.1 (groupIndex (true,l.2)))

theorem ungroup_group (x : Src (Label L)) : ungroupParam (groupParam x)=x := by
  rcases x with ⟨a,b⟩
  unfold ungroupParam groupParam
  simp

theorem group_ungroup (x : Param (Cell L) 10) : groupParam (ungroupParam x)=x := by
  funext z i
  obtain ⟨⟨b,o⟩,rfl⟩ := groupIndex.surjective i
  cases b <;> simp [groupParam,ungroupParam]

/-- Actual finite-dimensional source regrouping, with continuous linear inverse. -/
def groupParamLinear : Src (Label L) ≃L[ℝ] Param (Cell L) 10 :=
  ({ toFun := groupParam
     invFun := ungroupParam
     left_inv := ungroup_group
     right_inv := group_ungroup
     map_add' := by
       intro x y
       funext z i
       dsimp [groupParam]
       split_ifs <;> rfl
     map_smul' := by
       intro c x
       funext z i
       dsimp [groupParam]
       split_ifs <;> rfl } : Src (Label L) ≃ₗ[ℝ] Param (Cell L) 10).toContinuousLinearEquiv

theorem groupParamLinear_apply (x : Src (Label L)) : groupParamLinear x = groupParam x := rfl

theorem groupParamLinear_symm_apply (x : Param (Cell L) 10) :
    groupParamLinear.symm x = ungroupParam x := rfl

/-- Coordinate injection into the selected anchor cell. -/
def groupedBasis (b : Bool) (l : Label L) : Fin 10 → ℝ :=
  Pi.single (groupIndex (b,l.2)) 1

theorem groupParam_axisBasis (b : Bool) (l : Label L) :
    groupParam (axisBasis b l) = edgeDir l.1 (groupedBasis b l) := by
  rcases l with ⟨l,o⟩
  funext z j
  obtain ⟨⟨b',o'⟩,rfl⟩ := groupIndex.surjective j
  by_cases hz : z=l
  · subst z
    by_cases ho : o'=o
    · subst o'
      cases b <;> cases b' <;>
        simp [groupParam,axisBasis,eA,eB,edgeDir,groupedBasis,Pi.single_apply]
    · cases b <;> cases b' <;>
        simp [groupParam,axisBasis,eA,eB,edgeDir,groupedBasis,Pi.single_apply,ho]
  · cases b <;> cases b' <;>
      simp [groupParam,axisBasis,eA,eB,edgeDir,groupedBasis,Pi.single_apply,hz]

theorem groupParamLinear_axisBasis (b : Bool) (l : Label L) :
    groupParamLinear (axisBasis b l) = edgeDir l.1 (groupedBasis b l) :=
  groupParam_axisBasis b l

/-- Embed the ten local real fields back into the original source space. -/
def cellEmbed (z : Cell L) : (Fin 10 → ℝ) →L[ℝ] Src (Label L) :=
  groupParamLinear.symm.toContinuousLinearMap.comp
    (({ toFun := fun u => Pi.single z u
        map_add' := fun u v => by
          funext z'
          by_cases h : z'=z <;> simp [Pi.single_apply,h]
        map_smul' := fun c u => by
          funext z'
          by_cases h : z'=z <;> simp [Pi.single_apply,h] } :
      (Fin 10 → ℝ) →ₗ[ℝ] Param (Cell L) 10).toContinuousLinearMap)

theorem groupParam_cellEmbed (z : Cell L) (u : Fin 10 → ℝ) :
    groupParam (cellEmbed z u) = Pi.single z u :=
  groupParamLinear.apply_symm_apply (Pi.single z u)

theorem cellEmbed_groupedBasis (z : Cell L) (i : Fin 10) :
    cellEmbed z (Pi.single i (1:ℝ)) =
      axisBasis ((groupIndex.symm i).1) (z,(groupIndex.symm i).2) := by
  apply groupParamLinear.injective
  change groupParam (cellEmbed z _) = groupParam (axisBasis _ _)
  rw [groupParam_cellEmbed,groupParam_axisBasis]
  simp [edgeDir,groupedBasis]

theorem groupedBasis_unit (b : Bool) (l : Label L) :
    LocalGaugeFamily.UnitAxis (groupedBasis b l) := by
  intro i
  by_cases h : i = groupIndex (b,l.2) <;> simp [groupedBasis,Pi.single_apply,h]

#print axioms groupParamLinear
#print axioms groupParam_axisBasis
#print axioms cellEmbed_groupedBasis
#print axioms groupedBasis_unit
end Hubbard.Ward.Weak

