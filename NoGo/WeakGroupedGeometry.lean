module
public import NoGo.WeakGroupedReal
public import NoGo.WeakLocalHamUniform
public import NoGo.WeakJoinLocalSupport
public import NoGo.LocalityKernelPullback

@[expose] public section
noncomputable section
namespace Hubbard.Ward.Weak
open Finset Torus Locality

variable {L : ℕ} [NeZero L]

theorem realGroupSupp_dist (z : Cell L) {x : Cell L} (hx : x∈realGroupSupp z) :
    (torusGraph L).dist z x ≤ 2 := by
  unfold realGroupSupp at hx
  rcases Finset.mem_insert.mp hx with rfl|hx
  · simp [(torusGraph L).dist_self]
  · obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hx
    exact torus_dist_disp_le z d

theorem realGroupSupp_diam (z : Cell L) :
    (torusGraph L).diam (realGroupSupp z)≤4 := by
  apply (torusGraph L).diam_le_iff.mpr
  intro x hx y hy
  have h1:=realGroupSupp_dist z hx
  have h2:=realGroupSupp_dist z hy
  have hh := (torusGraph L).dist_triangle x z y
  rw [(torusGraph L).dist_symm x z] at hh
  omega

theorem realGroupSupp_deg (z : Cell L) :
    ((Finset.univ : Finset (Cell L)).filter fun e=>e=z).card≤1 := by
  have h : ((Finset.univ : Finset (Cell L)).filter fun e=>e=z) = {z} := by
    ext e; simp
  rw [h,Finset.card_singleton]

theorem torusCircleDist_zmodDist (x y : ZMod L) : torusCircleDist L x y=zmodDist (x-y) := by
  unfold torusCircleDist zmodDist
  have hh : y-x= -(x-y) := by ring
  rw [hh]
  by_cases h : x-y=0
  · rw [h]; simp
  · rw [ZMod.neg_val,ite_eq_right h]

theorem labelDist_torusGraph (l₁ l₂ : Label L) :
    labelDist L l₁ l₂ = ((torusGraph L).dist l₁.1 l₂.1:ℝ) := by
  unfold labelDist torusGraph
  simp only [torusCircleDist_zmodDist,Nat.cast_add]

/-- The pulled-back generic contact weight is precisely the previously
checked augmented exponential weight, with c=2*contact rate. -/
theorem labelWeight_eq (C γ : ℝ) (l₁ l₂ : Label L) :
    labelExpWeight L C (2*γ) l₁ l₂ =
      C*Real.exp (-γ*((torusGraph L).dist l₁.1 l₂.1:ℝ)) := by
  unfold labelExpWeight
  rw [labelDist_torusGraph]
  congr 2
  ring

#print axioms realGroupSupp_diam
#print axioms realGroupSupp_deg
#print axioms labelDist_torusGraph
#print axioms labelWeight_eq
end Hubbard.Ward.Weak
