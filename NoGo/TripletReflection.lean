module
public import NoGo.TripletOutcomes
@[expose] public section
/-! # The directed reflection identity on the physical Fock space -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound Measurement
open scoped ComplexOrder Matrix
variable {Δ K B : ℕ} {G : Graph Δ}
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def Frame.d (F : Frame G K B) (i : Fin K) : Op G :=
  lower (fun j : Exterior K B F.o => (j.val,F.t)) (fun j => star (F.Q j i))

def Frame.c (F : Frame G K B) (i : Fin K) : Op G := ann (lineSite F.o i,F.s)

theorem Frame.factor (F : Frame G K B) (i j : Fin K) :
    F.A i * F.A j = -(F.d i * F.d j * (F.c i * F.c j)) := by
  change F.d i * F.c i * (F.d j * F.c j) = _
  have h : F.c i * F.d j = -(F.d j * F.c i) := ann_lower_anti _ _ _
  rw [mul_assoc,← mul_assoc (F.c i),h,Pseudospin.nmOp,Pseudospin.mnOp]
  simp only [mul_assoc]

def Frame.cross (F : Frame G K B) (Y : Op G) (i j : Fin K) : ℝ :=
  dotR F.x ((-dag (Y*Y) * (F.d i * F.d j) * (F.c i * F.c j)) F.x)

lemma Frame.cross_eq (F : Frame G K B) (Y : Op G) (i j : Fin K) :
    dotR (Y (Y F.x)) (F.A i (F.A j F.x)) = F.cross Y i j := by
  have h0 : dotR (Y (Y F.x)) (F.A i (F.A j F.x)) =
      dotR ((Y*Y) F.x) ((F.A i * F.A j) F.x) := rfl
  rw [h0,F.factor,LinearMap.neg_apply,neg_dot,Frame.cross,
    Pseudospin.nmOp,Pseudospin.nmOp,LinearMap.neg_apply,neg_dot,
    mul_assoc (dag _),mul_apply_eq_comp (dag _)]
  rw [dotR,dotR,dag_ov]

lemma Frame.square_expansion (F : Frame G K B) (Y : Op G) (e : κ → Fin K) :
    let D := pairMean (fun i => F.A (e i))
    dotR (Y (Y F.x)) (D (D F.x)) =
      ((Fintype.card κ:ℝ)⁻¹)^2 * ∑ i, ∑ j, F.cross Y (e i) (e j) := by
  intro D
  simp only [D,pairMean,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,
    dotR_rmul,dotR_sum,Frame.cross_eq,← mul_sum,pow_two,mul_assoc]
  rw [sum_comm]

/-- A single reflection of the labels within every child realizes the lower bound
on the fixed interval. Each anchor occurs once as a source of a directed bond. -/
theorem Frame.single_reflection (F : Frame G K B) (Y : Op G)
    [AddCommGroup κ] [Nonempty κ] (e : ι → κ → Fin K) {a : ℝ}
    (h : (Fintype.card ι:ℝ) * a ≤ ∑ u,
      let D := pairMean (fun i => F.A (e u i))
      dotR (Y (Y F.x)) (D (D F.x))) :
    ∃ r : κ, (∀ i : κ, r - (r - i) = i) ∧
      (Fintype.card ι:ℝ) * Fintype.card κ * a ≤ ∑ u, ∑ i, F.cross Y (e u i) (e u (r-i)) := by
  obtain ⟨r,hr,hb⟩ := reflected_score (fun u i j => F.cross Y (e u i) (e u j))
  refine ⟨r,hr,?_⟩
  have hp : 0 < (Fintype.card κ:ℝ) := by exact_mod_cast Fintype.card_pos
  have h1 (u : ι) := F.square_expansion Y (e u)
  simp only [h1, ← mul_sum, inv_pow] at h
  have h2 := ((le_inv_mul_iff₀ (pow_pos hp 2)).mp h).trans hb
  apply le_of_mul_le_mul_left _ hp
  linarith only [h2]
#print axioms Frame.factor
#print axioms Frame.single_reflection
end Hubbard.GraphPair.Reflect.Extended.Triplet
