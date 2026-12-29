module
public import NoGo.Derivative
public import NoGo.Invariant
public import NoGo.SpinComm
@[expose] public section

/-! # Vacuum-coefficient expansion of arbitrary pure annihilators

By the Euler identity for CAR derivatives, every degree-n pure annihilator
supported on a finite set B is reconstructed (up to n!) from its vacuum
matrix elements ⟨vac | A c†_{j_0 σ_0} ⋯ c†_{j_{n-1} σ_{n-1}} | vac⟩.
Every such coefficient has modulus at most 1 whenever A is a contraction.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended
open Finset Rotation
variable {Δ n : ℕ} {G : Graph Δ} {B : Finset (Site G)} {A : Op G}

def vac (G : Graph Δ) : State G := Rotation.vacuum false G

lemma vac_overlap : overlap (vac G) (vac G) = 1 := by
  simp [vac, Rotation.vacuum, basisVector, overlap]

lemma vac_dotR : dotR (vac G) (vac G) = 1 := normalized_dot vac_overlap

lemma ann_vac (a : Mode G) : ann a (vac G) = 0 := by
  have hv := (unique_vacuum (L := G) false (vac G)).mpr ⟨1, (one_smul _ _).symm⟩
  exact hv a.1 a.2

lemma ov_vac_cre (a : Mode G) (v : State G) : overlap (vac G) (cre a v) = 0 := by
  rw [← adj_ann, ann_vac]
  simp [overlap]

lemma ov_vac_stripMode (n : ℕ) (a : Mode G) (A : Op G) (v : State G) :
    overlap (vac G) (stripMode n a A v) = overlap (vac G) (A (cre a v)) := by
  simp only [stripMode, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    ov_sub, ov_smul, ov_vac_cre, mul_zero, sub_zero]

def creWord : {n : ℕ} → (Fin n → Site G) → Spins n → Op G
  | 0, _, _ => 1
  | _ + 1, j, σ => cre (j 0, σ 0) * creWord (fun k => j k.succ) (fun k => σ k.succ)

def annModes : {n : ℕ} → (Fin n → Mode G) → Op G
  | 0, _ => 1
  | _ + 1, m => annModes (fun k => m k.succ) * ann (m 0)

def annWord {n : ℕ} (j : Fin n → Site G) (σ : Spins n) : Op G :=
  annModes (fun k => (j k, σ k))

lemma creWord_contract (j : Fin n → Site G) (σ : Spins n) : Contract (creWord j σ) := by
  induction n with
  | zero => exact fun _ => le_rfl
  | succ n ih => exact (cre_contract _).mul (ih _ _)

def vacCoeff (A : Op G) (j : Fin n → Site G) (σ : Spins n) : ℂ :=
  overlap (vac G) (A (creWord j σ (vac G)))

lemma vacCoeff_norm (hA : Contract A) (j : Fin n → Site G) (σ : Spins n) :
    ‖vacCoeff A j σ‖ ≤ 1 :=
  ov_unit_bound vac_dotR.le ((hA _).trans ((creWord_contract j σ (vac G)).trans vac_dotR.le))

lemma sum_sites {α : Type} [Fintype α] {β : Type} [AddCommMonoid β]
    (f : (Fin (n + 1) → α) → β) :
    (∑ j, f j) = ∑ i : α, ∑ j' : Fin n → α, f (Fin.cons i j') := by
  rw [← Fintype.sum_prod_type' (f := fun (i : α) (j' : Fin n → α) => f (Fin.cons i j'))]
  exact ((Fin.consEquiv (fun _ : Fin (n + 1) => α)).sum_comp f).symm

theorem Pure.reconstruct (h : Pure B n A) :
    ((n.factorial : ℕ) : ℂ) • A =
      ∑ j : Fin n → B, ∑ σ : Spins n,
        vacCoeff A (fun k => (j k).val) σ • annWord (fun k => (j k).val) σ := by
  induction n generalizing A with
  | zero =>
    obtain ⟨z, rfl⟩ := h.deg_zero
    rw [Fintype.sum_unique, Fintype.sum_unique]
    simp [vacCoeff, creWord, annWord, annModes, ov_smul, vac_overlap]
  | succ n ih =>
    have hfac : (((n + 1).factorial : ℕ) : ℂ) • A =
        (n.factorial : ℂ) • (((n + 1 : ℕ) : ℂ) • A) := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_smul, smul_comm]
    rw [hfac, ← h.euler, Finset.smul_sum, sum_sites]
    refine sum_congr rfl (fun i _ => ?_)
    rw [Finset.smul_sum]
    have hstep (s : Spin) :
        (n.factorial : ℂ) • (stripMode (n + 1) (i.val, s) A * ann (i.val, s)) =
          ∑ j' : Fin n → B, ∑ σ' : Spins n,
            vacCoeff A (fun k => (Fin.cons (α := fun _ => ↥B) i j' k).val) (Fin.cons s σ') •
              annWord (fun k => (Fin.cons (α := fun _ => ↥B) i j' k).val) (Fin.cons s σ') := by
      rw [← smul_mul_assoc, ih (h.strip (i.val, s)).1, Finset.sum_mul]
      refine sum_congr rfl (fun j' _ => ?_)
      rw [Finset.sum_mul]
      refine sum_congr rfl (fun σ' _ => ?_)
      rw [smul_mul_assoc]
      refine congrArg (· • _) ?_
      simp only [vacCoeff, creWord, Fin.cons_zero, Fin.cons_succ, mul_apply_eq_comp]
      exact ov_vac_stripMode (n + 1) (i.val, s) A (creWord (fun k => (j' k).val) σ' (vac G))
    simp only [hstep]
    rw [sum_comm]
    refine sum_congr rfl (fun j' _ => ?_)
    rw [sum_spins]

end Hubbard.GraphPair.Reflect.Extended
