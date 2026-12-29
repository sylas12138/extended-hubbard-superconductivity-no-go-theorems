module
public import NoGo.Geometry
@[expose] public section

/-! # CAR derivatives of pure annihilators

The inductive definition generates exactly the homogeneous degree-n part
of the annihilator algebra supported on a given finite set. The coefficients
in that generating presentation are unrestricted. A graded commutator
with one creator differentiates the word and gives an Euler identity.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended
open Finset
variable {Δ n : ℕ} {G : Graph Δ} {B : Finset (Site G)} {A C : Op G}

/-- Finite linear combinations of degree-n pure annihilation words with
all sites in B, with no exchange or spin convention imposed. -/
inductive Pure (B : Finset (Site G)) : ℕ → Op G → Prop where
  | unit : Pure B 0 1
  | zero (n : ℕ) : Pure B n 0
  | add {n : ℕ} {A C : Op G} : Pure B n A → Pure B n C → Pure B n (A+C)
  | scale {n : ℕ} {A : Op G} (z : ℂ) : Pure B n A → Pure B n (z • A)
  | letter {n : ℕ} {A : Op G} (i : B) (s : Spin) :
      Pure B n A → Pure B (n+1) (A * ann (i.val,s))

lemma Pure.neg (ha : Pure B n A) : Pure B n (-A) := by
  rw [← neg_one_smul ℂ A]
  exact Pure.scale (-1) ha

lemma Pure.sub (ha : Pure B n A) (hc : Pure B n C) : Pure B n (A-C) := by
  rw [sub_eq_add_neg]
  exact ha.add hc.neg

lemma Pure.sum {ι : Type} [Fintype ι] {F : ι → Op G} (h : ∀ i, Pure B n (F i)) :
    Pure B n (∑ i, F i) := by
  classical
  suffices hsum : ∀ s : Finset ι, Pure B n (∑ i ∈ s, F i) from hsum univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero _
  | @insert i s hi ih => rw [sum_insert hi]; exact (h i).add ih

def stripMode (n : ℕ) (a : Mode G) (A : Op G) : Op G :=
  A * cre a - ((-1:ℂ)^n) • (cre a * A)

lemma stripMode_add (a : Mode G) :
    stripMode n a (A+C) = stripMode n a A + stripMode n a C := by
  simp only [stripMode,add_mul,mul_add,smul_add]
  abel

lemma stripMode_smul (a : Mode G) (z : ℂ) :
    stripMode n a (z • A) = z • stripMode n a A := by
  rw [stripMode,stripMode,smul_mul_assoc,mul_smul_comm,smul_sub,smul_comm z]

lemma stripMode_letter (a b : Mode G) :
    stripMode (n+1) a (A * ann b) =
      (if b = a then A else 0) - stripMode n a A * ann b := by
  have h : (if b = a then A else 0) = A * (ann b * cre a + cre a * ann b) := by
    rw [swap_ann_cre]
    split <;> simp
  rw [h,stripMode,stripMode,pow_succ,mul_neg_one,
    mul_add,sub_mul,smul_mul_assoc,mul_assoc,mul_assoc,mul_assoc]
  module

lemma Pure.strip (h : Pure B n A) (a : Mode G) :
    Pure B (n-1) (stripMode n a A) ∧ (n = 0 → stripMode n a A = 0) := by
  induction h with
  | unit =>
    have he : stripMode 0 a 1 = 0 := by simp [stripMode]
    rw [he]
    exact ⟨.zero _,fun _ => rfl⟩
  | zero n =>
    simp only [stripMode,zero_mul,mul_zero,smul_zero,sub_zero]
    exact ⟨.zero _,fun _ => trivial⟩
  | add _ _ ha hc =>
    rw [stripMode_add]
    exact ⟨ha.1.add hc.1, fun h => by rw [ha.2 h,hc.2 h,add_zero]⟩
  | scale z _ ha =>
    rw [stripMode_smul]
    exact ⟨.scale z ha.1,fun h => by rw [ha.2 h,smul_zero]⟩
  | @letter n A i s ha ih =>
    rw [stripMode_letter,Nat.succ_sub_one]
    refine ⟨Pure.sub ?_ ?_,by simp⟩
    · split
      · exact ha
      · exact .zero _
    · cases n with
      | zero => rw [ih.2 rfl,zero_mul]; exact .zero _
      | succ n => exact Pure.letter i s ih.1

lemma Pure.deg_zero (h : Pure B 0 A) : ∃ z : ℂ, A = z • 1 := by
  suffices ∀ {n : ℕ} {A : Op G}, Pure B n A → n = 0 → ∃ z : ℂ, A = z • 1 from this h rfl
  intro n A h
  induction h with
  | unit => intro _; exact ⟨1, (one_smul _ _).symm⟩
  | zero _ => intro _; exact ⟨0, (zero_smul _ _).symm⟩
  | add _ _ ha hc =>
    intro hn
    obtain ⟨a, rfl⟩ := ha hn
    obtain ⟨c, rfl⟩ := hc hn
    exact ⟨a + c, (add_smul _ _ _).symm⟩
  | scale z _ ha =>
    intro hn
    obtain ⟨a, rfl⟩ := ha hn
    exact ⟨z * a, (mul_smul _ _ _).symm⟩
  | letter _ _ _ _ => intro hn; exact (Nat.succ_ne_zero _ hn).elim

theorem Pure.euler (h : Pure B n A) :
    (∑ i : B, ∑ s : Spin, stripMode n (i.val, s) A * ann (i.val, s)) = (n : ℂ) • A := by
  induction h with
  | unit =>
    have he (a : Mode G) : stripMode 0 a 1 = 0 := by simp [stripMode]
    simp [he]
  | zero n =>
    simp [stripMode]
  | add _ _ ha hc =>
    simp only [stripMode_add, add_mul, sum_add_distrib, smul_add, ha, hc]
  | scale z _ ha =>
    simp only [stripMode_smul, smul_mul_assoc, ← Finset.smul_sum, ha, smul_comm z]
  | @letter n A i₀ s₀ _ ih =>
    have hterm (i : B) (s : Spin) :
        stripMode (n + 1) (i.val, s) (A * ann (i₀.val, s₀)) * ann (i.val, s) =
          (if (i₀, s₀) = (i, s) then A * ann (i.val, s) else 0) +
          (stripMode n (i.val, s) A * ann (i.val, s)) * ann (i₀.val, s₀) := by
      rw [stripMode_letter, sub_mul, mul_assoc, swap_ann_ann (i₀.val, s₀) (i.val, s),
        mul_neg (stripMode n (i.val, s) A), sub_neg_eq_add, ← mul_assoc]
      have hcond : ((i₀.val, s₀) = (i.val, s)) ↔ ((i₀, s₀) = (i, s)) :=
        ⟨fun h => Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2,
         fun h => by cases h; rfl⟩
      simp only [hcond, ite_mul, zero_mul]
    simp only [hterm, sum_add_distrib, ← Finset.sum_mul, ih, smul_mul_assoc]
    have hpick : (∑ i : B, ∑ s : Spin,
        if (i₀, s₀) = (i, s) then A * ann (i.val, s) else 0) = A * ann (i₀.val, s₀) := by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_ite_eq (i₀, s₀) (fun p : B × Spin => A * ann (p.1.val, p.2))
    rw [hpick, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_comm]

end Hubbard.GraphPair.Reflect.Extended

