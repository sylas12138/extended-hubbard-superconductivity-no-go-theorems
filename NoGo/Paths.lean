module

public import NoGo.Physical
public import NoGo.WardCharge

@[expose] public section
noncomputable section

namespace Hubbard.GraphPair.Reflect
open Matrix SpinBasis Finset
open scoped MatrixOrder ComplexOrder

open Hubbard.Ward
variable {ι α γ κ : Type} [Fintype ι] [Fintype α] [Fintype γ] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

/-! # Same-path expansions, including the canonical sector
For two spin species use one shared family of Kraus labels. A marking
tags a spinless basis vector by its number, or by the sole element of
Unit for the unprojected trace. -/

abbrev EndM (ι : Type) := Module.End ℂ (Mat ι)

def wordMap (A B : γ → Mat ι) : EndM ι :=
  ∑ j, (LinearMap.mulLeft ℂ (A j)).comp (LinearMap.mulRight ℂ (B j)ᴴ)

lemma wordMap_apply (A B : γ → Mat ι) (X : Mat ι) :
    wordMap A B X = ∑ j, A j * X * (B j)ᴴ := by
  simp [wordMap,LinearMap.sum_apply,Matrix.mul_assoc]

lemma wordMap_mul (A B : γ → Mat ι) (C D : α → Mat ι) :
    wordMap A B * wordMap C D = wordMap
      (fun u : γ × α => A u.1 * C u.2) (fun u : γ × α => B u.1 * D u.2) := by
  apply LinearMap.ext
  intro X
  rw [mul_apply_eq_comp, wordMap_apply, wordMap_apply, wordMap_apply,Fintype.sum_prod_type]
  simp only [Finset.mul_sum,Finset.sum_mul,conjTranspose_mul,Matrix.mul_assoc]

lemma wordMap_pow (A B : γ → Mat ι) (n : ℕ) :
    ∃ (δ : Type) (_ : Fintype δ) (C D : δ → Mat ι),
      wordMap A B ^ n = wordMap C D ∧ wordMap A A ^ n = wordMap C C ∧
      wordMap B B ^ n = wordMap D D := by
  induction n with
  | zero =>
    have e : (1 : EndM ι) = wordMap (fun _ : Unit => 1) (fun _ => 1) := by
      apply LinearMap.ext
      intro X
      simp [wordMap_apply]
    rw [pow_zero,pow_zero,pow_zero]
    exact ⟨Unit,inferInstance,_,_,e,e,e⟩
  | succ n ih =>
    obtain ⟨δ,fd,C,D,hm,ha,hb⟩ := ih
    refine ⟨δ × γ,inferInstance,fun u => C u.1 * A u.2,fun u => D u.1 * B u.2,?_⟩
    rw [pow_succ,pow_succ,pow_succ,hm,ha,hb,wordMap_mul,wordMap_mul,wordMap_mul]
    exact ⟨rfl,rfl,rfl⟩

def projectedTrace (label : ι → κ) (G : EndM ι) : ℂ :=
  ∑ k, ∑ i, ∑ j, if label i = k ∧ label j = k then G (single i j 1) i j else 0

def amplitude (label : ι → κ) (A : γ → Mat ι) (u : γ × κ) : ℂ :=
  ∑ i, if label i = u.2 then A u.1 i i else 0

lemma diagonal_word (A B : Mat ι) (i j : ι) :
    (A * (single i j (1:ℂ) : Mat ι) * Bᴴ) i j = A i i * star (B j j) := by
  simp [Matrix.mul_apply,Matrix.single_apply,ite_and]

lemma projectedTrace_wordMap (label : ι → κ) (A B : γ → Mat ι) :
    projectedTrace label (wordMap A B) =
      ∑ u, amplitude label A u * star (amplitude label B u) := by
  rw [projectedTrace,Fintype.sum_prod_type,sum_comm (f:=fun i k =>
    amplitude label A (i,k) * star (amplitude label B (i,k)))]
  apply Fintype.sum_congr
  intro k
  simp only [wordMap_apply,Matrix.sum_apply,diagonal_word,
    amplitude,star_sum,Finset.sum_mul_sum]
  conv_rhs => rw [sum_comm]
  apply Fintype.sum_congr
  intro i
  conv_rhs => rw [sum_comm]
  apply Fintype.sum_congr
  intro j
  by_cases hi : label i = k <;> by_cases hj : label j = k <;> simp [hi,hj]

theorem projectedTrace_compare (label : ι → κ) (A B : γ → Mat ι) (n : ℕ) :
    (projectedTrace label (wordMap A B ^ n)).re ^ 2 ≤
      (projectedTrace label (wordMap A A ^ n)).re *
      (projectedTrace label (wordMap B B ^ n)).re := by
  obtain ⟨δ,fd,C,D,hm,ha,hb⟩ := wordMap_pow A B n
  have diag (U : δ → Mat ι) :
      (projectedTrace label (wordMap U U)).re = selfSum (amplitude label U) := by
    rw [projectedTrace_wordMap]
    simp only [selfSum,Complex.re_sum,Complex.star_def,Complex.mul_conj,
      Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [hm,ha,hb,diag,diag,projectedTrace_wordMap]
  exact path_cauchy _ _


/-- The extra quadratic term is exactly what makes each discretization
a common path sum. Zero eigenvalues of the interaction are allowed. -/
def noJump (P : Mat ι) (s : ℝ) : Mat ι := 1 - (s:ℂ) • P

def pathStep (P : Mat ι) (N : α → Mat ι) (s : ℝ) : Option α → Mat ι
  | none => noJump P s
  | some a => ((Real.sqrt s):ℂ) • N a

def squareTerm (P M : Mat ι) : EndM ι :=
  (LinearMap.mulLeft ℂ P).comp (LinearMap.mulRight ℂ M)

lemma squareTerm_apply (P M X : Mat ι) : squareTerm P M X = P * X * M :=
  (Matrix.mul_assoc _ _ _).symm

lemma noJump_apply {M : Mat ι} (hm : M.IsHermitian) (P X : Mat ι) (s : ℝ) :
    noJump P s * X * (noJump M s)ᴴ =
      X - (s:ℂ) • (P * X + X * M) + ((s^2:ℝ):ℂ) • (P * X * M) := by
  simp only [noJump,conjTranspose_sub,conjTranspose_one,conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,hm.eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,
    mul_smul_comm,smul_mul_assoc,smul_sub,smul_add,smul_smul,Complex.ofReal_mul,sq]
  abel

lemma wordMap_step {M : Mat ι} {W B : Matrix α α ℝ}
    (hm : M.IsHermitian) (hw : ∀ i j, W i j = ∑ a, B a i * B a j)
    (P : Mat ι) (N : α → Mat ι) {s : ℝ} (hs : 0 ≤ s) :
    wordMap (pathStep P (mix B N) s) (pathStep M (mix B N) s) =
      (1 : EndM ι) - (s:ℂ) • splitGen P M N W + ((s^2:ℝ):ℂ) • squareTerm P M := by
  apply LinearMap.ext
  intro X
  rw [wordMap_apply,Fintype.sum_option,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,one_apply_eq_self,splitGen_apply,
    crossW_factor N hw,squareTerm_apply,smul_sub,Finset.smul_sum]
  simp only [pathStep, noJump_apply hm,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    mul_smul_comm,smul_mul_assoc,smul_smul,← Complex.ofReal_mul,Real.mul_self_sqrt hs,sandwich_apply]
  abel

end Hubbard.GraphPair.Reflect
