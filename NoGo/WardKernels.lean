module

public import NoGo.WardContact

@[expose] public section

/-!
# Link kernels for the fourth variation

The label ordering of each kernel is explicit. For example k₁₃₄(c,d,a)
has the complete (3,4) pair first, and only then the remaining label 1.
Conjugate directions are scalar extensions of the real derivative.
-/

noncomputable section
namespace Hubbard.Ward

open scoped ComplexOrder
open Finset

structure Kernels (E : Type) (A : Type*) where
  x₁ : E → A
  x₂ : E → A
  x₃ : E → A
  x₄ : E → A
  k₁₂ : E → E → A
  k₁₃ : E → E → A
  k₁₄ : E → E → A
  k₂₃ : E → E → A
  k₂₄ : E → E → A
  k₃₄ : E → E → A
  k₁₂₃ : E → E → E → A
  k₁₂₄ : E → E → E → A
  k₁₃₄ : E → E → E → A
  k₂₃₄ : E → E → E → A
  k₁₂₃₄ : E → E → E → E → A

variable {V E I : Type} [Fintype E] [Fintype I]
variable {A : Type*} [CStarAlgebra A]
variable (k : Kernels E A)

namespace Kernels

def eval (a b c d : E → ℂ) : Jet4 A :=
  ⟨W a k.x₁, W b k.x₂, W c k.x₃, W d k.x₄,
    W2 a b k.k₁₂, W2 a c k.k₁₃, W2 a d k.k₁₄, W2 b c k.k₂₃, W2 b d k.k₂₄, W2 c d k.k₃₄,
    W3 a b c k.k₁₂₃, W3 a b d k.k₁₂₄, W3 c d a k.k₁₃₄, W3 c d b k.k₂₃₄,
    W4 a b c d k.k₁₂₃₄⟩

def pairedJet (u : I → E → ℂ) (i j : I) :=
  k.eval (u i) (star (u i)) (star (u j)) (u j)

def firstPair (u : I → E → ℂ) (i : I) :=
  P2 (W (u i) k.x₁) (W (star (u i)) k.x₂) (W2 (u i) (star (u i)) k.k₁₂)

structure Conjugate : Prop where
  x₃ : k.x₃ = star k.x₁
  x₄ : k.x₄ = star k.x₂
  k₃₄ : k.k₃₄ = star k.k₁₂

omit [Fintype I] in
theorem first_eq (u : I → E → ℂ) (i j : I) :
    (k.pairedJet u i j).m₁₂ = k.firstPair u i := rfl

omit [Fintype I] in
theorem second_eq (h : k.Conjugate) (u : I → E → ℂ) (i j : I) :
    (k.pairedJet u i j).m₃₄ = star (k.firstPair u j) := by
  simp only [pairedJet,eval,Jet4.m₃₄,firstPair,star_P2,h.x₃,h.x₄,h.k₃₄,W,W2,
    star_sum,star_smul,Pi.star_apply,star_star]

/-- Joint locality hypotheses at the level of the individual kernels
and their commutators. Products of two disjoint contacts never have to
be connected. -/
structure Contacts (w : E → E → ℝ) : Prop where
  all : AllContact w k.k₁₂₃₄
  allC : AllContact w (fun c d a b => Cmt (k.x₃ c) (Cmt (k.x₄ d) (k.k₁₂ a b)))
  t₁₂₃ : ThreeContact w k.k₁₂₃
  t₁₂₄ : ThreeContact w k.k₁₂₄
  t₁₃₄ : ThreeContact w k.k₁₃₄
  t₂₃₄ : ThreeContact w k.k₂₃₄
  t₁₃₄c : ThreeContact w (fun c d a => Cmt (k.x₃ c) (Cmt (k.x₄ d) (k.x₁ a)))
  t₂₃₄c : ThreeContact w (fun c d b => Cmt (k.x₃ c) (Cmt (k.x₄ d) (k.x₂ b)))
  p₁₃ : PairContact w k.k₁₃
  p₁₄ : PairContact w k.k₁₄
  p₂₃ : PairContact w k.k₂₃
  p₂₄ : PairContact w k.k₂₄
  p₁₃c : PairContact w (fun a c => Cmt (k.x₃ c) (k.x₁ a))
  p₁₄c : PairContact w (fun a d => Cmt (k.x₄ d) (k.x₁ a))
  p₂₃c : PairContact w (fun b c => Cmt (k.x₃ c) (k.x₂ b))
  p₂₄c : PairContact w (fun b d => Cmt (k.x₄ d) (k.x₂ b))
  e₁₃ : CommContact w k.k₁₃ k.x₂
  e₁₄ : CommContact w k.k₁₄ k.x₂
  e₂₃ : CommContact w k.k₂₃ k.x₁
  e₂₄ : CommContact w k.k₂₄ k.x₁

variable [PartialOrder A] [StarOrderedRing A]

structure Currents (G : Fields V E) (τ : A →ₚ[ℂ] ℂ) (K : ℝ) : Prop where
  x₁ : Current G τ K k.x₁
  x₂ : Current G τ K k.x₂
  x₃ : Current G τ K k.x₃
  x₄ : Current G τ K k.x₄

end Kernels

variable [PartialOrder A] [StarOrderedRing A]
variable {τ : A →ₚ[ℂ] ℂ}

def reτ (τ : A →ₚ[ℂ] ℂ) : A →+ ℝ where
  toFun := fun x => (τ x).re
  map_add' := by simp
  map_zero' := by simp

theorem reτ_pos (τ : A →ₚ[ℂ] ℂ) (x : A) : 0 ≤ reτ τ (star x * x) :=
  (Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg x))).1

omit [StarOrderedRing A] in
theorem mass_lower {F : I → I → A} {r : ℝ} (h : mass τ F ≤ r) :
    -r ≤ ∑ i, ∑ j, reτ τ (F i j) := by
  simp only [← map_sum]
  exact (abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1

omit [StarOrderedRing A] in
theorem mass_swap {F : I → I → A} {r : ℝ} (h : mass τ F ≤ r) :
    mass τ (fun i j => F j i) ≤ r := by
  rw [mass,sum_comm]
  exact h

omit [StarOrderedRing A] in
theorem mass_add {F H : I → I → A} {r s : ℝ} (hf : mass τ F ≤ r) (hh : mass τ H ≤ s) :
    mass τ (fun i j => F i j + H i j) ≤ r + s := by
  simp only [mass,sum_add_distrib,map_add]
  exact (norm_add_le _ _).trans (add_le_add hf hh)

omit [StarOrderedRing A] in
theorem mass_sub {F H : I → I → A} {r s : ℝ} (hf : mass τ F ≤ r) (hh : mass τ H ≤ s) :
    mass τ (fun i j => F i j - H i j) ≤ r + s := by
  simp only [mass,sum_sub_distrib,map_sub]
  exact (norm_sub_le _ _).trans (add_le_add hf hh)

omit [StarOrderedRing A] in
theorem mass_mul (n : ℕ) {F : I → I → A} {r : ℝ} (hf : mass τ F ≤ r) :
    mass τ (fun i j => n • F i j) ≤ (n:ℝ) * r := by
  simp only [mass,← Finset.smul_sum,map_nsmul]
  rw [nsmul_eq_mul,norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _)

omit [StarOrderedRing A] in
theorem mass_Jrev {F H : I → I → A} {r : ℝ}
    (h : mass τ (fun i j => J (F i j) (H i j)) ≤ r) :
    mass τ (fun i j => J (H i j) (F i j)) ≤ r := by
  simpa only [J_rev] using h

end Hubbard.Ward
