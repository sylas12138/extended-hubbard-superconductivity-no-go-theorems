module

public import NoGo.WardKernels
public import NoGo.WardBound

@[expose] public section

/-!
# All fourth-QBP remainder terms to the one-sided family bound

This file connects the sixteen contacts, the noncommutative expansion
and the exact Fourier test. In particular the family bound follows from
local operator estimates and gradient bounds, without being separately
assumed.
-/

noncomputable section
namespace Hubbard.Ward
open scoped ComplexOrder

variable {V E I : Type} [Fintype E] [Fintype I]
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {w : E → E → ℝ} {M K : ℝ} {G : Fields V E}
variable {τ : A →ₚ[ℂ] ℂ}
variable {k : Kernels E A}
variable {u : I → E → ℂ}

namespace Kernels

theorem four_bound (hw : Schur w M) (ht : τ 1 = 1)
    (h : k.Contacts w) (u : I → E → ℂ) :
    mass τ (fun i j => (k.pairedJet u i j).four) ≤ 10 * M^2 * hs u := by
  have h₁ := sum_all hw ht u (star u) (hs_star u).symm h.all
  have h₂ := mass_swap (sum_all hw ht (star u) u (hs_star u) h.allC)
  have h₃ := mass_sub (mass_mul 8 h₁) (mass_mul 2 h₂)
  simp only [Pi.star_apply,star_star,hs_star] at h₃
  simp only [pairedJet,eval,Jet4.four,double_W2]
  exact h₃.trans (le_of_eq (by push_cast; ring))

theorem triple_bound (hw : Schur w M) (ht : τ 1 = 1) (hk : 0 ≤ K)
    (h : k.Contacts w) (c : k.Currents G τ K) (hu : Motions G u) :
    mass τ (fun i j => (k.pairedJet u i j).triple) ≤ 36 * K * M^2 * hs u := by
  have h₁ := mass_swap (sum_three hw ht hk hu.starred (rfl : hs (star u) = _)
    h.t₂₃₄ c.x₁)
  have h₂ := mass_Jrev (mass_swap (sum_three hw ht hk hu (hs_star u) h.t₁₃₄ c.x₂))
  have h₃ := mass_Jrev (sum_three hw ht hk hu.starred (hs_star u).symm h.t₁₂₃ c.x₄)
  have h₄ := mass_Jrev (sum_three hw ht hk hu rfl h.t₁₂₄ c.x₃)
  have h₅ := mass_swap (sum_three hw ht hk hu.starred (rfl : hs (star u) = _)
    h.t₂₃₄c c.x₁)
  have h₆ := mass_Jrev (mass_swap (sum_three hw ht hk hu (hs_star u) h.t₁₃₄c c.x₂))
  have ht' := mass_sub (mass_mul 4 (mass_add (mass_add (mass_add h₁ h₂) h₃) h₄))
    (mass_add h₅ h₆)
  simp only [Pi.star_apply,star_star,hs_star] at ht'
  simp only [pairedJet,eval,Jet4.triple,double_W]
  exact ht'.trans (le_of_eq (by push_cast; ring))

theorem pairs_bound (hw : Schur w M) (ht : τ 1 = 1)
    (h : k.Contacts w) (u : I → E → ℂ) :
    mass τ (fun i j => (k.pairedJet u i j).twoPairs) ≤ 20 * M^2 * hs u := by
  have h₁ := sum_pairs hw ht (star u) (star u) rfl h.p₂₃ h.p₁₄
  have h₂ := sum_pairs hw ht (star u) u (hs_star u) h.p₂₄ h.p₁₃
  have h₃ := sum_pairs hw ht (star u) u (hs_star u) h.p₂₄c h.p₁₃c
  have h₄ := sum_pairs hw ht (star u) (star u) rfl h.p₂₃c h.p₁₄c
  have ht' := mass_sub (mass_mul 4 (mass_add h₁ h₂)) (mass_add h₃ h₄)
  simp only [Pi.star_apply,star_star,hs_star] at ht'
  simp only [pairedJet,eval,Jet4.twoPairs,Cmt_W]
  exact ht'.trans (le_of_eq (by push_cast; ring))

theorem endpoints_bound (hw : Schur w M) (ht : τ 1 = 1) (hk : 0 ≤ K)
    (h : k.Contacts w) (c : k.Currents G τ K) (hu : Motions G u) :
    mass τ (fun i j => (k.pairedJet u i j).endpoints) ≤
      8 * nestedCost M K * hs u := by
  have h₁ := sum_nested hw ht hk hu.starred hu.starred rfl h.p₂₃ h.e₂₃ c.x₁ c.x₄
  have h₂ := sum_nested hw ht hk hu hu.starred (hs_star u).symm h.p₁₃ h.e₁₃ c.x₂ c.x₄
  have h₃ := sum_nested hw ht hk hu.starred hu (hs_star u) h.p₂₄ h.e₂₄ c.x₁ c.x₃
  have h₄ := sum_nested hw ht hk hu hu rfl h.p₁₄ h.e₁₄ c.x₂ c.x₃
  have ht' := mass_mul 2 (mass_add (mass_add (mass_add h₁ h₂) h₃) h₄)
  simp only [Pi.star_apply,star_star,hs_star] at ht'
  simp only [pairedJet,eval,Jet4.endpoints,J_rev (W _ k.x₂) (W2 _ _ _)]
  exact ht'.trans (le_of_eq (by push_cast; ring))

def contactCost (M K : ℝ) :=
  (10*M^2 + 36*K*M^2 + 20*M^2 + 8*nestedCost M K)/8

theorem cost_nonneg (hm : 0 ≤ M) (hk : 0 ≤ K) : 0 ≤ contactCost M K := by
  unfold contactCost nestedCost
  positivity

theorem lower (hw : Schur w M) (ht : τ 1 = 1) (hk : 0 ≤ K)
    (h : k.Contacts w) (hc : k.Conjugate) (c : k.Currents G τ K) (hu : Motions G u)
    {d : I → I → ℝ} (hd : ∀ i j, 8*d i j = reτ τ (k.pairedJet u i j).raw) :
    -(contactCost M K * hs u) ≤ ∑ i, ∑ j, d i j := by
  have hl := fourth_lower (reτ τ) (reτ_pos τ) _ (k.firstPair u)
    (k.first_eq u) (k.second_eq hc u) d hd _ _ _ _
    (mass_lower (four_bound hw ht h u))
    (mass_lower (triple_bound hw ht hk h c hu))
    (mass_lower (pairs_bound hw ht h u))
    (mass_lower (endpoints_bound hw ht hk h c hu))
  exact le_trans (le_of_eq (by unfold contactCost; ring)) hl

end Kernels

theorem derived_fourth {L : Links V E} {R : Form E}
    (hw : Schur w M) (ht : τ 1 = 1) (hk : 0 ≤ K)
    (h : k.Contacts w) (hc : k.Conjugate) (c : k.Currents L.fields τ K)
    (f : I → V → ℂ)
    (hd : ∀ i j, 8*L.paired R (f i) (star (f i)) (star (f j)) (f j) =
      reτ τ (k.pairedJet (fun i => L.d (f i)) i j).raw) :
    FourthLower L R (Kernels.contactCost M K) f :=
  Kernels.lower hw ht hk h hc c (L.motions f) hd

#print axioms Kernels.lower
#print axioms derived_fourth

end Hubbard.Ward
