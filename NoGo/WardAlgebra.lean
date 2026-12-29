module

public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Noncommutative fourth-order QBP bookkeeping, §4 of PR 104

We work in an arbitrary associative ring, for example operator-valued
analytic germs at the identity link. All identities are exact. J is the
*unnormalized* anticommutator. The three differentiations after P₁ are
doubled, so that the resulting polynomial represents 8 D⁴W.

The derivative rule for the trace is an analytic input, not an algebraic
axiom. The derivations below differentiate operator-valued functions before
taking their base-point values. They need not be derivations of constant
finite matrices.
-/

noncomputable section

namespace Hubbard.Ward
variable {A : Type*} [Ring A]

def J (x y : A) := x*y + y*x
def Cmt (x y : A) := x*y - y*x
def P2 (x y xy : A) := xy + xy + J y x

/-- Twice the unnormalized trace differentiation operator for a dressed
current p and the ordinary directional derivative d. -/
structure Direction (A : Type*) [Ring A] where
  d : A →+ A
  mul : ∀ x y, d (x*y) = d x * y + x * d y

def Direction.traceStep (D : Direction A) (p x : A) := D.d x + D.d x + J p x

theorem Direction.jordan (D : Direction A) (x y : A) :
    D.d (J x y) = J (D.d x) y + J x (D.d y) := by
  simp only [J, map_add, D.mul]
  abel

theorem Cmt.jordan (x y z : A) :
    Cmt x (J y z) = J (Cmt x y) z + J y (Cmt x z) := by
  unfold J Cmt
  noncomm_ring

/-- Sign and order of the double commutator cost. -/
theorem doubleJordan (p₄ p₃ m : A) :
    J p₄ (J p₃ m) = J (J p₄ p₃) m - Cmt p₃ (Cmt p₄ m) := by
  unfold J Cmt
  noncomm_ring

/-- Label order is fixed, so no commuting of different derivatives is
required. p₃₄ denotes d₄ p₃. -/
structure Jet4 (A : Type*) where
  p₁ : A
  p₂ : A
  p₃ : A
  p₄ : A
  p₁₂ : A
  p₁₃ : A
  p₁₄ : A
  p₂₃ : A
  p₂₄ : A
  p₃₄ : A
  p₁₂₃ : A
  p₁₂₄ : A
  p₁₃₄ : A
  p₂₃₄ : A
  p₁₂₃₄ : A

namespace Jet4

def along (x y z t : A) (D₂ D₃ D₄ : Direction A) : Jet4 A :=
  ⟨x,y,z,t,D₂.d x,D₃.d x,D₄.d x,D₃.d y,D₄.d y,D₄.d z,
    D₃.d (D₂.d x),D₄.d (D₂.d x),D₄.d (D₃.d x),D₄.d (D₃.d y),D₄.d (D₃.d (D₂.d x))⟩

variable (p : Jet4 A)

def m₁₂ := P2 p.p₁ p.p₂ p.p₁₂
def m₃₄ := P2 p.p₃ p.p₄ p.p₃₄
def m₃ := p.p₁₂₃ + p.p₁₂₃ + J p.p₂₃ p.p₁ + J p.p₂ p.p₁₃
def m₄ := p.p₁₂₄ + p.p₁₂₄ + J p.p₂₄ p.p₁ + J p.p₂ p.p₁₄
def m₃₄' := p.p₁₂₃₄ + p.p₁₂₃₄ + J p.p₂₃₄ p.p₁ +
    J p.p₂₃ p.p₁₄ + J p.p₂₄ p.p₁₃ + J p.p₂ p.p₁₃₄

/-- Trace rule before square completion. -/
def raw := (4 : ℕ) • p.m₃₄' + (2 : ℕ) • J p.p₄ p.m₃ +
  (2 : ℕ) • J p.p₃ p.m₄ + (2 : ℕ) • J p.p₃₄ p.m₁₂ + J p.p₄ (J p.p₃ p.m₁₂)

theorem raw_along (x y z t : A) (D₂ D₃ D₄ : Direction A) :
    (along x y z t D₂ D₃ D₄).raw =
      D₄.traceStep t (D₃.traceStep z (D₂.traceStep y x)) := by
  simp only [along,raw,m₁₂,m₃,m₄,m₃₄',P2,Direction.traceStep,map_add,Direction.jordan]
  simp only [J, mul_add, add_mul]
  abel

/-- Positive after conjugate summation, not necessarily termwise. -/
def square := J p.m₃₄ p.m₁₂

def rest := - Cmt p.p₃ (Cmt p.p₄ p.m₁₂) + (2 : ℕ) • J p.p₄ p.m₃ +
  (2 : ℕ) • J p.p₃ p.m₄ + (4 : ℕ) • p.m₃₄'

theorem complete : p.raw = p.square + p.rest := by
  rw [raw, doubleJordan, square, rest, m₃₄, P2]
  simp only [J, add_mul, mul_add]
  abel

/-- Contact (i), all four labels connected. -/
def four := (8 : ℕ) • p.p₁₂₃₄ - (2 : ℕ) • Cmt p.p₃ (Cmt p.p₄ p.p₁₂)

/-- Contact (ii), three labels connected plus one remaining current. -/
def triple :=
    (4 : ℕ) • (J p.p₂₃₄ p.p₁ + J p.p₂ p.p₁₃₄ + J p.p₄ p.p₁₂₃ + J p.p₃ p.p₁₂₄)
    - (J (Cmt p.p₃ (Cmt p.p₄ p.p₂)) p.p₁ + J p.p₂ (Cmt p.p₃ (Cmt p.p₄ p.p₁)))

/-- Contact (iii), two contacts crossing the original pairs. -/
def twoPairs :=
    (4 : ℕ) • (J p.p₂₃ p.p₁₄ + J p.p₂₄ p.p₁₃)
    - (J (Cmt p.p₄ p.p₂) (Cmt p.p₃ p.p₁) + J (Cmt p.p₃ p.p₂) (Cmt p.p₄ p.p₁))

/-- Contact (iv), one cross contact, two currents. Endpoint terms retained. -/
def endpoints :=
    (2 : ℕ) • (J p.p₄ (J p.p₂₃ p.p₁) + J p.p₄ (J p.p₂ p.p₁₃) +
      J p.p₃ (J p.p₂₄ p.p₁) + J p.p₃ (J p.p₂ p.p₁₄))

theorem partition : p.rest = p.four + p.triple + p.twoPairs + p.endpoints := by
  simp only [rest, m₁₂, m₃, m₄, m₃₄', P2, four, triple, twoPairs, endpoints,
    J, Cmt, mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
  abel

theorem expansion :
    p.raw = p.square + (p.four + p.triple + p.twoPairs + p.endpoints) :=
  p.complete.trans (congrArg (p.square + ·) p.partition)

end Jet4

section Thermal
variable {ι : Type*} [Fintype ι] [StarRing A]

theorem star_P2 (x y xy : A) : star (P2 x y xy) = P2 (star x) (star y) (star xy) := by
  simp only [P2, J, star_add, star_mul]
  abel

/-- Positivity after summing both members of a paired test family. -/
theorem square_nonneg (τ : A →+ ℝ) (pos : ∀ z, 0 ≤ τ (star z * z))
    (p : ι → ι → Jet4 A) (M : ι → A)
    (h₁ : ∀ i j, (p i j).m₁₂ = M i)
    (h₂ : ∀ i j, (p i j).m₃₄ = star (M j)) :
    0 ≤ ∑ i, ∑ j, τ (p i j).square := by
  have eq : (∑ i, ∑ j, (p i j).square) =
      star (∑ i, M i) * (∑ i, M i) + (∑ i, M i) * star (∑ i, M i) := by
    simp only [Jet4.square, J, h₁, h₂, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, star_sum]
  simp only [← map_sum]
  rw [eq,map_add]
  have h := pos (star (∑ i, M i))
  rw [star_star] at h
  exact add_nonneg (pos _) h

/-- From the four separately controlled remainder classes to the
one-sided fourth-derivative bound. Bounds are on the sums after contracting
the family indices, not termwise estimates on the four-current expression. -/
theorem fourth_lower (τ : A →+ ℝ) (pos : ∀ z, 0 ≤ τ (star z * z))
    (p : ι → ι → Jet4 A) (M : ι → A)
    (h₁ : ∀ i j, (p i j).m₁₂ = M i)
    (h₂ : ∀ i j, (p i j).m₃₄ = star (M j)) (d : ι → ι → ℝ)
    (hD : ∀ i j, 8 * d i j = τ (p i j).raw)
    (c₁ c₂ c₃ c₄ : ℝ)
    (h₄ : -c₁ ≤ ∑ i, ∑ j, τ (p i j).four)
    (h₃ : -c₂ ≤ ∑ i, ∑ j, τ (p i j).triple)
    (h₂₂ : -c₃ ≤ ∑ i, ∑ j, τ (p i j).twoPairs)
    (h₂₁₁ : -c₄ ≤ ∑ i, ∑ j, τ (p i j).endpoints) :
    -(c₁ + c₂ + c₃ + c₄)/8 ≤ ∑ i, ∑ j, d i j := by
  have eq : 8 * (∑ i, ∑ j, d i j) = ∑ i, ∑ j, τ (p i j).raw := by
    simp only [Finset.mul_sum, hD]
  simp only [Jet4.expansion, map_add, Finset.sum_add_distrib] at eq
  linarith only [eq, h₄, h₃, h₂₂, h₂₁₁, square_nonneg τ pos p M h₁ h₂]

end Thermal

#print axioms Jet4.raw_along
#print axioms Jet4.partition
#print axioms fourth_lower
end Hubbard.Ward
