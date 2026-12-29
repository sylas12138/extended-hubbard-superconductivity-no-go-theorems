module

public import NoGo.WardHilbert

@[expose] public section

/-!
# Weighted contraction estimates for all four contact classes (§4)

Positive kernels with bounded row and column sums suffice. In particular
a four-point connected kernel need only be bounded by the product of
two cross-weights. A three-point kernel uses two weights with a common
endpoint. The underlying state need not have clustering correlations.
-/

noncomputable section
namespace Hubbard.Ward

open Finset

structure Schur {X Y : Type} [Fintype X] [Fintype Y] (w : X → Y → ℝ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  pos : ∀ x y, 0 ≤ w x y
  row : ∀ x, (∑ y, w x y) ≤ M
  col : ∀ y, (∑ x, w x y) ≤ M

variable {X Y E I : Type} [Fintype X] [Fintype Y] [Fintype E] [Fintype I]
  {M : ℝ}

namespace Schur
variable {w : X → Y → ℝ}

theorem entry (h : Schur w M) (x : X) (y : Y) : w x y ≤ M :=
  (single_le_sum (f:=w x) (fun i _ => h.pos x i) (mem_univ y)).trans (h.row x)

theorem flip (h : Schur w M) : Schur (fun y x => w x y) M :=
  ⟨h.nonneg,fun y x => h.pos x y,h.col,h.row⟩

theorem leftSquare (h : Schur w M) (a : X → ℝ) :
    (∑ x, ∑ y, w x y * a x^2) ≤ M * ∑ x, a x^2 := by
  simp only [← sum_mul]
  rw [mul_sum]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h.row x) (sq_nonneg _)

theorem contract (h : Schur w M) (a : X → ℝ) (b : Y → ℝ) :
    (∑ x, ∑ y, w x y * (a x * b y)) ≤
    M / 2 * ((∑ x, a x^2) + (∑ y, b y^2)) := by
  have hp (x : X) (y : Y) :
      w x y * (a x * b y) ≤ (w x y * a x^2 + w x y * b y^2) / 2 := by
    linarith only [mul_nonneg (h.pos x y) (sq_nonneg (a x - b y))]
  apply (sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => hp x y).trans
  simp only [div_eq_mul_inv,← sum_mul, sum_add_distrib]
  rw [← div_eq_mul_inv,← div_eq_mul_inv M]
  have ha := h.leftSquare a
  simp only [← sum_mul] at ha
  have hb := h.flip.leftSquare b
  rw [sum_comm] at hb
  linarith only [ha,hb]

theorem tensor (h : Schur w M) :
    Schur (fun x : X × X => fun y : Y × Y => w x.1 y.1 * w x.2 y.2) (M^2) := by
  refine ⟨sq_nonneg _,fun _ _ => mul_nonneg (h.pos _ _) (h.pos _ _), ?_, ?_⟩
  · rintro ⟨a,b⟩
    simp only [Fintype.sum_prod_type,← mul_sum,← sum_mul]
    rw [sq]
    exact mul_le_mul (h.row _) (h.row _) (sum_nonneg fun _ _ => h.pos _ _) h.nonneg
  · rintro ⟨a,b⟩
    simp only [Fintype.sum_prod_type,← mul_sum,← sum_mul]
    rw [sq]
    exact mul_le_mul (h.col _) (h.col _) (sum_nonneg fun _ _ => h.pos _ _) h.nonneg

theorem fork (h : Schur w M) :
    Schur (fun x : X × X => fun y : Y => w x.1 y * w x.2 y) (M^2) := by
  refine ⟨sq_nonneg _,fun _ _ => mul_nonneg (h.pos _ _) (h.pos _ _), ?_, ?_⟩
  · rintro ⟨a,b⟩
    apply (sum_le_sum (s:=univ) (fun y _ =>
      mul_le_mul_of_nonneg_left (h.entry b y) (h.pos a y))).trans
    rw [← sum_mul, sq]
    exact mul_le_mul_of_nonneg_right (h.row _) h.nonneg
  · intro y
    simp only [Fintype.sum_prod_type,← mul_sum,← sum_mul]
    rw [sq]
    exact mul_le_mul (h.col _) (h.col _) (sum_nonneg fun _ _ => h.pos _ _) h.nonneg

end Schur

def rowMass (u : I → E → ℂ) (a : E) := Real.sqrt (sqL (gram u u a))

theorem rowMass_nonneg (u : I → E → ℂ) (a : E) : 0 ≤ rowMass u a := Real.sqrt_nonneg _

theorem rowMass_sq (u : I → E → ℂ) (a : E) :
    rowMass u a ^ 2 = ∑ b, ‖gram u u a b‖ ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem rowMass_sum (u : I → E → ℂ) : ∑ a, rowMass u a ^ 2 = hs u := by
  simp only [hs, rowMass_sq]

theorem hs_nonneg (u : I → E → ℂ) : 0 ≤ hs u :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype E] in
theorem norm_gram (u : I → E → ℂ) (a b : E) :
    ‖gram u u a b‖ = ‖gram u u b a‖ := by
  rw [← star_gram u a b, norm_star]

omit [Fintype E] in
theorem norm_star_gram (u : I → E → ℂ) (a b : E) :
    ‖gram (star u) (star u) a b‖ = ‖gram u u a b‖ := by
  have he : gram (star u) (star u) a b = gram u u b a := by
    simp only [gram,Pi.star_apply,star_star,mul_comm]
  rw [he,norm_gram u b a]

theorem rowMass_star (u : I → E → ℂ) (a : E) :
    rowMass (star u) a = rowMass u a := by
  simp only [rowMass,sqL,norm_star_gram]

theorem hs_star (u : I → E → ℂ) : hs (star u) = hs u := by
  simp only [hs,norm_star_gram]

namespace Schur
variable {w : E → E → ℝ}

theorem allFour (h : Schur w M) (u v : I → E → ℂ) (he : hs u = hs v) :
    (∑ a, ∑ b, ∑ c, ∑ d,
      (w a c * w b d) * (‖gram u u a b‖ * ‖gram v v c d‖)) ≤ M^2 * hs u := by
  have hc := h.tensor.contract
    (fun x => ‖gram u u x.1 x.2‖) (fun y => ‖gram v v y.1 y.2‖)
  simp only [Fintype.sum_prod_type] at hc
  apply hc.trans
  change M^2 / 2 * (hs u + hs v) ≤ _
  rw [← he]
  exact le_of_eq (by ring)

theorem three (h : Schur w M) (u v : I → E → ℂ) (he : hs u = hs v) :
    (∑ a, ∑ b, ∑ c, (w a c * w b c) * (‖gram u u a b‖ * rowMass v c)) ≤ M^2 * hs u := by
  have hc := h.fork.contract (fun x => ‖gram u u x.1 x.2‖) (rowMass v)
  simp only [Fintype.sum_prod_type, rowMass_sum] at hc
  apply hc.trans
  change M^2 / 2 * (hs u + hs v) ≤ _
  rw [← he]
  exact le_of_eq (by ring)

theorem two (h : Schur w M) (u v : I → E → ℂ) (he : hs u = hs v) :
    (∑ a, ∑ b, w a b * (rowMass u a * rowMass v b)) ≤ M * hs u := by
  apply (h.contract (rowMass u) (rowMass v)).trans
  rw [rowMass_sum, rowMass_sum, ← he]
  exact le_of_eq (by ring)

end Schur

theorem rowMass_ge (u : I → E → ℂ) (e f : E) :
    ‖gram u u e f‖ ≤ rowMass u e := by
  apply le_of_sq_le_sq _ (rowMass_nonneg u e)
  rw [rowMass_sq]
  exact single_le_sum (f:=fun g => ‖gram u u e g‖^2) (fun _ _ => sq_nonneg _) (mem_univ f)

def Gradients {V : Type} (G : Links V E) (u : I → E → ℂ) : Prop :=
  ∀ i, ∃ f, u i = G.d f

omit [Fintype E] [Fintype I] in
theorem Gradients.starred {V : Type} {G : Links V E} {u : I → E → ℂ} (h : Gradients G u) :
    Gradients G (star u) := by
  intro i
  obtain ⟨f,hf⟩ := h i
  exact ⟨star f, by simp only [Pi.star_apply, hf, G.d_star]⟩

omit [Fintype E] in
theorem Gradients.row {V : Type} {G : Links V E} {u : I → E → ℂ} (h : Gradients G u) (e : E) :
    ∃ g, gram u u e = G.d g := by
  choose f hf using h
  refine ⟨fun x => ∑ i, u i e * star (f i x), ?_⟩
  funext l
  simp only [gram,hf,Links.d,star_sub,mul_sub,sum_sub_distrib]

#print axioms Schur.allFour
#print axioms Schur.three
#print axioms Schur.two

end Hubbard.Ward
