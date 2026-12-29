module
public import NoGo.WardBound

@[expose] public section

/-!
# Exact two-band diagonal interpolation for PR 108

For each 1 ≤ j ≤ r use vertical frequencies j and j+r, reversing the
horizontal carrier sign in the latter. A bounded positive amplitude for
each of these two waves matches both the horizontal and the diagonal
Peierls profile. No high-frequency box inversion is needed.
-/

noncomputable section
namespace Hubbard.Ward.Weak
open Torus Real

def ratio (x : ℝ) : ℝ := if x = 0 then 1 else Real.tan x / x

theorem ratio_bounds {x : ℝ} (hx : 0 ≤ x) (hp : x ≤ π/8) :
    1 ≤ ratio x ∧ ratio x ≤ 1 + x ^ 2 := by
  rcases hx.eq_or_lt with h|h
  · subst x
    norm_num [ratio]
  rw [ratio, ite_eq_right h.ne']
  have hs : x ≤ 1/2 := by linarith [Real.pi_le_four]
  have hx2 : x ^ 2 ≤ 1/4 := by nlinarith
  have hc : 1/2 ≤ Real.cos x := by
    linarith [Real.one_sub_sq_div_two_le_cos (x:=x)]
  constructor
  · exact (one_le_div h).mpr (Real.le_tan hx (by linarith [Real.pi_pos]))
  · rw [div_le_iff₀ h, Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith : 0 < Real.cos x)]
    apply (Real.sin_le hx).trans
    have h1 : 1 ≤ (1+x^2) * Real.cos x := by
      nlinarith [Real.one_sub_sq_div_two_le_cos (x:=x),
        mul_le_mul_of_nonneg_left hc (sq_nonneg x)]
    linarith only [mul_le_mul_of_nonneg_right h1 hx]

theorem half_sin {x : ℝ} (hx : 0 ≤ x) (hp : x ≤ π/2) : x / 2 ≤ Real.sin x := by
  apply le_trans _ (Real.mul_le_sin hx hp)
  have h : (1:ℝ)/2 ≤ 2/π := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_le_four])
  linarith only [mul_le_mul_of_nonneg_right h hx]

theorem cos_gap {x y : ℝ} (hx : 0 ≤ x) (hp : x ≤ π/8) (hy : 0 ≤ y) (hy' : y ≤ 2*x) :
    x ^ 2 / 2 ≤ Real.cos y - Real.cos (y+2*x) := by
  rw [Real.cos_sub_cos,show (y + (y + 2 * x)) / 2 = y + x by ring,
    show (y - (y + 2*x))/2 = -x by ring, Real.sin_neg]
  have h1 := half_sin hx (by linarith)
  have h2 : x/2 ≤ Real.sin (y+x) :=
    le_trans (by linarith) (half_sin (add_nonneg hy hx) (by linarith))
  linarith only [mul_le_mul h1 h2 (by positivity) ((by positivity : 0 ≤ x/2).trans h1)]

def adj (L n r j : ℕ) :=
  (ratio (angle L n / 2) - Real.cos (angle L j)) /
    (Real.cos (angle L j) - Real.cos (angle L (j+r:ℕ)))

def scale (L n r j : ℕ) (h : Bool) :=
  Real.sqrt ((if h then adj L n r j else 1 + adj L n r j) / 8)

theorem angle_nn (L k : ℕ) : 0 ≤ angle L k := by
  simp only [angle,Int.cast_natCast]
  positivity

theorem angle_mono (L : ℕ) {j k : ℕ} (hj : j ≤ k) : angle L j ≤ angle L k := by
  simp only [angle,Int.cast_natCast]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (by positivity)) (by positivity)

theorem angle_small {L r : ℕ} [NeZero L] (hr : 8 * r ≤ L) : angle L r / 2 ≤ π / 8 := by
  have hL : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  have h : 8 * (r:ℝ) ≤ L := by exact_mod_cast hr
  simp only [angle, Int.cast_natCast]
  field_simp
  linarith only [h]

variable {L n r j : ℕ} [NeZero L]

theorem adj_spec (hp : 0 < r) (hr : 8*r ≤ L) (hn : n ≤ r) (hj : j ≤ r) :
    0 ≤ adj L n r j ∧ adj L n r j ≤ 6 ∧
    (1+adj L n r j) * Real.cos (angle L j) - adj L n r j * Real.cos (angle L (j+r:ℕ))
      = ratio (angle L n / 2) := by
  let x := angle L r / 2
  have hx : 0 < x := by
    have hL : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
    simp only [x,angle,Int.cast_natCast]
    positivity
  have ht : angle L n / 2 ≤ x := by unfold x; linarith [angle_mono L hn]
  have ht0 : 0 ≤ angle L n / 2 := by linarith [angle_nn L n]
  have hy : angle L j ≤ 2*x := by unfold x; linarith [angle_mono L hj]
  have hy0 := angle_nn L j
  have he : angle L (j+r:ℕ) = angle L j + 2*x := by
    unfold x angle
    push_cast
    ring
  obtain ⟨hl,hu⟩ := ratio_bounds ht0 (ht.trans (angle_small hr))
  have ha : 0 ≤ ratio (angle L n / 2) - Real.cos (angle L j) := by
    linarith [Real.cos_le_one (angle L j)]
  have hb : ratio (angle L n / 2) - Real.cos (angle L j) ≤ 3*x^2 := by
    nlinarith only [hu, Real.one_sub_sq_div_two_le_cos (x:=angle L j),
      pow_le_pow_left₀ ht0 ht 2, pow_le_pow_left₀ hy0 hy 2]
  have hg : x^2 / 2 ≤ Real.cos (angle L j) - Real.cos (angle L (j+r:ℕ)) := by
    rw [he]
    exact cos_gap hx.le (angle_small hr) hy0 hy
  have hg' : 0 < Real.cos (angle L j) - Real.cos (angle L (j+r:ℕ)) :=
    lt_of_lt_of_le (by positivity) hg
  unfold adj
  refine ⟨div_nonneg ha hg'.le,(div_le_iff₀ hg').mpr (by linarith only [hb,hg]),?_⟩
  field_simp
  ring

theorem scale_bound (hp : 0 < r) (hr : 8*r ≤ L) (hn : n ≤ r) (hj : j ≤ r) (h : Bool) :
    ‖(scale L n r j h : ℂ)‖ ≤ 1 := by
  rw [scale,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_iff]
  obtain ⟨_,hu,_⟩ := adj_spec hp hr hn hj
  cases h <;> norm_num <;> linarith

theorem scale_sq (hp : 0 < r) (hr : 8*r ≤ L) (hn : n ≤ r) (hj : j ≤ r) (h : Bool) :
    scale L n r j h ^ 2 = (if h then adj L n r j else 1+adj L n r j) / 8 := by
  have ha := (adj_spec hp hr hn hj).1
  apply Real.sq_sqrt
  cases h <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> positivity

#print axioms adj_spec
#print axioms scale_bound
#print axioms scale_sq
end Hubbard.Ward.Weak
