module

public import NoGo.WardShell
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Characters of the discrete two-torus and exact gradient orthogonality

The frequency coordinates are residues, while bounds use small integer lifts.
-/

noncomputable section
namespace Hubbard.Ward.Torus
open Finset

abbrev Cell (L : ℕ) := ZMod L × ZMod L
abbrev Bond (L : ℕ) := Cell L × Bool

variable {L : ℕ} [NeZero L]

def step (b : Bool) : Cell L := if b then (0,1) else (1,0)

def G (L : ℕ) : Links (Cell L) (Bond L) :=
  ⟨fun z => z.1, fun z => z.1 + step z.2⟩

def wave (p z : Cell L) : ℂ := ZMod.stdAddChar (p.1 * z.1 + p.2 * z.2)

theorem wave_norm (p z : Cell L) : ‖wave p z‖ = 1 := by
  rw [wave, ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem wave_add_r (p x y : Cell L) : wave p (x+y) = wave p x * wave p y := by
  simp only [wave, Prod.fst_add,Prod.snd_add,mul_add,
    AddChar.map_add_eq_mul]
  ring

theorem wave_add_l (p q x : Cell L) : wave (p+q) x = wave p x * wave q x := by
  simp only [wave,Prod.fst_add,Prod.snd_add,add_mul,AddChar.map_add_eq_mul]
  ring

theorem wave_neg (p x : Cell L) : wave (-p) x = star (wave p x) := by
  have hz : wave p x ≠ 0 := norm_ne_zero_iff.mp (by simp [wave_norm])
  apply mul_left_cancel₀ hz
  rw [← wave_add_l,add_neg_cancel,← sqNormC,wave_norm]
  simp [wave]

theorem wave_orth (p q : Cell L) (hne : p ≠ q) :
    ∑ z : Cell L, wave p z * star (wave q z) = 0 := by
  have aux (k : ZMod L) (hk : k ≠ 0) :
      ∑ j, ZMod.stdAddChar (k*j) = 0 := by
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar L hk)
  simp only [← wave_neg, ← wave_add_l]
  simp only [wave, Fintype.sum_prod_type,
    AddChar.map_add_eq_mul, ← mul_sum, ← sum_mul, Prod.fst_sub,
    Prod.snd_sub, ← sub_eq_add_neg]
  by_cases h : p.1 = q.1
  · have h' : p.2 ≠ q.2 := fun hh => hne (Prod.ext h hh)
    rw [aux _ (sub_ne_zero.mpr h'),mul_zero]
  · rw [aux _ (sub_ne_zero.mpr h),zero_mul]

def grad (p : Cell L) (a : ℂ) (z : Bond L) : ℂ :=
  wave p z.1 * (a * (wave p (step z.2) - 1))

theorem grad_eq (p : Cell L) (a : ℂ) :
    (G L).d (fun z => a * wave p z) = grad p a := by
  funext z
  simp only [G,Links.d,grad,wave_add_r]
  ring

theorem grad_orth {I : Type} (p : I → Cell L) (a : I → ℂ)
    (hp : Function.Injective p) : Orth (fun i => grad (p i) (a i)) := by
  intro i j hij
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine sum_eq_zero fun s _ => ?_
  let c := fun k => a k * (wave (p k) (step s) - 1)
  have h := wave_orth (p i) (p j) (hp.ne hij)
  calc
    _ = (∑ z, wave (p i) z * star (wave (p j) z)) * (c i * star (c j)) := by
      rw [sum_mul]
      refine sum_congr rfl fun z _ => ?_
      simp only [grad,c,star_mul]
      ring
    _ = 0 := by rw [h,zero_mul]

def angle (L : ℕ) (k : ℤ) : ℝ := 2 * Real.pi * k / L

theorem char_exp (k : ℤ) : ZMod.stdAddChar (k : ZMod L) =
    Complex.exp (Complex.I * (angle L k : ℂ)) := by
  rw [ZMod.stdAddChar_coe,angle]
  push_cast
  congr 1
  ring

theorem step_char (p : Cell L) (b : Bool) :
    wave p (step b) = ZMod.stdAddChar (if b then p.2 else p.1) := by
  cases b <;> simp [wave,step]

theorem step_lip {p : Cell L} {r : ℕ}
    (hp : ∀ b : Bool, ∃ k : ℤ, (if b then p.2 else p.1) = (k:ZMod L) ∧ |k| ≤ 2*r)
    (b : Bool) :
    ‖wave p (step b) - 1‖ ≤ 4 * Real.pi * r / L := by
  obtain ⟨k,hk,hb⟩ := hp b
  rw [step_char,hk,char_exp]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs, angle, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
    abs_of_nonneg (Nat.cast_nonneg L : (0:ℝ) ≤ L)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h' : |(k:ℝ)| ≤ 2*(r:ℝ) := by exact_mod_cast hb
  linarith only [mul_le_mul_of_nonneg_left h' Real.pi_pos.le]

def gradCap := 32 * Real.pi ^ 2

theorem gradCap_nonneg : 0 ≤ gradCap := by unfold gradCap; positivity

theorem grad_bound {p : Cell L} {r : ℕ} {a : ℂ} (hr : 0 < r)
    (hp : ∀ b : Bool, ∃ k : ℤ, (if b then p.2 else p.1) = (k:ZMod L) ∧ |k| ≤ 2*r)
    (ha : ‖a‖ ≤ amp r) : sqL (grad p a) ≤ gradCap / r := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hl : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  let B := amp r * (4 * Real.pi * r / L)
  have he (z : Bond L) : ‖grad p a z‖ ≤ B := by
    simp only [grad,norm_mul,wave_norm,one_mul]
    exact mul_le_mul ha (step_lip hp z.2) (norm_nonneg _) ((norm_nonneg _).trans ha)
  apply le_trans (sum_le_sum (s:=univ)
    (fun z _ => pow_le_pow_left₀ (norm_nonneg _) (he z) 2))
  rw [sum_const,card_univ,nsmul_eq_mul]
  simp only [Bond,Cell,Fintype.card_prod,Fintype.card_bool,ZMod.card,
    Nat.cast_mul,Nat.cast_ofNat, B,mul_pow,amp_sq,gradCap]
  exact le_of_eq (by field_simp; ring)

theorem sine_lower {r : ℕ} (hr : 8*r ≤ L) :
    4 * (r:ℝ) / L ≤ Real.sin (angle L r) := by
  have hl : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  have hr' : 4 * (r:ℝ) ≤ L := by exact_mod_cast (show 4*r ≤ L by omega)
  rw [angle,Int.cast_natCast]
  have h : 2 * Real.pi * r / L ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hl]
    linarith only [mul_le_mul_of_nonneg_left hr' Real.pi_pos.le]
  apply le_trans _ (Real.mul_le_sin (by positivity) h)
  exact le_of_eq (by have := Real.pi_pos; field_simp; ring)

#print axioms grad_orth
#print axioms grad_bound

end Hubbard.Ward.Torus
