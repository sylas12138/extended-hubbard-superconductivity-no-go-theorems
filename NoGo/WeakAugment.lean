module
public import NoGo.WeakProfile
public import NoGo.WardFields

@[expose] public section

/-!
# Augmented gradients on edge and site labels

Only the fourth-order Hilbert–Schmidt bound uses the mass label. The
physical gauge estimate can discard it by positivity of the squared norm.
-/

noncomputable section
namespace Hubbard.Ward.Weak
open Torus Finset
variable {L r : ℕ} [NeZero L] {γ : ℝ}

def aug (γ : ℝ) (f : Cell L → ℂ) (e : Label L) : ℂ :=
  match e.2 with
  | none => (γ:ℂ) * f e.1
  | some d => (square L).d f (e.1,d)

def fields (L : ℕ) (γ : ℝ) : Fields (Cell L) (Label L) where
  d := {
    toFun := aug γ
    map_add' := by
      intro f g
      funext ⟨z,d⟩
      cases d <;> simp only [aug, Links.d, Pi.add_apply] <;> ring
    map_smul' := by
      intro c f
      funext ⟨z,d⟩
      cases d <;> simp only [aug, Links.d, Pi.smul_apply, smul_eq_mul,RingHom.id_apply] <;> ring
  }
  d_star := by
    intro f
    change aug γ (star f) = star (aug γ f)
    funext ⟨z,d⟩
    cases d <;> simp only [aug,Pi.star_apply,star_mul,(square L).d_star,
      Complex.star_def,Complex.conj_ofReal]
    ring

omit [NeZero L] in
theorem aug_motions {I : Type} (γ : ℝ) (f : I → Cell L → ℂ) :
    Motions (fields L γ) (fun i => aug γ (f i)) := fun i => ⟨f i,rfl⟩

theorem sq_aug (γ : ℝ) (f : Cell L → ℂ) :
    sqL (aug γ f) = sqL ((square L).d f) + γ ^ 2 * sqL f := by
  rw [sqL, Fintype.sum_prod_type, sqL, sqL]
  conv_rhs => lhs; rw [Fintype.sum_prod_type]
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  rw [Fintype.sum_option]
  simp only [aug,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem sq_d_le (γ : ℝ) (f : Cell L → ℂ) :
    sqL ((square L).d f) ≤ sqL (aug γ f) := by
  rw [sq_aug]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))

def symbol (γ : ℝ) (p : Cell L) : Option Dir → ℂ
  | none => γ
  | some d => wave p (disp d) - 1

def augWave (γ : ℝ) (p : Cell L) (a : ℂ) (e : Label L) : ℂ :=
  wave p e.1 * (a * symbol γ p e.2)

theorem aug_eq (γ : ℝ) (p : Cell L) (a : ℂ) :
    aug γ (fun z => a * wave p z) = augWave γ p a := by
  funext ⟨z,d⟩
  cases d <;> simp only [aug, square, Links.d, augWave,symbol,wave_add_r] <;> ring

theorem aug_orth {I : Type} (γ : ℝ) (p : I → Cell L) (a : I → ℂ)
    (hp : Function.Injective p) : Orth (fun i => augWave γ (p i) (a i)) := by
  intro i j hij
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine sum_eq_zero fun s _ => ?_
  let c := fun k => a k * symbol γ (p k) s
  have h := wave_orth (p i) (p j) (hp.ne hij)
  calc
    _ = (∑ z, wave (p i) z * star (wave (p j) z)) * (c i * star (c j)) := by
      rw [sum_mul]
      refine sum_congr rfl fun z _ => ?_
      simp only [augWave,c,star_mul]
      ring
    _ = 0 := by rw [h,zero_mul]

theorem disp_lip (p : Cell L) (B : ℝ) (hp : ∀ b : Bool, ‖wave p (step b) - 1‖ ≤ B)
    (d : Dir) : ‖wave p (disp d) - 1‖ ≤ 2 * B := by
  rcases d with ⟨_ | _,a⟩
  · simp only [disp,Bool.false_eq_true,ite_false]
    linarith only [hp a,norm_nonneg (wave p (step a)-1)]
  · let y : Cell L := if a then -step true else step true
    have hy : ‖wave p y - 1‖ ≤ B := by
      cases a with
      | false => exact hp true
      | true =>
        change ‖wave p (-step true) - 1‖ ≤ B
        rw [wave_neg_right,← star_one (R:=ℂ),←star_sub,norm_star]
        exact hp true
    change ‖wave p (step false + y) - 1‖ ≤ _
    rw [wave_add_r,show wave p (step false) * wave p y - 1 =
      wave p (step false) * (wave p y-1) + (wave p (step false)-1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,wave_norm,one_mul]
    linarith only [hp false,hy]

def cap := 5 * (16 * Real.pi + 2)^2

theorem cap_nonneg : 0 ≤ cap := by unfold cap; positivity

theorem symbol_lip {p : Cell L} (hg : 0 ≤ γ) (hg' : γ * L ≤ 2*r)
    (hp : ∀ b : Bool, ∃ t : ℤ, (if b then p.2 else p.1) = (t:ZMod L) ∧ |t| ≤ 2*(↑(2*r:ℕ):ℤ))
    (d : Option Dir) :
    ‖symbol γ p d‖ ≤ (16 * Real.pi + 2) * r / L := by
  have hl : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  cases d with
  | none =>
      rw [symbol,Complex.norm_real,Real.norm_of_nonneg hg,le_div_iff₀ hl]
      exact hg'.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos]) (by positivity))
  | some d =>
      rw [symbol]
      apply (disp_lip p _ (step_lip (r:=2*r) hp) d).trans
      push_cast
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hl.le
      linarith only [Nat.cast_nonneg r (α:=ℝ)]

theorem aug_bound {p : Cell L} {a : ℂ} (hr : 0 < r) (hg : 0 ≤ γ) (hg' : γ * L ≤ 2*r)
    (hp : ∀ b : Bool, ∃ t : ℤ, (if b then p.2 else p.1) = (t:ZMod L) ∧ |t| ≤ 2*(↑(2*r:ℕ):ℤ))
    (ha : ‖a‖ ≤ amp r) : sqL (augWave γ p a) ≤ cap / r := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hl : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  let B := amp r * ((16 * Real.pi + 2) * r / L)
  have he (e : Label L) : ‖augWave γ p a e‖ ≤ B := by
    simp only [augWave,norm_mul,wave_norm,one_mul]
    exact mul_le_mul ha (symbol_lip hg hg' hp e.2) (norm_nonneg _) ((norm_nonneg _).trans ha)
  apply le_trans (sum_le_sum (s:=univ)
    (fun e _ => pow_le_pow_left₀ (norm_nonneg _) (he e) 2))
  rw [sum_const,card_univ,nsmul_eq_mul]
  simp only [Label,Dir,Cell,Fintype.card_prod,Fintype.card_bool,Fintype.card_option,ZMod.card,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,B,mul_pow,amp_sq,cap]
  exact le_of_eq (by field_simp; ring)

#print axioms sq_aug
#print axioms aug_orth
#print axioms aug_bound
end Hubbard.Ward.Weak
