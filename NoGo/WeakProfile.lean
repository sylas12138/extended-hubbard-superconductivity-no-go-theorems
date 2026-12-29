module
public import NoGo.WeakCarrier

@[expose] public section

/-!
# Exact Fourier synthesis on x, y, (1,1), (1,−1)
-/

noncomputable section
namespace Hubbard.Ward.Weak
open Finset Torus
variable {L n r j u v : ℕ} [NeZero L]

def align (d : Dir) (t : ℝ) : ℝ := if d.1 then t else dx d

def endpoint (n : ℕ) (z : Cell L) (d : Dir) :=
  ((align d (ratio (angle L n / 2))) : ℂ) * ((cosine n z + cosine n (z + disp d)) / 2)

def probeEnd (L n : ℕ) [NeZero L] (e : Edge L) : ℂ := endpoint n e.1 e.2 / (L:ℂ)

theorem wave_neg_right (p z : Cell L) : wave p (-z) = star (wave p z) := by
  rw [←wave_neg]
  simp only [wave,Prod.fst_neg,Prod.snd_neg,mul_neg,neg_mul]

theorem char_sum (j : ℕ) :
    (∑ a : Bool, ZMod.stdAddChar (signed a j : ZMod L)) =
      2 * (Real.cos (angle L j) : ℂ) := by
  have hneg : angle L (-(j:ℤ)) = -angle L j := by simp [angle,neg_div]
  simp only [Fintype.sum_bool,signed,Bool.false_eq_true,ite_true,ite_false,
    char_cos_sin,hneg,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
  ring

theorem char_sum_star (j : ℕ) :
    (∑ a : Bool, star (ZMod.stdAddChar (signed a j : ZMod L))) =
      2 * (Real.cos (angle L j) : ℂ) := by
  rw [← star_sum,char_sum]
  simp only [star_mul,star_ofNat,Complex.star_def,Complex.conj_ofReal]
  exact mul_comm _ _

theorem pair_phase (r j : ℕ) (b h : Bool) (d : Dir) :
    (∑ a : Bool, (star (wave (pxy L r j b h a) (disp d)) -
      wave (pxy L r j b h a) (disp d)) / 2) =
    2 * ((if xsign b h then -Complex.I else Complex.I) * (Real.sin (angle L r):ℂ)) *
      ((align d (Real.cos (angle L (vert h r j)))):ℂ) := by
  rw [← oriented_sine (L:=L) r (xsign b h)]
  rcases d with ⟨_ | _,_ | _⟩
  all_goals simp only [← sum_div, sum_sub_distrib,disp,align,dx,Bool.false_eq_true,
    ite_true,ite_false,wave_add_r,wave_neg_right,step_char,pxy,star_mul,star_star,
    ← mul_sum,← sum_mul,char_sum,char_sum_star,sum_const,card_univ,Fintype.card_bool,
    nsmul_eq_mul,Nat.cast_ofNat,Complex.ofReal_one,Complex.ofReal_zero]
  all_goals ring

theorem interp (hp : 0 < r) (hr : 8*r ≤ L) (hn : n ≤ r) (hj : j ≤ r) (d : Dir) :
    scale L n r j false ^ 2 * align d (Real.cos (angle L (vert false r j))) -
    scale L n r j true ^ 2 * align d (Real.cos (angle L (vert true r j))) =
      align d (ratio (angle L n / 2)) / 8 := by
  rw [scale_sq hp hr hn hj,scale_sq hp hr hn hj]
  rcases d with ⟨_ | _,a⟩ <;>
    simp only [vert,align,Bool.false_eq_true,ite_true,ite_false]
  · ring
  · linarith only [(adj_spec hp hr hn hj).2.2]

def localWave (r : Shell u v) (b h : Bool) (j : Fin r.val) (a : Bool) :
    Index u v := (⟨r,b,h,j⟩,a)

theorem one_band (n : ℕ) (r : Shell u v) (b h : Bool) (j : Fin r.val) (z : Cell L) (d : Dir) :
    (∑ a : Bool, (square L).wedge (mode n (localWave r b h j a))
      (star (mode n (localWave r b h j a))) (z,d)) =
    ((scale L n r.val (j.val+1) h ^ 2 * amp r.val ^ 2 : ℝ):ℂ) *
      envelope n b z * envelope n b (z+disp d) *
      (2 * ((if xsign b h then -Complex.I else Complex.I) *
        (Real.sin (angle L r.val):ℂ)) *
        (align d (Real.cos (angle L (vert h r.val (j.val+1)))):ℂ)) := by
  simp only [mode_wedge,localWave,mult,carrier,rad,← mul_sum,pair_phase]

theorem two_bands (hu : 1 ≤ u) (hv : 8*v ≤ L) (hn : n ≤ u)
    (r : Shell u v) (b : Bool) (j : Fin r.val) (z : Cell L) (d : Dir) :
    (∑ h : Bool, ∑ a : Bool, (square L).wedge (mode n (localWave r b h j a))
      (star (mode n (localWave r b h j a))) (z,d)) =
    ((amp r.val ^ 2 : ℝ):ℂ) *
      envelope n b z * envelope n b (z+disp d) *
      (2 * ((if b then -Complex.I else Complex.I) * (Real.sin (angle L r.val):ℂ)) *
        ((align d (ratio (angle L n / 2)) / 8:ℝ):ℂ)) := by
  have hr := mem_Icc.mp r.property
  have hi := interp (hu.trans hr.1) ((Nat.mul_le_mul_left _ hr.2).trans hv)
    (hn.trans hr.1) j.isLt d
  simp_rw [one_band,← hi]
  cases b <;> simp only [Fintype.sum_bool,xsign,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,ite_false,ite_true] <;> push_cast <;> ring

theorem shell_profile (hu : 1 ≤ u) (hv : 8*v ≤ L) (hn : n ≤ u)
    (r : Shell u v) (z : Cell L) (d : Dir) :
    (∑ c : Bool × Bool × Fin r.val, ∑ a : Bool,
      (square L).wedge (mode n ((⟨r,c⟩ : Wave u v),a))
      (star (mode n ((⟨r,c⟩ : Wave u v),a))) (z,d)) =
      -Complex.I * (shellAmp L r.val:ℂ) * endpoint n z d / 8 := by
  let f := fun (b h : Bool) (j : Fin r.val) (a : Bool) =>
    (square L).wedge (mode n (localWave r b h j a))
      (star (mode n (localWave r b h j a))) (z,d)
  have he (b : Bool) : (∑ h : Bool, ∑ j : Fin r.val, ∑ a : Bool, f b h j a) =
      ∑ j : Fin r.val, ∑ h : Bool, ∑ a : Bool, f b h j a := sum_comm
  simp only [Fintype.sum_prod_type]
  change (∑ b : Bool, ∑ h : Bool, ∑ j : Fin r.val, ∑ a : Bool, f b h j a) = _
  simp_rw [he]
  unfold f
  simp_rw [two_bands hu hv hn]
  simp only [Fintype.sum_bool,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,envelope,Bool.false_eq_true,ite_false,ite_true,shellAmp,endpoint]
  push_cast
  ring

theorem exact_endpoints (hu : 1 ≤ u) (hv : 8*v ≤ L) (hn : n ≤ u) :
    (square L).profile (mode (u:=u) (v:=v) n) =
      (-Complex.I * ((weight L u v / 8 : ℝ):ℂ)) • probeEnd L n := by
  funext ⟨z,d⟩
  rw [Links.profile,Finset.sum_apply,Fintype.sum_prod_type,Fintype.sum_sigma,
    Pi.smul_apply,smul_eq_mul]
  simp_rw [shell_profile hu hv hn]
  rw [← sum_div,← sum_mul,← mul_sum,probeEnd,weight,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,← sum_attach (Icc u v)]
  have hl : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  change -Complex.I * (∑ r : Shell u v, (shellAmp L r.val:ℂ)) * endpoint n z d / 8 =
    -Complex.I * (((L:ℂ) * (∑ r : Shell u v, (shellAmp L r.val:ℂ))) / ((8:ℝ):ℂ)) *
      (endpoint n z d / (L:ℂ))
  push_cast
  field_simp

#print axioms interp
#print axioms pair_phase
#print axioms exact_endpoints
end Hubbard.Ward.Weak
