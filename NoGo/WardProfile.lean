module

public import NoGo.WardEnvelope

@[expose] public section

/-!
# Exact Ward profile for transverse and uniform probes

There is no approximate-gradient replacement here. The y-directed
component cancels identically. On the x-directed bonds the real cosine
comes from the difference of the squared envelopes.
-/

noncomputable section
namespace Hubbard.Ward.Torus
open Finset
variable {L u v : ℕ} [NeZero L]

def probe (L n : ℕ) [NeZero L] (z : Bond L) : ℂ :=
  if z.2 then 0 else cosine n z.1 / (L:ℂ)

def shellAmp (L r : ℕ) : ℝ :=
  2 * r * amp r ^ 2 * Real.sin (angle L r)

def weight (L u v : ℕ) : ℝ := (L:ℝ) * ∑ r ∈ Icc u v, shellAmp L r

theorem probe_eq (n : ℕ) (z : Cell L) :
    probe L n (z,false) = ((Real.cos (angle L n * z.2.val) / L : ℝ) : ℂ) ∧
    probe L n (z,true) = 0 := by
  simp only [probe,Bool.false_eq_true,ite_false,ite_true,cosine_eq,Complex.ofReal_div,
    Complex.ofReal_natCast, and_self]

theorem shift_x (n : ℕ) (b : Bool) (z : Cell L) :
    envelope n b (z + step false) = envelope n b z := by
  simp only [envelope,cosine_eq,Prod.snd_add,step,Bool.false_eq_true,ite_false,add_zero]

theorem oriented_sine (r : ℕ) (s : Bool) :
    let w := ZMod.stdAddChar (signed s r : ZMod L)
    (star w - w) / 2 =
      (if s then -Complex.I else Complex.I) * (Real.sin (angle L r):ℂ) := by
  have hneg : angle L (-(r:ℤ)) = -angle L r := by simp [angle,neg_div]
  cases s <;> simp only [char_cos_sin,signed,Bool.false_eq_true,ite_false,
    ite_true,hneg,Real.cos_neg,Real.sin_neg,star_add,star_mul,Complex.star_def,
    Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,map_neg] <;> ring

theorem wedge_eq (n : ℕ) (i : Wave u v) (z : Cell L) (b : Bool) :
    (G L).wedge (test n i) (star (test n i)) (z,b) =
      ((amp (rad i) ^ 2 : ℝ):ℂ) * envelope n i.2.1 z * envelope n i.2.1 (z+step b) *
        ((star (wave (freq L i) (step b)) - wave (freq L i) (step b)) / 2) := by
  have hw : wave (freq L i) z * star (wave (freq L i) z) = 1 := by
    rw [← sqNormC,wave_norm]; norm_num
  simp only [G,Links.wedge,Pi.star_apply,test,wave_add_r,star_mul,
    envelope_real,Complex.ofReal_pow]
  have hstar : star (amp (rad i):ℂ) = amp (rad i) := by simp
  rw [hstar]
  conv_rhs => rw [← one_mul (_ * _ * _ * _), ← hw]
  ring

theorem wedge_x (n : ℕ) (i : Wave u v) (z : Cell L) :
    (G L).wedge (test n i) (star (test n i)) (z,false) =
    ((amp (rad i) ^ 2 : ℝ):ℂ) * envelope n i.2.1 z * envelope n i.2.1 z *
      ((if i.2.1 then -Complex.I else Complex.I) * (Real.sin (angle L (rad i)):ℂ)) := by
  rw [wedge_eq,shift_x,step_char]
  exact congrArg (_ * ·) (oriented_sine (L:=L) (rad i) i.2.1)

theorem wedge_y (n : ℕ) (i : Wave u v) (z : Cell L) :
    (G L).wedge (test n i) (star (test n i)) (z,true) =
    ((amp (rad i) ^ 2 : ℝ):ℂ) * envelope n i.2.1 z * envelope n i.2.1 (z + step true) *
      ((if i.2.2.1 then -Complex.I else Complex.I) * (Real.sin (angle L (i.2.2.2.val+1:ℕ)):ℂ)) := by
  rw [wedge_eq,step_char]
  exact congrArg (_ * ·) (oriented_sine (L:=L) (i.2.2.2.val+1) i.2.2.1)

theorem shell_x (n : ℕ) (r : Shell u v) (z : Cell L) :
    (∑ b : Bool × Bool × Fin r.val,
      (G L).wedge (test n (⟨r,b⟩ : Wave u v)) (star (test n (⟨r,b⟩ : Wave u v))) (z,false)) =
    -Complex.I * (shellAmp L r.val:ℂ) * cosine n z := by
  simp only [wedge_x,rad,Fintype.sum_prod_type,Fintype.sum_bool,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,envelope,Bool.false_eq_true,ite_false,ite_true,shellAmp]
  push_cast
  ring

theorem shell_y (n : ℕ) (r : Shell u v) (z : Cell L) :
    (∑ b : Bool × Bool × Fin r.val,
      (G L).wedge (test n (⟨r,b⟩ : Wave u v)) (star (test n (⟨r,b⟩ : Wave u v))) (z,true)) = 0 := by
  simp only [wedge_y,rad,Fintype.sum_prod_type,Fintype.sum_bool,
    Bool.false_eq_true,ite_false,ite_true, ← Finset.sum_add_distrib]
  exact sum_eq_zero fun _ _ => by ring

theorem exact_profile (n : ℕ) :
    (G L).profile (test (u:=u) (v:=v) n) =
      (-Complex.I * (weight L u v:ℂ)) • probe L n := by
  funext ⟨z,b⟩
  rw [Links.profile,Finset.sum_apply,Fintype.sum_sigma,Pi.smul_apply,smul_eq_mul]
  cases b
  · simp_rw [shell_x]
    rw [← sum_mul,← mul_sum,probe,weight,Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.ofReal_sum, ← sum_attach (Icc u v)]
    change -Complex.I * (∑ r : Shell u v, (shellAmp L r.val:ℂ)) * cosine n z =
      -Complex.I * ((L:ℂ) * (∑ r : Shell u v, (shellAmp L r.val:ℂ))) *
      (cosine n z / (L:ℂ))
    have hl : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
    field_simp
  · simp_rw [shell_y]
    simp [probe]

theorem weight_lower (hu : 1 ≤ u) (hv : 8*v ≤ L) :
    8 * harmonicBand u v ≤ weight L u v := by
  have hl : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  rw [weight,harmonicBand,mul_sum,mul_sum]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hr0,hrv⟩ := mem_Icc.mp hr
  have hp : (0:ℝ) < r := by exact_mod_cast (show 0 < r from hu.trans hr0)
  have hs := sine_lower (L:=L) (r:=r) (by omega)
  rw [shellAmp,amp_sq]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs (by positivity)) hl.le)
  exact le_of_eq (by field_simp; ring)

#print axioms exact_profile
#print axioms weight_lower

end Hubbard.Ward.Torus
