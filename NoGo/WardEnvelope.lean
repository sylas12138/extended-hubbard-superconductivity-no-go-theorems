module

public import NoGo.WardTorus

@[expose] public section

/-!
# Envelope modes, the cosine profile and uniform sideband estimates
-/

noncomputable section
namespace Hubbard.Ward.Torus
open Finset

variable {L u v : ℕ} [NeZero L]

def signed (b : Bool) (r : ℕ) : ℤ := if b then r else -(r:ℤ)

theorem signed_abs (b : Bool) (r : ℕ) : |signed b r| = (r:ℤ) := by
  cases b <;> simp [signed]

omit [NeZero L] in
theorem signed_inj {b d : Bool} {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrL : 8*r ≤ L) (hsL : 8*s ≤ L)
    (h : (signed b r : ZMod L) = (signed d s : ZMod L)) :
    b = d ∧ r = s := by
  have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  have hsmall : (signed d s - signed b r).natAbs < (L:ℤ).natAbs := by
    cases b <;> cases d <;> simp only [signed, Bool.false_eq_true, ite_false,ite_true] <;> omega
  have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv hsmall
  cases b <;> cases d <;> simp [signed] at he ⊢ <;> omega

def freq (L : ℕ) (i : Wave u v) : Cell L :=
  ((signed i.2.1 (rad i) : ZMod L), (signed i.2.2.1 (i.2.2.2.val+1) : ZMod L))

omit [NeZero L] in
theorem freq_inj (hu : 1 ≤ u) (hv : 8*v ≤ L) : Function.Injective (freq (u:=u) (v:=v) L) := by
  rintro ⟨r,b,d,i⟩ ⟨s,c,e,j⟩ h
  have hr := mem_Icc.mp r.property
  have hs := mem_Icc.mp s.property
  have hrL : 8*r.val ≤ L := by omega
  have hsL : 8*s.val ≤ L := by omega
  have he : (signed b r.val : ZMod L) = (signed c s.val : ZMod L) := congrArg Prod.fst h
  obtain ⟨rfl,hval⟩ := signed_inj (hu.trans hr.1) (hu.trans hs.1) hrL hsL he
  have hrs : r = s := Subtype.ext hval
  subst s
  have he' : (signed d (i.val+1) : ZMod L) = (signed e (j.val+1) : ZMod L) := congrArg Prod.snd h
  obtain ⟨rfl,hij⟩ := signed_inj (Nat.succ_pos _) (Nat.succ_pos _) (by omega) (by omega) he'
  have : i = j := Fin.ext (Nat.succ.inj hij)
  subst j
  rfl

abbrev Side := Option Bool

def offset (L n : ℕ) : Side → Cell L
  | none => 0
  | some b => (0,(signed b n : ZMod L))

def sideFreq (L n : ℕ) (k : Side) (i : Wave u v) := freq L i + offset L n k

omit [NeZero L] in
theorem sideFreq_bound (n : ℕ) (hn : n ≤ u) (k : Side) (i : Wave u v)
    (b : Bool) : ∃ t : ℤ,
      (if b then (sideFreq L n k i).2 else (sideFreq L n k i).1) = (t:ZMod L) ∧
      |t| ≤ 2 * rad i := by
  have hny : n ≤ rad i := hn.trans (rad_lo i)
  have hiy : i.2.2.2.val < rad i := i.2.2.2.isLt
  cases b
  · refine ⟨signed i.2.1 (rad i), ?_, ?_⟩
    · cases k <;> simp [sideFreq,offset,freq]
    · rw [signed_abs]; omega
  · cases k with
    | none =>
      refine ⟨signed i.2.2.1 (i.2.2.2.val+1), by simp [sideFreq,offset,freq], ?_⟩
      rw [signed_abs]
      omega
    | some s =>
      refine ⟨signed i.2.2.1 (i.2.2.2.val+1) + signed s n,
        by simp [sideFreq,offset,freq], ?_⟩
      apply (abs_add_le _ _).trans
      rw [signed_abs,signed_abs]
      omega

def sideCoeff (i : Wave u v) (k : Side) : ℂ :=
  (amp (rad i) : ℂ) * (match k with
    | none => (1:ℂ) / 2
    | some _ => if i.2.1 then (1:ℂ) / 4 else -((1:ℂ) / 4))

theorem sideCoeff_bound (i : Wave u v) (k : Side) :
    ‖sideCoeff i k‖ ≤ amp (rad i) := by
  have ha : 0 ≤ amp (rad i) := Real.sqrt_nonneg _
  unfold sideCoeff
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ha]
  apply mul_le_of_le_one_right ha
  cases k with
  | none => norm_num
  | some b => cases i.2.1 <;> norm_num

/-- Real cosine profile as a pair of conjugate characters. -/
def cosine (n : ℕ) (z : Cell L) : ℂ :=
  (wave ((0:ZMod L),n) z + star (wave ((0:ZMod L),n) z)) / 2

theorem cosine_real (n : ℕ) (z : Cell L) : star (cosine n z) = cosine n z := by
  simp [cosine, add_comm]

theorem cosine_bound (n : ℕ) (z : Cell L) : ‖cosine n z‖ ≤ 1 := by
  rw [cosine,norm_div,Complex.norm_two]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  apply (norm_add_le _ _).trans
  rw [norm_star,wave_norm]
  norm_num

def envelope (n : ℕ) (b : Bool) (z : Cell L) : ℂ :=
  if b then (1 + cosine n z) / 2 else (1 - cosine n z) / 2

def test (n : ℕ) (i : Wave u v) (z : Cell L) : ℂ :=
  (amp (rad i) : ℂ) * envelope n i.2.1 z * wave (freq L i) z

theorem char_cos_sin (k : ℤ) :
    ZMod.stdAddChar (k : ZMod L) =
    (Real.cos (angle L k) : ℂ) + (Real.sin (angle L k) : ℂ) * Complex.I := by
  rw [char_exp, mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

theorem cosine_eq (n : ℕ) (z : Cell L) :
    cosine n z = (Real.cos (angle L n * z.2.val) : ℂ) := by
  have hc : (n : ZMod L) * z.2 = (((n:ℤ) * z.2.val : ℤ) : ZMod L) := by
    simp
  have hθ : angle L ((n:ℤ) * z.2.val) = angle L n * z.2.val := by
    simp only [angle,Int.cast_mul,Int.cast_natCast]
    ring
  simp only [cosine,wave,zero_mul,zero_add,hc,char_cos_sin,hθ,
    star_add,star_mul,Complex.star_def,Complex.conj_ofReal,Complex.conj_I]
  ring

theorem envelope_real (n : ℕ) (b : Bool) (z : Cell L) :
    star (envelope n b z) = envelope n b z := by
  cases b <;> simp only [envelope, Bool.false_eq_true, ite_false,ite_true,
    star_div₀,star_add,star_sub,cosine_real,star_one,star_ofNat]

theorem envelope_bound (n : ℕ) (b : Bool) (z : Cell L) :
    ‖envelope n b z‖ ≤ 1 := by
  cases b
  · simp only [envelope, Bool.false_eq_true, ite_false,norm_div,Complex.norm_two]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith only [cosine_bound n z])
  · simp only [envelope,ite_true,norm_div,Complex.norm_two]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    exact (norm_add_le _ _).trans (by rw [norm_one]; linarith only [cosine_bound n z])

theorem test_bound (n : ℕ) (i : Wave u v) : Capped (test (L:=L) n i) (amp (rad i)) := by
  intro z
  have ha : 0 ≤ amp (rad i) := Real.sqrt_nonneg _
  rw [test,norm_mul,norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg ha]
  exact mul_le_of_le_one_right ha (envelope_bound _ _ _)

theorem test_expand (n : ℕ) (i : Wave u v) (z : Cell L) :
    test n i z = ∑ k : Side, sideCoeff i k * wave (sideFreq L n k i) z := by
  have hw0 : wave (offset L n none) z = 1 := by simp [offset,wave]
  have hw1 : wave (offset L n (some true)) z = wave ((0:ZMod L),n) z := by
    simp [offset,signed]
  have hw2 : wave (offset L n (some false)) z = star (wave ((0:ZMod L),n) z) := by
    rw [← wave_neg]
    simp [offset,signed]
  simp only [Side, Fintype.sum_option,Fintype.sum_bool,sideFreq,wave_add_l,hw0,hw1,hw2]
  unfold test envelope sideCoeff cosine
  cases i.2.1 <;> simp only [Bool.false_eq_true, ite_false,ite_true] <;> ring

theorem grad_expand (n : ℕ) (i : Wave u v) :
    (G L).d (test n i) = fun e =>
      ∑ k : Side, grad (sideFreq L n k i) (sideCoeff i k) e := by
  funext e
  simp only [← grad_eq, Links.d,test_expand,Finset.sum_sub_distrib]

theorem side_orth (hu : 1 ≤ u) (hv : 8*v ≤ L) (n : ℕ) (k : Side) :
    Orth (fun i : Wave u v => grad (sideFreq L n k i) (sideCoeff i k)) := by
  refine grad_orth _ _ (fun i j h => freq_inj hu hv ?_)
  exact add_right_cancel h

theorem side_grad (hu : 1 ≤ u) (n : ℕ) (hn : n ≤ u) (k : Side) (i : Wave u v) :
    sqL (grad (sideFreq L n k i) (sideCoeff i k)) ≤ gradCap / rad i :=
  grad_bound (hu.trans (rad_lo i)) (sideFreq_bound n hn k i) (sideCoeff_bound i k)

theorem profile_hs (hu : 1 ≤ u) (hv : 8*v ≤ L) (n : ℕ) (hn : n ≤ u) :
    hs (fun i : Wave u v => (G L).d (test n i)) ≤
      324 * gradCap^2 * harmonicBand u v := by
  simp_rw [grad_expand]
  have h := sideband_hs (v:=fun k i => grad (sideFreq L n k i) (sideCoeff i k))
    (side_orth hu hv n) (side_grad hu n hn)
  have he : (∑ i : Wave u v, (gradCap / rad i)^2) = gradCap^2 * (4 * harmonicBand u v) := by
    rw [← wave_sq hu,Finset.mul_sum]
    exact sum_congr rfl fun i _ => by rw [div_pow,← mul_div_assoc,mul_one]
  apply h.trans
  rw [he]
  norm_num [Side]
  exact le_of_eq (by ring)

theorem profile_cost (hu : 1 ≤ u) (n : ℕ) (hn : n ≤ u) :
    (G L).pairCost (test (u:=u) (v:=v) n) (fun i => amp (rad i)) ≤
      288 * gradCap * harmonicBand u v := by
  have h (i : Wave u v) : sqL ((G L).d (test n i)) ≤ (9 * gradCap) / rad i := by
    rw [grad_expand]
    have hb := sideband_grad (v:=fun k => grad (sideFreq L n k i) (sideCoeff i k))
      (fun k => side_grad hu n hn k i)
    apply hb.trans
    norm_num [Side]
    exact le_of_eq (by ring)
  apply (cost_bound (G L) _ (mul_nonneg (by norm_num) gradCap_nonneg) hu h).trans
  exact le_of_eq (by ring)

#print axioms profile_hs
#print axioms profile_cost
end Hubbard.Ward.Torus
