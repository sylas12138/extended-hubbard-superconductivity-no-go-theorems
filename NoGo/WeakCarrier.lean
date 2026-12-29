module
public import NoGo.WeakInterpolation

@[expose] public section

/-!
# Square lattice with both diagonals and injective paired carriers

Directions are ordered as x, y, (1,1), (1,-1). A wave label records
its radius, envelope sign, low/high frequency choice, index j−1 and
the sign of its vertical frequency.
-/

noncomputable section
namespace Hubbard.Ward.Weak
open Finset Torus
variable {L n r j u v : ℕ} [NeZero L]

abbrev Dir := Bool × Bool
abbrev Edge (L : ℕ) := Cell L × Dir
abbrev Label (L : ℕ) := Cell L × Option Dir
abbrev Index (u v : ℕ) := Wave u v × Bool

def dx (d : Dir) : ℝ := if d.1 then 1 else if d.2 then 0 else 1
def dy (d : Dir) : ℤ := if d.1 then (if d.2 then -1 else 1) else (if d.2 then 1 else 0)

def disp (d : Dir) : Cell L :=
  if d.1 then step false + (if d.2 then -step true else step true) else step d.2

def square (L : ℕ) : Links (Cell L) (Edge L) :=
  ⟨fun z => z.1, fun z => z.1 + disp z.2⟩

def vert (h : Bool) (r j : ℕ) := if h then j+r else j
def xsign (b h : Bool) := if h then !b else b

def pxy (L r j : ℕ) (b h a : Bool) : Cell L :=
  ((signed (xsign b h) r : ZMod L), (signed a (vert h r j) : ZMod L))

def carrier (L : ℕ) (i : Index u v) : Cell L :=
  pxy L (rad i.1) (i.1.2.2.2.val + 1) i.1.2.1 i.1.2.2.1 i.2

def mult (L n : ℕ) (i : Index u v) :=
  scale L n (rad i.1) (i.1.2.2.2.val + 1) i.1.2.2.1

def mode (n : ℕ) (i : Index u v) (z : Cell L) : ℂ :=
  ((mult L n i * amp (rad i.1) : ℝ) : ℂ) * envelope n i.1.2.1 z * wave (carrier L i) z

omit [NeZero L] in
theorem quarter_inj {b d : Bool} {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrL : 4*r ≤ L) (hsL : 4*s ≤ L)
    (h : (signed b r : ZMod L) = (signed d s : ZMod L)) :
    b = d ∧ r = s := by
  have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  have hsmall : (signed d s - signed b r).natAbs < (L:ℤ).natAbs := by
    cases b <;> cases d <;> simp only [signed, Bool.false_eq_true, ite_false,ite_true] <;> omega
  have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv hsmall
  cases b <;> cases d <;> simp [signed] at he ⊢ <;> omega

theorem vert_range (h : Bool) (hj : 1 ≤ j) (hr : j ≤ r) :
    1 ≤ vert h r j ∧ vert h r j ≤ 2*r := by
  cases h <;> simp only [vert,Bool.false_eq_true,ite_true,ite_false] <;> omega

theorem vert_inj {h g : Bool} {j k : Fin r}
    (he : vert h r (j.val+1) = vert g r (k.val+1)) : h = g ∧ j = k := by
  cases h <;> cases g <;> simp [vert, Fin.ext_iff] at he ⊢ <;> omega

omit [NeZero L] in
theorem carrier_inj (hu : 1 ≤ u) (hv : 8*v ≤ L) :
    Function.Injective (carrier (u:=u) (v:=v) L) := by
  rintro ⟨⟨r,b,h,i⟩,a⟩ ⟨⟨s,c,g,j⟩,e⟩ he
  have hr := mem_Icc.mp r.property
  have hs := mem_Icc.mp s.property
  have hrL : 8*r.val ≤ L := by omega
  have hsL : 8*s.val ≤ L := by omega
  have hex : (signed (xsign b h) r.val : ZMod L) =
      (signed (xsign c g) s.val : ZMod L) := congrArg Prod.fst he
  obtain ⟨hbc,hval⟩ := signed_inj (hu.trans hr.1) (hu.trans hs.1) hrL hsL hex
  have hrs : r = s := Subtype.ext hval
  subst s
  have hey : (signed a (vert h r.val (i.val+1)) : ZMod L) =
      (signed e (vert g r.val (j.val+1)) : ZMod L) := congrArg Prod.snd he
  have hi := vert_range h (Nat.succ_pos _) i.isLt
  have hj := vert_range g (Nat.succ_pos _) j.isLt
  obtain ⟨rfl,hh⟩ := quarter_inj hi.1 hj.1 (by omega) (by omega) hey
  obtain ⟨rfl,rfl⟩ := vert_inj hh
  have : b = c := by cases h <;> simpa [xsign] using hbc
  subst b
  rfl

theorem mult_bound (hu : 1 ≤ u) (hv : 8*v ≤ L) (hn : n ≤ u) (i : Index u v) :
    ‖(mult L n i : ℂ)‖ ≤ 1 :=
  scale_bound (hu.trans (rad_lo i.1)) ((Nat.mul_le_mul_left _ (rad_hi i.1)).trans hv)
    (hn.trans (rad_lo i.1)) i.1.2.2.2.isLt _

theorem mode_bound (hu : 1 ≤ u) (hv : 8*v ≤ L) (hn : n ≤ u) (i : Index u v) :
    Capped (mode (L:=L) n i) (amp (rad i.1)) := by
  intro z
  have ha : 0 ≤ amp (rad i.1) := Real.sqrt_nonneg _
  rw [mode,Complex.ofReal_mul,norm_mul,norm_mul,norm_mul,wave_norm,mul_one,
    Complex.norm_real (amp _),Real.norm_of_nonneg ha]
  apply le_trans (mul_le_of_le_one_right (by positivity) (envelope_bound _ _ _))
  exact mul_le_of_le_one_left ha (mult_bound hu hv hn i)

theorem mode_wedge (n : ℕ) (i : Index u v) (z : Cell L) (d : Dir) :
    (square L).wedge (mode n i) (star (mode n i)) (z,d) =
      ((mult L n i ^ 2 * amp (rad i.1) ^ 2 : ℝ):ℂ) *
      envelope n i.1.2.1 z * envelope n i.1.2.1 (z+disp d) *
      ((star (wave (carrier L i) (disp d)) - wave (carrier L i) (disp d)) / 2) := by
  have hw : wave (carrier L i) z * star (wave (carrier L i) z) = 1 := by
    rw [← sqNormC,wave_norm]
    norm_num
  simp only [square,Links.wedge,Pi.star_apply,mode,wave_add_r,star_mul,envelope_real]
  have hs (t : ℝ) : star (t:ℂ) = t := by simp
  rw [hs]
  conv_rhs => rw [← one_mul (_ * _ * _ * _), ← hw]
  push_cast
  ring

#print axioms carrier_inj
#print axioms mode_bound
#print axioms mode_wedge

end Hubbard.Ward.Weak
