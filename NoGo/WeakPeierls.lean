module
public import NoGo.WeakProfile
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# Exact physical Peierls line integral on every edge

The phase along a link is integrated with the short displacement before
the endpoint is reduced modulo the torus. The Fourier identity therefore
also holds across the seam.
-/

noncomputable section
namespace Hubbard.Ward.Weak
open Torus Finset Real
variable {L n u v : ℕ} [NeZero L]

def lineInt (w k : ℝ) := ∫ s in (0:ℝ)..1, Real.cos (w+k*s)

theorem lineInt_zero (w : ℝ) : lineInt w 0 = Real.cos w := by
  simp [lineInt]

theorem lineInt_bound (w k : ℝ) : |lineInt w k| ≤ 1 := by
  rw [lineInt,← Real.norm_eq_abs]
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1) ?_)
  · norm_num
  · intro x _
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _

theorem lineInt_formula (w k : ℝ) (hk : k ≠ 0) :
    lineInt w k = (Real.sin (w+k) - Real.sin w) / k := by
  have hd (s : ℝ) :
      HasDerivAt (fun x => Real.sin (w+k*x) / k) (Real.cos (w+k*s)) s := by
    have h := (((hasDerivAt_id' s).const_mul k).const_add w).sin.div_const k
    simpa only [mul_one,mul_div_cancel_right₀ _ hk] using h
  have hc : Continuous (fun x => Real.cos (w+k*x)) := by fun_prop
  rw [lineInt, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _),mul_one,mul_zero,add_zero,sub_div]

theorem lineInt_avg (w k : ℝ) (hk : |k/2| ≤ π/8) :
    lineInt w k = ratio (k/2) * ((Real.cos w + Real.cos (w+k))/2) := by
  by_cases h : k = 0
  · subst k
    rw [lineInt_zero]
    norm_num [ratio]
  have h2 : k/2 ≠ 0 := div_ne_zero h (by norm_num)
  have hc : Real.cos (k/2) ≠ 0 := by
    apply (Real.cos_pos_of_mem_Ioo _).ne'
    obtain ⟨hl,hu⟩ := abs_le.mp hk
    constructor <;> linarith [Real.pi_pos]
  rw [lineInt_formula w k h,ratio,ite_eq_right h2,Real.tan_eq_sin_div_cos,
    Real.sin_sub_sin,Real.cos_add_cos,show (w+k-w)/2 = k/2 by ring,
    show (w-(w+k))/2 = -(k/2) by ring,Real.cos_neg,
    show (w+k+w)/2 = (w+(w+k))/2 by ring]
  field_simp

theorem ratio_neg (x : ℝ) : ratio (-x) = ratio x := by
  by_cases h : x = 0
  · subst x
    rw [neg_zero]
  simp only [ratio,neg_eq_zero,h,ite_false,Real.tan_neg,neg_div_neg_eq]

omit [NeZero L] in
theorem disp_y (d : Dir) : (disp (L:=L) d).2 = (dy d : ZMod L) := by
  rcases d with ⟨_ | _,_ | _⟩ <;> simp [disp,dy,step]

theorem cosine_shift (n : ℕ) (z : Cell L) (d : Dir) :
    cosine n (z+disp d) =
    (Real.cos (angle L n * z.2.val + angle L n * (dy d:ℝ)):ℂ) := by
  have hc : (n : ZMod L) * (z + disp d).2 =
      (((n:ℤ) * ((z.2.val:ℤ) + dy d) : ℤ) : ZMod L) := by simp [disp_y]
  have ha : angle L ((n:ℤ) * ((z.2.val:ℤ) + dy d)) =
      angle L n * z.2.val + angle L n * (dy d:ℝ) := by
    unfold angle
    push_cast
    ring
  simp only [cosine,wave,zero_mul,zero_add,hc,char_cos_sin,ha,star_add,star_mul,
    Complex.star_def,Complex.conj_ofReal,Complex.conj_I]
  ring

theorem physical_avg (w k : ℝ) (hk0 : 0 ≤ k) (hk : k/2 ≤ π/8) (d : Dir) :
    dx d * lineInt w (k*dy d) =
      align d (ratio (k/2)) * ((Real.cos w + Real.cos (w+k*dy d)) / 2) := by
  have hb : |k / 2| ≤ π / 8 := by rwa [abs_of_nonneg (by positivity)]
  have hb' : |-k/2| ≤ π / 8 := by rw [neg_div,abs_neg]; exact hb
  rcases d with ⟨_ | _,_ | _⟩
  all_goals simp only [align,dx,dy,Bool.false_eq_true,ite_false,ite_true,
    Int.cast_zero,Int.cast_one,Int.cast_neg,mul_zero,mul_one,mul_neg,zero_mul,one_mul,
    add_zero,lineInt_zero,lineInt_avg w k hb,lineInt_avg w (-k) hb',neg_div,ratio_neg]
  ring

def peierls (L n : ℕ) [NeZero L] (e : Edge L) : ℝ :=
  dx e.2 * lineInt (angle L n * e.1.2.val) (angle L n * dy e.2) / L

def probe (L n : ℕ) [NeZero L] (e : Edge L) : ℂ := peierls L n e

theorem probe_eq (hn : 8*n ≤ L) : probe L n = probeEnd L n := by
  funext ⟨z,d⟩
  simp only [probe,peierls,physical_avg _ _ (angle_nn L n) (angle_small hn),
    probeEnd,endpoint,cosine_eq n z,cosine_shift n z d,
    Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_natCast,
    Complex.ofReal_ofNat]

theorem probe_sq (n : ℕ) : sqL (probe L n) ≤ 4 := by
  have hl : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  have h (e : Edge L) : ‖probe L n e‖ ≤ 1 / L := by
    have hd : |dx e.2| ≤ 1 := by unfold dx; split_ifs <;> norm_num
    rw [probe,Complex.norm_real,Real.norm_eq_abs,peierls,abs_div,abs_of_pos hl,abs_mul]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul hd (lineInt_bound _ _) (abs_nonneg _) zero_le_one).trans (by norm_num)) hl.le
  apply le_trans (sum_le_sum (s:=univ)
    (fun z _ => pow_le_pow_left₀ (norm_nonneg _) (h z) 2))
  rw [sum_const,card_univ,nsmul_eq_mul]
  simp only [Edge,Dir,Cell,Fintype.card_prod,Fintype.card_bool,ZMod.card,
    Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by field_simp; ring)

theorem exact_profile (hu : 1 ≤ u) (hv : 8*v ≤ L) (hn : n ≤ u) (huv : u ≤ v) :
    (square L).profile (mode (u:=u) (v:=v) n) =
      (-Complex.I * ((weight L u v / 8 : ℝ):ℂ)) • probe L n := by
  rw [probe_eq (by omega : 8*n ≤ L), exact_endpoints hu hv hn]

#print axioms lineInt_avg
#print axioms probe_sq
#print axioms exact_profile
end Hubbard.Ward.Weak
