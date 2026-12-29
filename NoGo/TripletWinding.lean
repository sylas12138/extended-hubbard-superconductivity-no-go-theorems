module
public import NoGo.Tensor
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
@[expose] public section

/-!
# PR 110 §4. Spin rotation for words containing both creations and annihilations

The holomorphic polynomial trick for pure words need not extend through a
dagger.  Instead extend the diagonal spin circle over the complex plane.
If the selected tensor component never vanished, it would admit a continuous
logarithm.  The lift of the diagonal loop then has both zero increment and
a nonzero increment fixed by the charge.
-/

noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset
open scoped ComplexConjugate

/-- A continuous complex-valued function with a nonzero weight on the
unit circle must vanish.  We use only uniqueness of the lift of the loop,
so no differentiability of the function is assumed. -/
theorem winding_zero (g : ℂ → ℂ) (hg : Continuous g) (w : ℂ) (hw : w ≠ 0)
    (hloop : ∀ t : ℝ, g (Complex.exp (t * Complex.I)) =
      Complex.exp (w * (t * Complex.I)) * g 1) :
    ∃ z, g z = 0 := by
  by_contra! hn
  let f : C(ℂ, ℂ) := ⟨g,hg⟩
  obtain ⟨F,⟨-,hF⟩,-⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    f (a₀ := 1) (Complex.exp_log (hn 1)) (fun a => hn a)
  have h (z : ℂ) : Complex.exp (F z) = g z := congrFun hF z
  have he : (fun t : ℝ => F (Complex.exp (t * Complex.I))) =
      (fun t : ℝ => w * (t * Complex.I) + F 1) := by
    apply Complex.isCoveringMap_exp.eq_of_comp_eq (a := (0 : ℝ))
    · fun_prop
    · fun_prop
    · funext t
      apply Subtype.ext
      change Complex.exp (F _) = Complex.exp (_ + F 1)
      rw [h, hloop, Complex.exp_add, h]
    · simp
  have hz := congrFun he (2 * Real.pi)
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I] at hz
  have hnπ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  exact mul_ne_zero hw hnπ (add_right_cancel (hz.symm.trans (zero_add _).symm))

/-- The equator is the diagonal spin subgroup. -/
def disk (z : ℂ) : Frame where
  a := 2 * z / ((1 + ‖z‖^2 : ℝ) : ℂ)
  b := (((1-‖z‖^2)/(1+‖z‖^2) : ℝ) : ℂ)
  norm := by
    have hp : 0 < 1 + ‖z‖^2 := by positivity
    rw [norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hp,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    field_simp
    ring

theorem disk_cont (i j : Spin) : Continuous (fun z => (disk z).entry i j) := by
  have h (z : ℂ) : 1 + ‖z‖^2 ≠ 0 := by positivity
  have h' (z : ℂ) : ((1 + ‖z‖^2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h z
  unfold Frame.entry disk
  split_ifs <;> fun_prop (disch := first | exact h _ | exact h' _)

variable {n : ℕ}

theorem turn_cont (v : Indices n → ℂ) (i : Indices n) :
    Continuous (fun z => turn (disk z) v i) := by
  unfold turn coeff component
  refine continuous_finsetSum _ (fun j _ => Continuous.mul ?_ continuous_const)
  exact continuous_finsetProd _ (fun l _ =>
    (disk_cont _ _).star.mul (disk_cont _ _))

/-- `true` selects a creation pair, `false` an annihilation pair. -/
def weight (c : Bool) : ℤ := if c then -1 else 1
def excess (c : Fin n → Bool) : ℤ := ∑ k, weight (c k)
def choice (e : Bool) : Index := if e then (0,1) else (1,0)
def chosen (c : Fin n → Bool) : Indices n := fun k => choice (c k)

theorem disk_eq (t : ℝ) :
    (disk (Complex.exp (t * Complex.I))).a = Complex.exp (t * Complex.I) ∧
    (disk (Complex.exp (t * Complex.I))).b = 0 := by
  simp only [disk, Complex.norm_exp_ofReal_mul_I]
  norm_num

theorem diag_component (e : Bool) (t : ℝ) (j : Index) :
    component (disk (Complex.exp (t * Complex.I))) (choice e) j =
      if choice e = j then Complex.exp (2 * (weight e : ℂ) * (t * Complex.I)) else 0 := by
  obtain ⟨ha,hb⟩ := disk_eq t
  rcases j with ⟨x,y⟩
  cases e <;> fin_cases x <;> fin_cases y <;>
    norm_num [component,Frame.entry,choice,ha,hb,weight,← Complex.exp_conj] <;>
    rw [← Complex.exp_add] <;> congr 1 <;> ring

theorem diag_coeff (c : Fin n → Bool) (t : ℝ) :
    coeff (disk (Complex.exp (t * Complex.I))) (chosen c) (chosen c) =
      Complex.exp (2 * (excess c : ℂ) * (t * Complex.I)) := by
  simp only [coeff, chosen, diag_component, ite_true, ← Complex.exp_sum, excess,
    Int.cast_sum, mul_sum, sum_mul]

theorem diag_turn (c : Fin n → Bool) (t : ℝ) (v : Indices n → ℂ) :
    turn (disk (Complex.exp (t * Complex.I))) v (chosen c) =
      Complex.exp (2 * (excess c : ℂ) * (t * Complex.I)) * v (chosen c) := by
  unfold turn
  rw [sum_eq_single (chosen c),diag_coeff]
  · intro j _ hn
    obtain ⟨k,hk⟩ := Function.ne_iff.mp (Ne.symm hn)
    unfold coeff
    rw [prod_eq_zero (mem_univ k) (by
      change component _ (choice (c k)) _ = 0
      rw [diag_component]; exact ite_eq_right hk), zero_mul]
  · simp

/-- Unlike `root_raw`, this works for arbitrary mixtures of the two
opposite weights, provided the *net* weight is nonzero. -/
theorem mixed_root (c : Fin n → Bool) (hc : excess c ≠ 0) (v : Indices n → ℂ) :
    ∃ S : Frame, turn S v (chosen c) = 0 := by
  have he : turn (disk 1) v (chosen c) = v (chosen c) := by
    simpa using diag_turn c 0 v
  obtain ⟨z,hz⟩ := winding_zero _ (turn_cont v (chosen c)) (2 * (excess c : ℂ))
    (mul_ne_zero (by norm_num) (by exact_mod_cast hc)) (fun t => by rw [he,diag_turn])
  exact ⟨disk z,hz⟩

#print axioms winding_zero
#print axioms mixed_root

end Hubbard.GraphPair.Reflect.Extended.Triplet
