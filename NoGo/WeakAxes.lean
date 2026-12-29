module
public import NoGo.WeakRotation
public import NoGo.WardPolar

@[expose] public section

/-!
# Explicit Pauli generators and the lattice wedge
-/

noncomputable section
namespace Hubbard.Ward.Geometry
open Matrix
open scoped Matrix.Norms.L2Operator

def ax : M₂ := !![0,-Complex.I/2;-Complex.I/2,0]
def ay : M₂ := !![0,-1/2;1/2,0]
def az : M₂ := !![-Complex.I/2,0;0,Complex.I/2]

theorem axes_comm : ax*ay - ay*ax = az := by
  ext i j
  simp only [Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [ax,ay,az] <;> ring

theorem axes_star : star ax = -ax ∧ star ay = -ay ∧ star az = -az := by
  refine ⟨?_,?_,?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ax,ay,az,Matrix.star_apply] <;> ring

theorem axes_q : Quaternionic ax ∧ Quaternionic ay ∧ Quaternionic az := by
  refine ⟨?_,?_,?_⟩
  all_goals
    unfold Quaternionic
    ext i j
    simp only [Matrix.mul_apply,Fin.sum_univ_two,bar_apply]
    fin_cases i <;> fin_cases j <;> simp [ax,ay,az,ιy] <;> ring

def plane (f g : ℝ) := f • ax + g • ay

theorem plane_star (f g : ℝ) : star (plane f g) = -plane f g := by
  simp only [plane,star_add,star_smul,star_trivial,axes_star.1,axes_star.2.1,smul_neg]
  abel

theorem plane_q (f g : ℝ) : Quaternionic (plane f g) :=
  (axes_q.1.smul f).add (axes_q.2.1.smul g)

theorem plane_comm (f g h k : ℝ) :
    halfComm (plane f g) (plane h k) = ((f*k-g*h)/2) • az := by
  rw [← axes_comm]
  simp only [halfComm,plane,add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
  module

variable {E V : Type} (G : Links V E)

def sourceAt (f g : V → ℂ) (v : V) := plane (f v).re (g v).re
def leftAxis (f g : V → ℂ) : Config E := fun e => sourceAt f g (G.tail e)
def rightAxis (f g : V → ℂ) : Config E := fun e => sourceAt f g (G.head e)
def charge (h : E → ℂ) : Config E := fun e => (h e).re • az

theorem charge_star (h : E → ℂ) : star (charge h) = -charge h := by
  funext e
  simp only [Pi.star_apply,Pi.neg_apply,charge,star_smul,star_trivial,axes_star.2.2,smul_neg]

theorem charge_q (h : E → ℂ) : QuaternionicL (charge h) :=
  fun _ => axes_q.2.2.smul _

theorem charge_neg (h : E → ℂ) : charge (-h) = -charge h := by
  funext e
  simp only [charge,Pi.neg_apply,Complex.neg_re,neg_smul]

theorem charge_add (h k : E → ℂ) : charge (h+k) = charge h + charge k := by
  funext e
  simp only [charge,Pi.add_apply,Complex.add_re,add_smul]

theorem charge_comm (h k : E → ℂ) : Commute (charge h) (charge k) := by
  change charge h * charge k = charge k * charge h
  funext e
  exact (((Commute.refl az).smul_left (h e).re).smul_right (k e).re).eq

theorem left_star (f g : V → ℂ) : star (leftAxis G f g) = -leftAxis G f g := by
  funext e
  exact plane_star _ _

theorem right_star (f g : V → ℂ) : star (rightAxis G f g) = -rightAxis G f g := by
  funext e
  exact plane_star _ _

theorem left_q (f g : V → ℂ) : QuaternionicL (leftAxis G f g) := fun _ => plane_q _ _
theorem right_q (f g : V → ℂ) : QuaternionicL (rightAxis G f g) := fun _ => plane_q _ _

theorem field_re {f : V → ℂ} (hf : RealField f) (v : V) : ((f v).re : ℂ) = f v := by
  have he : star (f v) = f v := congrFun hf v
  have hz : (f v).im = 0 := by
    have hi := congrArg Complex.im he
    rw [Complex.star_def,Complex.conj_im] at hi
    linarith
  exact Complex.ext rfl hz.symm

theorem real_wedge {f g : V → ℂ} (hf : RealField f) (hg : RealField g) :
    RealField (G.wedge f g) := by
  unfold RealField at *
  rw [← G.wedge_star,hf,hg]

variable [Fintype E]

theorem lattice_halfComm {f g : V → ℂ} (hf : RealField f) (hg : RealField g) :
    halfComm (leftAxis G f g) (rightAxis G f g) = charge (G.wedge f g) := by
  funext e
  change halfComm (plane (f (G.tail e)).re (g (G.tail e)).re)
    (plane (f (G.head e)).re (g (G.head e)).re) =
    (G.wedge f g e).re • az
  rw [plane_comm]
  congr 1
  apply Complex.ofReal_injective
  rw [field_re (real_wedge G hf hg)]
  simp only [Links.wedge,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_ofNat,field_re hf,field_re hg]

#print axioms lattice_halfComm
#print axioms charge_comm
end Hubbard.Ward.Geometry
