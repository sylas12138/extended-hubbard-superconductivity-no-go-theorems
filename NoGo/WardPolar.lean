module

public import NoGo.WardGauge

@[expose] public section

/-!
# Real fourth variation, polarization, and complex test families

The only gauge transformations needed are for real-valued fields. The
polarization below first works over real functions and only afterwards
extends multilinearly over the complex numbers.
-/

noncomputable section
namespace Hubbard.Ward

variable {V E : Type}

abbrev Four (V : Type) :=
  (V → ℂ) →ₗ[ℂ] (V → ℂ) →ₗ[ℂ] (V → ℂ) →ₗ[ℂ] (V → ℂ) →ₗ[ℂ] ℂ

def RealField (f : V → ℂ) : Prop := star f = f

theorem RealField.plus {f g : V → ℂ} (hf : RealField f) (hg : RealField g) :
    RealField (f + g) := by
  unfold RealField at *
  rw [star_add,hf,hg]

def LinearTest (F : (V → ℂ) → ℂ) : Prop :=
  ∀ f g z, F (f + z • g) = F f + z * F g

theorem extend_real {F H : (V → ℂ) → ℂ}
    (hf : LinearTest F) (hh : LinearTest H) (he : ∀ f, RealField f → F f = H f) (f : V → ℂ) :
    F f = H f := by
  let u : V → ℂ := fun i => ((f i).re:ℂ)
  let v : V → ℂ := fun i => ((f i).im:ℂ)
  have hu : RealField u := by unfold RealField; funext; simp [u]
  have hv : RealField v := by unfold RealField; funext; simp [v]
  have h : f = u + Complex.I • v := by
    funext i
    simp only [u,v,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm Complex.I]
    exact (Complex.re_add_im _).symm
  rw [h,hf,hh,he u hu,he v hv]

namespace Links

variable (G : Links V E)
theorem wedge_add_left (f g h : V → ℂ) :
    G.wedge (f+g) h = G.wedge f h + G.wedge g h := by
  funext e
  simp only [wedge,Pi.add_apply]
  ring

theorem wedge_add_right (f g h : V → ℂ) :
    G.wedge f (g+h) = G.wedge f g + G.wedge f h := by
  funext e
  simp only [wedge,Pi.add_apply]
  ring

theorem wedge_smul_left (z : ℂ) (f g : V → ℂ) :
    G.wedge (z • f) g = z • G.wedge f g := by
  funext e
  simp only [wedge,Pi.smul_apply,smul_eq_mul]
  ring

theorem wedge_smul_right (z : ℂ) (f g : V → ℂ) :
    G.wedge f (z • g) = z • G.wedge f g := by
  funext e
  simp only [wedge,Pi.smul_apply,smul_eq_mul]
  ring

def target (R : Form E) (f g h k : V → ℂ) :=
  -R (G.wedge f g) (G.wedge h k) - R (G.wedge f k) (G.wedge h g)

theorem target_real (R : Form E) (f g h k : V → ℂ) :
    (G.target R f g h k).re = G.paired R f g h k := by
  simp [target,paired]

theorem target_lin1 (R : Form E) (g h k : V → ℂ) :
    LinearTest (fun f => G.target R f g h k) := by
  intro x y z
  simp only [target,wedge_add_left,wedge_smul_left,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul]
  ring

theorem target_lin2 (R : Form E) (f h k : V → ℂ) :
    LinearTest (fun g => G.target R f g h k) := by
  intro x y z
  simp only [target,wedge_add_right,wedge_smul_right,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul]
  ring

theorem target_lin3 (R : Form E) (f g k : V → ℂ) :
    LinearTest (fun h => G.target R f g h k) := by
  intro x y z
  simp only [target,wedge_add_left,wedge_smul_left,map_add,map_smul,smul_eq_mul]
  ring

theorem target_lin4 (R : Form E) (f g h : V → ℂ) :
    LinearTest (fun k => G.target R f g h k) := by
  intro x y z
  simp only [target,wedge_add_right,wedge_smul_right,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul]
  ring

/-- Consequences of symmetry of the finite-volume Hessian and the
fourth derivative, with the real homogeneous coefficient from the
one-parameter gauge path. -/
structure DiagonalWard (R : Form E) (T : Four V) : Prop where
  symm : ∀ x y, R x y = R y x
  swap13 : ∀ f g h k, T f g h k = T h g f k
  swap24 : ∀ f g h k, T f g h k = T f k h g
  diagonal : ∀ f g, RealField f → RealField g →
    T f g f g = -2 * R (G.wedge f g) (G.wedge f g)

variable {G} {R : Form E} {T : Four V}

theorem DiagonalWard.first (w : G.DiagonalWard R T) {f g h : V → ℂ}
    (hf : RealField f) (hg : RealField g) (hh : RealField h) :
    T f g h g = -2 * R (G.wedge f g) (G.wedge h g) := by
  have ha := w.diagonal (f+h) g (hf.plus hh) hg
  simp only [map_add,LinearMap.add_apply,wedge_add_left,
    w.diagonal f g hf hg,w.diagonal h g hh hg,w.swap13 h g f g,
    w.symm (G.wedge h g) (G.wedge f g)] at ha
  linear_combination ha / 2

theorem DiagonalWard.real (w : G.DiagonalWard R T) {f g h k : V → ℂ}
    (hf : RealField f) (hg : RealField g) (hh : RealField h) (hk : RealField k) :
    T f g h k = G.target R f g h k := by
  have ha := w.first hf (hg.plus hk) hh
  simp only [map_add,LinearMap.add_apply,wedge_add_right,
    w.first hf hg hh,w.first hf hk hh,w.swap24 f k h g] at ha
  unfold target
  linear_combination ha / 2

theorem DiagonalWard.complex (w : G.DiagonalWard R T) (f g h k : V → ℂ) :
    T f g h k = G.target R f g h k := by
  refine extend_real (F:=fun f => T f g h k) (by
    intro x y z
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul])
    (G.target_lin1 R g h k) ?_ f
  intro f hf
  refine extend_real (F:=fun g => T f g h k) (by
    intro x y z
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul])
    (G.target_lin2 R f h k) ?_ g
  intro g hg
  refine extend_real (F:=fun h => T f g h k) (by
    intro x y z
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul])
    (G.target_lin3 R f g k) ?_ h
  intro h hh
  refine extend_real (F:=fun k => T f g h k) (by
    intro x y z
    simp only [map_add,map_smul,smul_eq_mul])
    (G.target_lin4 R f g h) ?_ k
  intro k hk
  exact w.real hf hg hh hk

theorem DiagonalWard.pair (w : G.DiagonalWard R T) (f g h k : V → ℂ) :
    (T f g h k).re = G.paired R f g h k := by
  rw [w.complex,G.target_real]

#print axioms DiagonalWard.pair

end Links
end Hubbard.Ward
