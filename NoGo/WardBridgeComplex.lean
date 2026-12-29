module

public import NoGo.WardBridgeJet
public import NoGo.WardPolar
public import NoGo.WardRemainder
public import NoGo.ThermoJet

@[expose] public section

/-!
# Complex multilinear extension, mixed symmetry, and coupled-family contract

1. Proves `ℂ`-multilinearity of `(ker.eval a b c d).raw` and constructs
   `edgeFour : Four E` and `fieldFour : Four V`.
2. Extends the real mixed fourth-derivative symmetries (`swap13`, `swap24`)
   to all complex test fields via `extend_real`.
3. Lifts `WardSylvester.fourth_gibbs` from diagonal `H x = diag k` to
   arbitrary Hermitian `H x` via fixed unitary diagonalization `adjointBy`.
4. Connects `DiagonalWard` on `fieldFour` to `Kernels.lower`, producing
   both `FourthLower` (PR 104) and the general `Fields V E'` contract
   (also usable for augmented fields in PR 108).
-/

noncomputable section
namespace Hubbard.Ward

open scoped ContDiff Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Spectral TraceJet Matrix NormedSpace Finset

section Multilinear
variable {E : Type} [Fintype E]
variable {A : Type*} [CStarAlgebra A]

theorem W_add (a₁ a₂ : E → ℂ) (p : E → A) : W (a₁ + a₂) p = W a₁ p + W a₂ p := by
  simp only [W, Pi.add_apply, add_smul, sum_add_distrib]

theorem W_smul (z : ℂ) (a : E → ℂ) (p : E → A) : W (z • a) p = z • W a p := by
  simp only [W, Pi.smul_apply, smul_eq_mul, mul_smul, smul_sum]

theorem W2_add₁ (a₁ a₂ b : E → ℂ) (p : E → E → A) :
    W2 (a₁ + a₂) b p = W2 a₁ b p + W2 a₂ b p := W_add a₁ a₂ _

theorem W2_smul₁ (z : ℂ) (a b : E → ℂ) (p : E → E → A) :
    W2 (z • a) b p = z • W2 a b p := W_smul z a _

theorem W2_add₂ (a b₁ b₂ : E → ℂ) (p : E → E → A) :
    W2 a (b₁ + b₂) p = W2 a b₁ p + W2 a b₂ p := by
  simp only [W2, W, Pi.add_apply, add_smul, sum_add_distrib, smul_add]

theorem W2_smul₂ (z : ℂ) (a b : E → ℂ) (p : E → E → A) :
    W2 a (z • b) p = z • W2 a b p := by
  rw [W2, W2]
  simp only [W_smul]
  rw [W, W, Finset.smul_sum]
  exact sum_congr rfl fun _ _ => smul_comm _ _ _

theorem W3_add₁ (a₁ a₂ b c : E → ℂ) (p : E → E → E → A) :
    W3 (a₁ + a₂) b c p = W3 a₁ b c p + W3 a₂ b c p := W_add a₁ a₂ _

theorem W3_smul₁ (z : ℂ) (a b c : E → ℂ) (p : E → E → E → A) :
    W3 (z • a) b c p = z • W3 a b c p := W_smul z a _

theorem W3_add₂ (a b₁ b₂ c : E → ℂ) (p : E → E → E → A) :
    W3 a (b₁ + b₂) c p = W3 a b₁ c p + W3 a b₂ c p := by
  rw [W3, W3, W3]
  simp only [W2_add₁, W, smul_add, sum_add_distrib]

theorem W3_smul₂ (z : ℂ) (a b c : E → ℂ) (p : E → E → E → A) :
    W3 a (z • b) c p = z • W3 a b c p := by
  rw [W3, W3]
  simp only [W2_smul₁]
  rw [W, W, Finset.smul_sum]
  exact sum_congr rfl fun _ _ => smul_comm _ _ _

theorem W3_add₃ (a b c₁ c₂ : E → ℂ) (p : E → E → E → A) :
    W3 a b (c₁ + c₂) p = W3 a b c₁ p + W3 a b c₂ p := by
  rw [W3, W3, W3]
  simp only [W2_add₂, W, smul_add, sum_add_distrib]

theorem W3_smul₃ (z : ℂ) (a b c : E → ℂ) (p : E → E → E → A) :
    W3 a b (z • c) p = z • W3 a b c p := by
  rw [W3, W3]
  simp only [W2_smul₂]
  rw [W, W, Finset.smul_sum]
  exact sum_congr rfl fun _ _ => smul_comm _ _ _

theorem W4_add₁ (a₁ a₂ b c d : E → ℂ) (p : E → E → E → E → A) :
    W4 (a₁ + a₂) b c d p = W4 a₁ b c d p + W4 a₂ b c d p := W_add a₁ a₂ _

theorem W4_smul₁ (z : ℂ) (a b c d : E → ℂ) (p : E → E → E → E → A) :
    W4 (z • a) b c d p = z • W4 a b c d p := W_smul z a _

theorem W4_add₂ (a b₁ b₂ c d : E → ℂ) (p : E → E → E → E → A) :
    W4 a (b₁ + b₂) c d p = W4 a b₁ c d p + W4 a b₂ c d p := by
  rw [W4, W4, W4]
  simp only [W3_add₁, W, smul_add, sum_add_distrib]

theorem W4_smul₂ (z : ℂ) (a b c d : E → ℂ) (p : E → E → E → E → A) :
    W4 a (z • b) c d p = z • W4 a b c d p := by
  rw [W4, W4]
  simp only [W3_smul₁]
  rw [W, W, Finset.smul_sum]
  exact sum_congr rfl fun _ _ => smul_comm _ _ _

theorem W4_add₃ (a b c₁ c₂ d : E → ℂ) (p : E → E → E → E → A) :
    W4 a b (c₁ + c₂) d p = W4 a b c₁ d p + W4 a b c₂ d p := by
  rw [W4, W4, W4]
  simp only [W3_add₂, W, smul_add, sum_add_distrib]

theorem W4_smul₃ (z : ℂ) (a b c d : E → ℂ) (p : E → E → E → E → A) :
    W4 a b (z • c) d p = z • W4 a b c d p := by
  rw [W4, W4]
  simp only [W3_smul₂]
  rw [W, W, Finset.smul_sum]
  exact sum_congr rfl fun _ _ => smul_comm _ _ _

theorem W4_add₄ (a b c d₁ d₂ : E → ℂ) (p : E → E → E → E → A) :
    W4 a b c (d₁ + d₂) p = W4 a b c d₁ p + W4 a b c d₂ p := by
  rw [W4, W4, W4]
  simp only [W3_add₃, W, smul_add, sum_add_distrib]

theorem W4_smul₄ (z : ℂ) (a b c d : E → ℂ) (p : E → E → E → E → A) :
    W4 a b c (z • d) p = z • W4 a b c d p := by
  rw [W4, W4]
  simp only [W3_smul₃]
  rw [W, W, Finset.smul_sum]
  exact sum_congr rfl fun _ _ => smul_comm _ _ _

private theorem J_add_left (x₁ x₂ y : A) : J (x₁ + x₂) y = J x₁ y + J x₂ y := by
  simp only [J, add_mul, mul_add]; abel

private theorem J_add_right (x y₁ y₂ : A) : J x (y₁ + y₂) = J x y₁ + J x y₂ := by
  simp only [J, add_mul, mul_add]; abel

private theorem J_smul_left (z : ℂ) (x y : A) : J (z • x) y = z • J x y := by
  simp only [J, smul_mul_assoc, mul_smul_comm, smul_add]

private theorem J_smul_right (z : ℂ) (x y : A) : J x (z • y) = z • J x y := by
  simp only [J, smul_mul_assoc, mul_smul_comm, smul_add]

variable (ker : Kernels E A)

theorem eval_raw_add₁ (a₁ a₂ b c d : E → ℂ) :
    (ker.eval (a₁ + a₂) b c d).raw =
      (ker.eval a₁ b c d).raw + (ker.eval a₂ b c d).raw := by
  simp only [Kernels.eval, Jet4.raw, Jet4.m₁₂, Jet4.m₃, Jet4.m₄, Jet4.m₃₄', P2,
    W_add, W2_add₁, W3_add₁, W3_add₃, W4_add₁,
    J_add_right, smul_add]
  abel

theorem eval_raw_smul₁ (z : ℂ) (a b c d : E → ℂ) :
    (ker.eval (z • a) b c d).raw = z • (ker.eval a b c d).raw := by
  simp only [Kernels.eval, Jet4.raw, Jet4.m₁₂, Jet4.m₃, Jet4.m₄, Jet4.m₃₄', P2,
    W_smul, W2_smul₁, W3_smul₁, W3_smul₃, W4_smul₁,
    J_add_right, J_smul_right, smul_add, smul_comm _ z]

theorem eval_raw_add₂ (a b₁ b₂ c d : E → ℂ) :
    (ker.eval a (b₁ + b₂) c d).raw =
      (ker.eval a b₁ c d).raw + (ker.eval a b₂ c d).raw := by
  simp only [Kernels.eval, Jet4.raw, Jet4.m₁₂, Jet4.m₃, Jet4.m₄, Jet4.m₃₄', P2,
    W_add, W2_add₁, W2_add₂, W3_add₂, W3_add₃, W4_add₂,
    J_add_left, J_add_right, smul_add]
  abel

theorem eval_raw_smul₂ (z : ℂ) (a b c d : E → ℂ) :
    (ker.eval a (z • b) c d).raw = z • (ker.eval a b c d).raw := by
  simp only [Kernels.eval, Jet4.raw, Jet4.m₁₂, Jet4.m₃, Jet4.m₄, Jet4.m₃₄', P2,
    W_smul, W2_smul₁, W2_smul₂, W3_smul₂, W3_smul₃, W4_smul₂,
    J_add_right, J_smul_left, J_smul_right, smul_add, smul_comm _ z]

theorem eval_raw_add₃ (a b c₁ c₂ d : E → ℂ) :
    (ker.eval a b (c₁ + c₂) d).raw =
      (ker.eval a b c₁ d).raw + (ker.eval a b c₂ d).raw := by
  simp only [Kernels.eval, Jet4.raw, Jet4.m₁₂, Jet4.m₃, Jet4.m₄, Jet4.m₃₄', P2,
    W_add, W2_add₁, W2_add₂, W3_add₁, W3_add₃, W4_add₃,
    J_add_left, J_add_right, smul_add]
  abel

theorem eval_raw_smul₃ (z : ℂ) (a b c d : E → ℂ) :
    (ker.eval a b (z • c) d).raw = z • (ker.eval a b c d).raw := by
  simp only [Kernels.eval, Jet4.raw, Jet4.m₁₂, Jet4.m₃, Jet4.m₄, Jet4.m₃₄', P2,
    W_smul, W2_smul₁, W2_smul₂, W3_smul₁, W3_smul₃, W4_smul₃,
    J_add_right, J_smul_left, J_smul_right, smul_add, smul_comm _ z]

theorem eval_raw_add₄ (a b c d₁ d₂ : E → ℂ) :
    (ker.eval a b c (d₁ + d₂)).raw =
      (ker.eval a b c d₁).raw + (ker.eval a b c d₂).raw := by
  simp only [Kernels.eval, Jet4.raw, Jet4.m₁₂, Jet4.m₃, Jet4.m₄, Jet4.m₃₄', P2,
    W_add, W2_add₂, W3_add₂, W3_add₃, W4_add₄,
    J_add_left, J_add_right, smul_add]
  abel

theorem eval_raw_smul₄ (z : ℂ) (a b c d : E → ℂ) :
    (ker.eval a b c (z • d)).raw = z • (ker.eval a b c d).raw := by
  simp only [Kernels.eval, Jet4.raw, Jet4.m₁₂, Jet4.m₃, Jet4.m₄, Jet4.m₃₄', P2,
    W_smul, W2_smul₂, W3_smul₂, W3_smul₃, W4_smul₄,
    J_add_right, J_smul_left, J_smul_right, smul_add, smul_comm _ z]

/-- Complex 4-linear form on edge fields defined by `τ (ker.eval a b c d).raw / 8`. -/
def edgeFour (τ : A →ₗ[ℂ] ℂ) (ker : Kernels E A) : Four E where
  toFun a :=
    { toFun := fun b =>
        { toFun := fun c =>
            { toFun := fun d => τ (ker.eval a b c d).raw / 8
              map_add' := fun d₁ d₂ => by
                rw [eval_raw_add₄, map_add, add_div]
              map_smul' := fun z d => by
                simp only [eval_raw_smul₄, map_smul, smul_eq_mul, RingHom.id_apply, mul_div_assoc] }
          map_add' := fun c₁ c₂ => by
            ext d
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
              eval_raw_add₃, map_add, add_div]
          map_smul' := fun z c => by
            ext d
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
              eval_raw_smul₃, map_smul, smul_eq_mul, RingHom.id_apply, mul_div_assoc] }
      map_add' := fun b₁ b₂ => by
        ext c d
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          eval_raw_add₂, map_add, add_div]
      map_smul' := fun z b => by
        ext c d
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          eval_raw_smul₂, map_smul, smul_eq_mul, RingHom.id_apply, mul_div_assoc] }
  map_add' a₁ a₂ := by
    ext b c d
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      eval_raw_add₁, map_add, add_div]
  map_smul' z a := by
    ext b c d
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      eval_raw_smul₁, map_smul, smul_eq_mul, RingHom.id_apply, mul_div_assoc]

theorem edgeFour_apply (τ : A →ₗ[ℂ] ℂ) (ker : Kernels E A) (a b c d : E → ℂ) :
    edgeFour τ ker a b c d = τ (ker.eval a b c d).raw / 8 := rfl

/-- Complex 4-linear form on vertex fields pulled back along any `Fields V E`. -/
def fieldFour {V : Type} (D : Fields V E) (τ : A →ₗ[ℂ] ℂ) (ker : Kernels E A) : Four V where
  toFun f :=
    { toFun := fun g =>
        { toFun := fun h =>
            { toFun := fun k => edgeFour τ ker (D.d f) (D.d g) (D.d h) (D.d k)
              map_add' := fun k₁ k₂ => by simp only [map_add]
              map_smul' := fun z k => by simp only [map_smul, RingHom.id_apply] }
          map_add' := fun h₁ h₂ => by
            ext k; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
          map_smul' := fun z h => by
            ext k
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
              RingHom.id_apply] }
      map_add' := fun g₁ g₂ => by
        ext h k; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
      map_smul' := fun z g => by
        ext h k
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          RingHom.id_apply] }
  map_add' f₁ f₂ := by
    ext g h k; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
  map_smul' z f := by
    ext g h k
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, RingHom.id_apply]

theorem fieldFour_apply {V : Type} (D : Fields V E) (τ : A →ₗ[ℂ] ℂ) (ker : Kernels E A)
    (f g h k : V → ℂ) :
    fieldFour D τ ker f g h k = τ (ker.eval (D.d f) (D.d g) (D.d h) (D.d k)).raw / 8 := rfl

end Multilinear

section Extension

theorem four_eq_of_real {V : Type} {T₁ T₂ : Four V}
    (he : ∀ f g h k, RealField f → RealField g → RealField h → RealField k →
      T₁ f g h k = T₂ f g h k) (f g h k : V → ℂ) :
    T₁ f g h k = T₂ f g h k := by
  refine extend_real (F := fun f => T₁ f g h k) (H := fun f => T₂ f g h k)
    (fun x y z => by simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul])
    (fun x y z => by simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul])
    ?_ f
  intro f hf
  refine extend_real (F := fun g => T₁ f g h k) (H := fun g => T₂ f g h k)
    (fun x y z => by simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul])
    (fun x y z => by simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul])
    ?_ g
  intro g hg
  refine extend_real (F := fun h => T₁ f g h k) (H := fun h => T₂ f g h k)
    (fun x y z => by simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul])
    (fun x y z => by simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul])
    ?_ h
  intro h hh
  refine extend_real (F := fun k => T₁ f g h k) (H := fun k => T₂ f g h k)
    (fun x y z => by simp only [map_add, map_smul, smul_eq_mul])
    (fun x y z => by simp only [map_add, map_smul, smul_eq_mul])
    ?_ k
  intro k hk
  exact he f g h k hf hg hh hk

theorem four_swap13_of_real {V : Type} (T : Four V)
    (h : ∀ f g h' k, RealField f → RealField g → RealField h' → RealField k →
      T f g h' k = T h' g f k) (f g h' k : V → ℂ) :
    T f g h' k = T h' g f k := by
  let T' : Four V :=
    { toFun := fun f =>
        { toFun := fun g =>
            { toFun := fun h' =>
                { toFun := fun k => T h' g f k
                  map_add' := fun k₁ k₂ => map_add _ k₁ k₂
                  map_smul' := fun z k => map_smul _ z k }
              map_add' := fun h₁ h₂ => by
                ext k; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
              map_smul' := fun z h' => by
                ext k; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
                  RingHom.id_apply] }
          map_add' := fun g₁ g₂ => by
            ext h' k; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
          map_smul' := fun z g => by
            ext h' k; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
              RingHom.id_apply] }
      map_add' := fun f₁ f₂ => by
        ext g h' k; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
      map_smul' := fun z f => by
        ext g h' k; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          RingHom.id_apply] }
  exact four_eq_of_real (T₁ := T) (T₂ := T') h f g h' k

theorem four_swap24_of_real {V : Type} (T : Four V)
    (h : ∀ f g h' k, RealField f → RealField g → RealField h' → RealField k →
      T f g h' k = T f k h' g) (f g h' k : V → ℂ) :
    T f g h' k = T f k h' g := by
  let T' : Four V :=
    { toFun := fun f =>
        { toFun := fun g =>
            { toFun := fun h' =>
                { toFun := fun k => T f k h' g
                  map_add' := fun k₁ k₂ => by
                    simp only [map_add, LinearMap.add_apply]
                  map_smul' := fun z k => by
                    simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
              map_add' := fun h₁ h₂ => by
                ext k; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
              map_smul' := fun z h' => by
                ext k; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
                  RingHom.id_apply] }
          map_add' := fun g₁ g₂ => by
            ext h' k; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
          map_smul' := fun z g => by
            ext h' k; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
              RingHom.id_apply] }
      map_add' := fun f₁ f₂ => by
        ext g h' k; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
      map_smul' := fun z f => by
        ext g h' k; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          RingHom.id_apply] }
  exact four_eq_of_real (T₁ := T) (T₂ := T') h f g h' k

end Extension

section GibbsSymmetry
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ι E V : Type} [Fintype ι] [DecidableEq ι] [Fintype E]

def linRe (d : E → X) (a : E → ℂ) : X := lin d (fun e => (a e).re)

omit [Fintype E] in
theorem ofReal_re {a : E → ℂ} (ha : RealField a) : ofReal (fun e => (a e).re) = a := by
  funext e
  have he : star (a e) = a e := congrFun ha e
  have him : (a e).im = 0 := by
    have hi := congrArg Complex.im he
    rw [Complex.star_def, Complex.conj_im] at hi
    linarith
  exact Complex.ext rfl him.symm

theorem edgeFour_real {H : X → Op ι} (hd : ContDiff ℝ ∞ H)
    (hH : ∀ y, (H y).IsHermitian) {k : ι → ℝ} {x : X} (hdiag : H x = Spectral.diag k)
    (d₁ d₂ d₃ d₄ : E → X) {a b c s : E → ℂ}
    (ha : RealField a) (hb : RealField b) (hc : RealField c) (hs : RealField s) :
    edgeFour (state k).toLinearMap (kernelsOf H d₁ d₂ d₃ d₄ x) a b c s =
      fourth (partition H) (linRe d₁ a) (linRe d₂ b) (linRe d₃ c) (linRe d₄ s) x / (Z k : ℂ) := by
  rw [edgeFour_apply]
  have hf := fourth_gibbs_eval hd hH hdiag d₁ d₂ d₃ d₄
    (fun e => (a e).re) (fun e => (b e).re) (fun e => (c e).re) (fun e => (s e).re)
  rw [ofReal_re ha, ofReal_re hb, ofReal_re hc, ofReal_re hs] at hf
  change state k ((kernelsOf H d₁ d₂ d₃ d₄ x).eval a b c s).raw / 8 = _
  rw [← hf, linRe, linRe, linRe, linRe]
  ring

theorem edgeFour_swap13 {H : X → Op ι} (hd : ContDiff ℝ ∞ H)
    (hH : ∀ y, (H y).IsHermitian) {k : ι → ℝ} {x : X} (hdiag : H x = Spectral.diag k)
    (d₁ d₂ : E → X) (a b c s : E → ℂ) :
    edgeFour (state k).toLinearMap (kernelsOf H d₁ d₂ d₁ d₂ x) a b c s =
      edgeFour (state k).toLinearMap (kernelsOf H d₁ d₂ d₁ d₂ x) c b a s := by
  refine four_swap13_of_real (edgeFour (state k).toLinearMap (kernelsOf H d₁ d₂ d₁ d₂ x))
    (fun a b c s ha hb hc hs => ?_) a b c s
  rw [edgeFour_real hd hH hdiag d₁ d₂ d₁ d₂ ha hb hc hs,
    edgeFour_real hd hH hdiag d₁ d₂ d₁ d₂ hc hb ha hs,
    fourth_swap13 (smooth_partition hd)]

theorem edgeFour_swap24 {H : X → Op ι} (hd : ContDiff ℝ ∞ H)
    (hH : ∀ y, (H y).IsHermitian) {k : ι → ℝ} {x : X} (hdiag : H x = Spectral.diag k)
    (d₁ d₂ : E → X) (a b c s : E → ℂ) :
    edgeFour (state k).toLinearMap (kernelsOf H d₁ d₂ d₁ d₂ x) a b c s =
      edgeFour (state k).toLinearMap (kernelsOf H d₁ d₂ d₁ d₂ x) a s c b := by
  refine four_swap24_of_real (edgeFour (state k).toLinearMap (kernelsOf H d₁ d₂ d₁ d₂ x))
    (fun a b c s ha hb hc hs => ?_) a b c s
  rw [edgeFour_real hd hH hdiag d₁ d₂ d₁ d₂ ha hb hc hs,
    edgeFour_real hd hH hdiag d₁ d₂ d₁ d₂ ha hs hc hb,
    fourth_swap24 (smooth_partition hd)]

theorem fieldFour_swap13 (D : Fields V E) {H : X → Op ι} (hd : ContDiff ℝ ∞ H)
    (hH : ∀ y, (H y).IsHermitian) {k : ι → ℝ} {x : X} (hdiag : H x = Spectral.diag k)
    (d₁ d₂ : E → X) (f g h l : V → ℂ) :
    fieldFour D (state k).toLinearMap (kernelsOf H d₁ d₂ d₁ d₂ x) f g h l =
      fieldFour D (state k).toLinearMap (kernelsOf H d₁ d₂ d₁ d₂ x) h g f l :=
  edgeFour_swap13 hd hH hdiag d₁ d₂ (D.d f) (D.d g) (D.d h) (D.d l)

theorem fieldFour_swap24 (D : Fields V E) {H : X → Op ι} (hd : ContDiff ℝ ∞ H)
    (hH : ∀ y, (H y).IsHermitian) {k : ι → ℝ} {x : X} (hdiag : H x = Spectral.diag k)
    (d₁ d₂ : E → X) (f g h l : V → ℂ) :
    fieldFour D (state k).toLinearMap (kernelsOf H d₁ d₂ d₁ d₂ x) f g h l =
      fieldFour D (state k).toLinearMap (kernelsOf H d₁ d₂ d₁ d₂ x) f l h g :=
  edgeFour_swap24 hd hH hdiag d₁ d₂ (D.d f) (D.d g) (D.d h) (D.d l)

end GibbsSymmetry

section GeneralHermitian
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ι E V : Type} [Fintype ι] [DecidableEq ι] [Fintype E]

/-- Fixed unitary pullback of a smooth Hermitian family to the eigenbasis
of a single Hermitian base point `A`. -/
def basisPullback (U : unitary (Op ι)) (H : X → Op ι) (y : X) : Op ι :=
  (adjointBy U).symm (H y)

private def adjointSymmCLM (U : unitary (Op ι)) : Op ι →L[ℝ] Op ι :=
  ((adjointBy U).symm.toLinearEquiv.toLinearMap.restrictScalars ℝ).toContinuousLinearMap

private theorem adjointSymmCLM_apply (U : unitary (Op ι)) (M : Op ι) :
    adjointSymmCLM U M = (adjointBy U).symm M := rfl

theorem smooth_basisPullback (U : unitary (Op ι)) {H : X → Op ι} (hd : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (basisPullback U H) :=
  (adjointSymmCLM U).contDiff.comp hd

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem isHermitian_basisPullback (U : unitary (Op ι)) {H : X → Op ι}
    (hH : ∀ y, (H y).IsHermitian) (y : X) :
    (basisPullback U H y).IsHermitian := by
  rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, basisPullback,
    ← map_star, Matrix.star_eq_conjTranspose, (hH y).eq]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem basisPullback_diag {H : X → Op ι} {x : X} (hA : (H x).IsHermitian) :
    basisPullback hA.eigenvectorUnitary H x = Spectral.diag hA.eigenvalues := by
  have hsp : H x = adjointBy hA.eigenvectorUnitary (Spectral.diag hA.eigenvalues) :=
    hA.spectral_theorem
  exact (StarAlgEquiv.symm_apply_eq _).mpr hsp

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem rho_basisPullback (U : unitary (Op ι)) (H : X → Op ι) (y : X) :
    rho (basisPullback U H) y = (adjointBy U).symm (rho H y) := by
  unfold rho basisPullback
  simp only [Function.comp_apply]
  have he := exp_adjointBy U ((adjointBy U).symm (H y))
  rw [StarAlgEquiv.apply_symm_apply] at he
  exact ((StarAlgEquiv.symm_apply_eq _).mpr he).symm

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem partition_basisPullback (U : unitary (Op ι)) (H : X → Op ι) :
    partition (basisPullback U H) = partition H := by
  funext y
  unfold partition
  rw [rho_basisPullback]
  have h := tr_adjointBy U ((adjointBy U).symm (rho H y))
  rw [StarAlgEquiv.apply_symm_apply] at h
  exact h.symm

theorem delta_basisPullback (U : unitary (Op ι)) {F : X → Op ι} (hd : ContDiff ℝ ∞ F)
    (u y : X) :
    δ u (fun z => (adjointBy U).symm (F z)) y = (adjointBy U).symm (δ u F y) := by
  have hcomp := (adjointSymmCLM U).hasFDerivAt.comp y (hd.differentiable (by simp) y).hasFDerivAt
  change fderiv ℝ (adjointSymmCLM U ∘ F) y u = adjointSymmCLM U (fderiv ℝ F y u)
  rw [hcomp.fderiv]
  rfl

theorem phi_basisPullback (U : unitary (Op ι)) {H : X → Op ι} (hd : ContDiff ℝ ∞ H)
    (hH : ∀ y, (H y).IsHermitian) (u y : X) :
    phi (basisPullback U H) u y = (adjointBy U).symm (phi H u y) := by
  apply (syl_inv (isHermitian_basisPullback U hH y)).injective
  change syl (rho (basisPullback U H) y) (phi (basisPullback U H) u y) =
    syl (rho (basisPullback U H) y) ((adjointBy U).symm (phi H u y))
  rw [syl_apply, ← law (isHermitian_basisPullback U hH) u y, syl_apply,
    rho_basisPullback, J, ← map_mul, ← map_mul, ← map_add]
  have hlaw := law hH u y
  rw [J] at hlaw
  rw [← hlaw, map_add]
  have hρ : rho (basisPullback U H) = fun z => (adjointBy U).symm (rho H z) :=
    funext (rho_basisPullback U H)
  rw [hρ, delta_basisPullback U (smooth_rho hd) u y]

/-- Gibbs state at an arbitrary Hermitian matrix `A`, without assuming `A`
is already diagonal. -/
def gibbsState {A : Op ι} (hA : A.IsHermitian) : Op ι →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    ((state hA.eigenvalues).toLinearMap.comp (adjointBy hA.eigenvectorUnitary).symm.toLinearMap)
    (by
      intro X hX
      apply (state hA.eigenvalues).map_nonneg
      rw [Matrix.nonneg_iff_posSemidef] at hX ⊢
      have he : (adjointBy hA.eigenvectorUnitary).symm X =
          (star (hA.eigenvectorUnitary : Op ι)) * X * (hA.eigenvectorUnitary : Op ι) := by
        have h1 : (adjointBy hA.eigenvectorUnitary)
            ((star (hA.eigenvectorUnitary : Op ι)) * X * (hA.eigenvectorUnitary : Op ι)) = X := by
          simp only [adjointBy, Unitary.conjStarAlgAut_apply, mul_assoc]
          rw [← mul_assoc (hA.eigenvectorUnitary : Op ι), hA.eigenvectorUnitary.property.2,
            one_mul, mul_one]
        exact (StarAlgEquiv.symm_apply_eq _).mpr h1.symm
      change ((adjointBy hA.eigenvectorUnitary).symm X).PosSemidef
      rw [he]
      exact hX.conjTranspose_mul_mul_same _)

theorem gibbsState_apply {A : Op ι} (hA : A.IsHermitian) (X : Op ι) :
    gibbsState hA X = state hA.eigenvalues ((adjointBy hA.eigenvectorUnitary).symm X) := rfl

theorem gibbsState_trace {A : Op ι} (hA : A.IsHermitian) (X : Op ι) :
    gibbsState hA X = trace (X * exp A) / (Z hA.eigenvalues : ℂ) := by
  rw [gibbsState_apply, normalized]
  congr 1
  have hsp : A = adjointBy hA.eigenvectorUnitary (Spectral.diag hA.eigenvalues) :=
    hA.spectral_theorem
  have h1 := tr_adjointBy hA.eigenvectorUnitary
    ((adjointBy hA.eigenvectorUnitary).symm X * exp (Spectral.diag hA.eigenvalues))
  rw [map_mul, StarAlgEquiv.apply_symm_apply, ← exp_adjointBy, ← hsp] at h1
  exact h1.symm

theorem gibbsState_one [Nonempty ι] {A : Op ι} (hA : A.IsHermitian) :
    gibbsState hA 1 = 1 := by
  rw [gibbsState_apply, map_one, state_one]

theorem trace_exp_hermitian {A : Op ι} (hA : A.IsHermitian) :
    trace (exp A) = (Z hA.eigenvalues : ℂ) := by
  have hsp : A = adjointBy hA.eigenvectorUnitary (Spectral.diag hA.eigenvalues) :=
    hA.spectral_theorem
  conv_lhs => rw [hsp]
  rw [exp_adjointBy, tr_adjointBy, diag_exp]
  simp only [Z, trace, Matrix.diag_apply, Spectral.diag, diagonal_apply_eq, Complex.ofReal_sum]

theorem fourth_gibbs_hermitian {H : X → Op ι} (hd : ContDiff ℝ ∞ H)
    (hH : ∀ y, (H y).IsHermitian) (x u v w t : X) :
    8 * fourth (partition H) u v w t x / (Z (hH x).eigenvalues : ℂ) =
      gibbsState (hH x) (taps H u v w t x).raw := by
  let U := (hH x).eigenvectorUnitary
  have hd' := smooth_basisPullback U hd
  have hH' := isHermitian_basisPullback U hH
  have h4 := fourth_gibbs hd' hH' (basisPullback_diag (hH x)) u v w t
  rw [partition_basisPullback] at h4
  rw [h4, gibbsState_apply]
  congr 1
  have hphi (z : X) : phi (basisPullback U H) z = fun y => (adjointBy U).symm (phi H z y) :=
    funext (phi_basisPullback U hd hH z)
  have hd1 (z₁ z₂ : X) :
      δ z₂ (phi (basisPullback U H) z₁) = fun y => (adjointBy U).symm (δ z₂ (phi H z₁) y) := by
    funext y; rw [hphi z₁, delta_basisPullback U (smooth_phi hd hH z₁)]
  have hd2 (z₁ z₂ z₃ : X) :
      δ z₃ (δ z₂ (phi (basisPullback U H) z₁)) =
        fun y => (adjointBy U).symm (δ z₃ (δ z₂ (phi H z₁)) y) := by
    funext y; rw [hd1 z₁ z₂, delta_basisPullback U (smooth (smooth_phi hd hH z₁) z₂)]
  have hd3 (z₁ z₂ z₃ z₄ : X) :
      δ z₄ (δ z₃ (δ z₂ (phi (basisPullback U H) z₁))) x =
        (adjointBy U).symm (δ z₄ (δ z₃ (δ z₂ (phi H z₁))) x) := by
    rw [hd2 z₁ z₂ z₃, delta_basisPullback U (smooth (smooth (smooth_phi hd hH z₁) z₂) z₃)]
  simp only [taps, samples, Jet4.raw, Jet4.m₁₂, Jet4.m₃, Jet4.m₄, Jet4.m₃₄', P2, J,
    map_add, map_mul, map_nsmul]
  simp only [hd3]
  simp only [hd2]
  simp only [hd1]
  simp only [hphi]
  rfl

theorem edgeFour_real_herm {H : X → Op ι} (hd : ContDiff ℝ ∞ H)
    (hH : ∀ y, (H y).IsHermitian) (x : X) (d₁ d₂ d₃ d₄ : E → X) {a b c s : E → ℂ}
    (ha : RealField a) (hb : RealField b) (hc : RealField c) (hs : RealField s) :
    edgeFour (gibbsState (hH x)).toLinearMap (kernelsOf H d₁ d₂ d₃ d₄ x) a b c s =
      fourth (partition H) (linRe d₁ a) (linRe d₂ b) (linRe d₃ c) (linRe d₄ s) x /
        (Z (hH x).eigenvalues : ℂ) := by
  rw [edgeFour_apply]
  have hf := fourth_gibbs_hermitian hd hH x (linRe d₁ a) (linRe d₂ b) (linRe d₃ c) (linRe d₄ s)
  rw [linRe, linRe, linRe, linRe, taps_eq_eval hd hH,
    ofReal_re ha, ofReal_re hb, ofReal_re hc, ofReal_re hs] at hf
  change gibbsState (hH x) ((kernelsOf H d₁ d₂ d₃ d₄ x).eval a b c s).raw / 8 = _
  rw [← hf, linRe, linRe, linRe, linRe]
  ring

theorem edgeFour_swap13_herm {H : X → Op ι} (hd : ContDiff ℝ ∞ H)
    (hH : ∀ y, (H y).IsHermitian) (x : X) (d₁ d₂ : E → X) (a b c s : E → ℂ) :
    edgeFour (gibbsState (hH x)).toLinearMap (kernelsOf H d₁ d₂ d₁ d₂ x) a b c s =
      edgeFour (gibbsState (hH x)).toLinearMap (kernelsOf H d₁ d₂ d₁ d₂ x) c b a s := by
  refine four_swap13_of_real (edgeFour (gibbsState (hH x)).toLinearMap (kernelsOf H d₁ d₂ d₁ d₂ x))
    (fun a b c s ha hb hc hs => ?_) a b c s
  rw [edgeFour_real_herm hd hH x d₁ d₂ d₁ d₂ ha hb hc hs,
    edgeFour_real_herm hd hH x d₁ d₂ d₁ d₂ hc hb ha hs,
    fourth_swap13 (smooth_partition hd)]

theorem edgeFour_swap24_herm {H : X → Op ι} (hd : ContDiff ℝ ∞ H)
    (hH : ∀ y, (H y).IsHermitian) (x : X) (d₁ d₂ : E → X) (a b c s : E → ℂ) :
    edgeFour (gibbsState (hH x)).toLinearMap (kernelsOf H d₁ d₂ d₁ d₂ x) a b c s =
      edgeFour (gibbsState (hH x)).toLinearMap (kernelsOf H d₁ d₂ d₁ d₂ x) a s c b := by
  refine four_swap24_of_real (edgeFour (gibbsState (hH x)).toLinearMap (kernelsOf H d₁ d₂ d₁ d₂ x))
    (fun a b c s ha hb hc hs => ?_) a b c s
  rw [edgeFour_real_herm hd hH x d₁ d₂ d₁ d₂ ha hb hc hs,
    edgeFour_real_herm hd hH x d₁ d₂ d₁ d₂ ha hs hc hb,
    fourth_swap24 (smooth_partition hd)]

theorem fieldFour_swap13_herm (D : Fields V E) {H : X → Op ι} (hd : ContDiff ℝ ∞ H)
    (hH : ∀ y, (H y).IsHermitian) (x : X) (d₁ d₂ : E → X) (f g h l : V → ℂ) :
    fieldFour D (gibbsState (hH x)).toLinearMap (kernelsOf H d₁ d₂ d₁ d₂ x) f g h l =
      fieldFour D (gibbsState (hH x)).toLinearMap (kernelsOf H d₁ d₂ d₁ d₂ x) h g f l :=
  edgeFour_swap13_herm hd hH x d₁ d₂ (D.d f) (D.d g) (D.d h) (D.d l)

theorem fieldFour_swap24_herm (D : Fields V E) {H : X → Op ι} (hd : ContDiff ℝ ∞ H)
    (hH : ∀ y, (H y).IsHermitian) (x : X) (d₁ d₂ : E → X) (f g h l : V → ℂ) :
    fieldFour D (gibbsState (hH x)).toLinearMap (kernelsOf H d₁ d₂ d₁ d₂ x) f g h l =
      fieldFour D (gibbsState (hH x)).toLinearMap (kernelsOf H d₁ d₂ d₁ d₂ x) f l h g :=
  edgeFour_swap24_herm hd hH x d₁ d₂ (D.d f) (D.d g) (D.d h) (D.d l)

end GeneralHermitian

section CoupledFamily
variable {V E E' I : Type} [Fintype E] [Fintype E'] [Fintype I]
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [Fintype E] in
/-- Coupled-family fourth-order lower bound from `DiagonalWard` on `fieldFour`
together with `Kernels.Contacts`, `Kernels.Conjugate`, and `Kernels.Currents`.
Allows distinct link set `E` (for `R`) and tangent label set `E'` (for `D`),
covering both `Links.fields` (PR 104) and augmented fields (PR 108). -/
theorem coupled_lower {G : Links V E} {D : Fields V E'} {R : Form E}
    {w : E' → E' → ℝ} {M K : ℝ} {τ : A →ₚ[ℂ] ℂ} {ker : Kernels E' A}
    (hw : Schur w M) (ht : τ 1 = 1) (hk : 0 ≤ K)
    (hcon : ker.Contacts w) (hconj : ker.Conjugate) (hcur : ker.Currents D τ K)
    (hward : G.DiagonalWard R (fieldFour D τ.toLinearMap ker))
    (f : I → V → ℂ) :
    -(Kernels.contactCost M K * hs (fun i => D.d (f i))) ≤
      ∑ i, ∑ j, G.paired R (f i) (star (f i)) (star (f j)) (f j) := by
  refine Kernels.lower hw ht hk hcon hconj hcur (fun i => ⟨f i, rfl⟩) ?_
  intro i j
  rw [← hward.pair, fieldFour_apply]
  change 8 * (τ (ker.eval (D.d (f i)) (D.d (star (f i)))
    (D.d (star (f j))) (D.d (f j))).raw / 8).re =
    (τ (ker.pairedJet (fun i => D.d (f i)) i j).raw).re
  simp only [Kernels.pairedJet, D.d_star]
  have h8 : (8 : ℂ) = ((8 : ℝ) : ℂ) := by norm_num
  rw [h8, Complex.div_ofReal_re]
  ring

/-- Exact specialization to `FourthLower` for `Links.fields`. -/
theorem fourthLower_of_diagonalWard {G : Links V E} {R : Form E}
    {w : E → E → ℝ} {M K : ℝ} {τ : A →ₚ[ℂ] ℂ} {ker : Kernels E A}
    (hw : Schur w M) (ht : τ 1 = 1) (hk : 0 ≤ K)
    (hcon : ker.Contacts w) (hconj : ker.Conjugate) (hcur : ker.Currents G.fields τ K)
    (hward : G.DiagonalWard R (fieldFour G.fields τ.toLinearMap ker))
    (f : I → V → ℂ) :
    FourthLower G R (Kernels.contactCost M K) f :=
  coupled_lower hw ht hk hcon hconj hcur hward f

#print axioms edgeFour_swap13
#print axioms edgeFour_swap24
#print axioms fourth_gibbs_hermitian
#print axioms coupled_lower
#print axioms fourthLower_of_diagonalWard

end CoupledFamily
end Hubbard.Ward
