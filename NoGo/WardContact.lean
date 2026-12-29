module

public import NoGo.WardFields
public import NoGo.WardWeight
public import NoGo.WardThermal

@[expose] public section

/-!
# Family-summed contact costs

The exponential localization input can be replaced by nonnegative
edge weights with uniformly bounded Schur sums. In this module the only
current estimate is in the right and left seminorms of the thermal
state, on *exact gradients*.
-/

noncomputable section
namespace Hubbard.Ward
open scoped ComplexOrder
open Finset

variable {V E I : Type} [Fintype E] [Fintype I]
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {w : E → E → ℝ} {M K : ℝ} {G : Fields V E}
variable {τ : A →ₚ[ℂ] ℂ}

def mass (τ : A →ₚ[ℂ] ℂ) (B : I → I → A) := ‖τ (∑ i, ∑ j, B i j)‖

def Current (G : Fields V E) (τ : A →ₚ[ℂ] ℂ) (K : ℝ) (X : E → A) : Prop :=
  ∀ f : V → ℂ, Thermal.Controlled τ (W (G.d f) X) (K * Real.sqrt (sqL (G.d f)))

def AllContact (w : E → E → ℝ) (P : E → E → E → E → A) : Prop :=
  ∀ a b c d, ‖P a b c d‖ ≤ w a c * w b d

def ThreeContact (w : E → E → ℝ) (P : E → E → E → A) : Prop :=
  ∀ a b c, ‖P a b c‖ ≤ w a c * w b c

def PairContact (w : E → E → ℝ) (P : E → E → A) : Prop :=
  ∀ a b, ‖P a b‖ ≤ w a b

def CommContact (w : E → E → ℝ) (P : E → E → A) (X : E → A) : Prop :=
  ∀ a b l, ‖Cmt (P a b) (X l)‖ ≤ w a b * w a l

omit [StarOrderedRing A] in
theorem Current.row {X : E → A} {u : I → E → ℂ} (h : Current G τ K X)
    (hu : Motions G u) (a : E) :
    Thermal.Controlled τ (W (gram u u a) X) (K * rowMass u a) := by
  obtain ⟨f,hf⟩ := hu.row a
  rw [rowMass,hf]
  exact h f

omit [PartialOrder A] [StarOrderedRing A] in
theorem CommContact.row {P : E → E → A} {X : E → A}
    (h : CommContact w P X) (hw : Schur w M) (u : I → E → ℂ) (a b : E) :
    ‖Cmt (P a b) (W (gram u u a) X)‖ ≤ (w a b * rowMass u a) * M := by
  rw [Cmt_WR, W]
  apply (norm_sum_le _ _).trans
  have hs (l : E) :
      ‖gram u u a l • Cmt (P a b) (X l)‖ ≤ (w a b * rowMass u a) * w a l := by
    rw [norm_smul, mul_right_comm]
    exact (mul_le_mul (rowMass_ge u a l) (h a b l) (norm_nonneg _) (rowMass_nonneg u a)).trans
      (le_of_eq (by ring))
  apply (sum_le_sum (s:=univ) fun l _ => hs l).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hw.row a) (mul_nonneg (hw.pos _ _) (rowMass_nonneg _ _))

theorem sum_all (hw : Schur w M) (ht : τ 1 = 1) (u v : I → E → ℂ)
    (he : hs u = hs v) {P : E → E → E → E → A} (hp : AllContact w P) :
    mass τ (fun i j => W4 (u i) (star (u i)) (v j) (star (v j)) P) ≤ M^2 * hs u := by
  rw [mass,W4_sum]
  apply (Thermal.contract τ ht _).trans
  apply le_trans _ (hw.allFour u v he)
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun a _ => (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun c _ => (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
  rw [norm_smul,norm_mul,mul_comm _ ‖P a b c d‖]
  exact mul_le_mul_of_nonneg_right (hp a b c d) (by positivity)

theorem sum_three (hw : Schur w M) (ht : τ 1 = 1) (hk : 0 ≤ K)
    {u v : I → E → ℂ} (hv : Motions G v) (he : hs u = hs v)
    {P : E → E → E → A} {X : E → A} (hp : ThreeContact w P) (hx : Current G τ K X) :
    mass τ (fun i j => J (W3 (u i) (star (u i)) (v j) P) (W (star (v j)) X)) ≤
      (2*K*M^2) * hs u := by
  rw [mass,W3_sum_J,mul_assoc (2*K)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hw.three u v he) (by positivity))
  simp only [map_sum,mul_sum]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun a _ => (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun c _ => ?_
  rw [map_smul,norm_smul]
  apply (mul_le_mul_of_nonneg_left
    (Thermal.jordan_norm τ ht (hx.row hv c) (hp a b c)) (norm_nonneg _)).trans
  exact le_of_eq (by ring)

omit [Fintype E] [PartialOrder A] [StarOrderedRing A] in
theorem pair_point {P Q : E → E → A} (hp : PairContact w P) (hq : PairContact w Q)
    (a b c d : E) :
    ‖J (P a c) (Q b d)‖ ≤ 2 * (w a c * w b d) := by
  have hx := hp a c
  have hy := hq b d
  have ha := (norm_mul_le (P a c) (Q b d)).trans
    (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
  have hb := (norm_mul_le (Q b d) (P a c)).trans
    (mul_le_mul hy hx (norm_nonneg _) ((norm_nonneg _).trans hy))
  exact (norm_add_le _ _).trans (by linarith only [ha,hb])

theorem sum_pairs (hw : Schur w M) (ht : τ 1 = 1) (u v : I → E → ℂ)
    (he : hs u = hs v) {P Q : E → E → A} (hp : PairContact w P) (hq : PairContact w Q) :
    mass τ (fun i j => J (W2 (u i) (v j) P) (W2 (star (u i)) (star (v j)) Q)) ≤
      2 * M^2 * hs u := by
  simp only [mass,J_pair,W4_sum,mul_assoc (2:ℝ)]
  apply (Thermal.contract τ ht _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (hw.allFour u v he) (by norm_num : (0:ℝ) ≤ 2))
  simp only [mul_sum]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun a _ => (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun c _ => (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
  rw [norm_smul,norm_mul]
  apply (mul_le_mul_of_nonneg_left (pair_point hp hq a b c d) (by positivity)).trans
  exact le_of_eq (by ring)

def nestedCost (M K : ℝ) := (4*K^2 + 2*M*K) * M

theorem sum_nested (hw : Schur w M) (ht : τ 1 = 1) (hk : 0 ≤ K)
    {u v : I → E → ℂ} (hu : Motions G u) (hv : Motions G v) (he : hs u = hs v)
    {P : E → E → A} {X Y : E → A} (hp : PairContact w P) (hpx : CommContact w P X)
    (hx : Current G τ K X) (hy : Current G τ K Y) :
    mass τ (fun i j => J (W (star (v j)) Y) (J (W2 (u i) (v j) P) (W (star (u i)) X))) ≤
      nestedCost M K * hs u := by
  have hm := hw.nonneg
  rw [mass,W2_sum_nested,nestedCost,mul_assoc (4*K^2 + 2*M*K) M]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hw.two u v he) (by positivity))
  simp only [map_sum,mul_sum]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun a _ => (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  apply (Thermal.nested τ ht (hx.row hu a) (hy.row hv b) (hp a b)
    (hpx.row hw u a b)).trans
  exact le_of_eq (by ring)

#print axioms sum_all
#print axioms sum_three
#print axioms sum_pairs
#print axioms sum_nested

end Hubbard.Ward
