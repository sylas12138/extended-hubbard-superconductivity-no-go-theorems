module
public import NoGo.TripletFields
@[expose] public section

/-!
# Local spinor fields, charge grading, spin invariance, and CAR anticommutation

A positive `Grade` is a lowering charge in electron units (`[N, A] = -k A`).
The dual spinor `psi true x = (c†_{x↓}, -c†_{x↑})` transforms by the same
SU(2) matrix `S.entry` as the annihilator spinor `psi false x = (c_{x↑}, c_{x↓})`.
Their anticommutator is proportional to the invariant form `eps`.
-/

noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound Rotation
variable {Δ r m : ℕ} {G : Graph Δ} {A B W : Op G} {k d : ℤ} {S : Frame}

def ket (T : Finset (Mode G)) : State G := fun S => if S = T then 1 else 0

lemma Grade.card_sub (h : Grade k A) {U V : Finset (Mode G)} (hne : A (ket V) U ≠ 0) :
    (V.card : ℤ) - (U.card : ℤ) = k := by
  have he := congrFun (DFunLike.congr_fun h (ket V)) U
  simp only [bracket, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, totalN_apply] at he
  have hkv : totalN G (ket V) = (V.card : ℂ) • ket V := by
    funext S
    simp only [totalN_apply, ket, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with hs
    · rw [hs]
    · rfl
  rw [hkv, map_smul, Pi.smul_apply, smul_eq_mul] at he
  have hdiff : ((U.card : ℂ) - (V.card : ℂ) + (k : ℂ)) * A (ket V) U = 0 := by
    linear_combination he
  have hz : (U.card : ℂ) - (V.card : ℂ) + (k : ℂ) = 0 :=
    (mul_eq_zero.mp hdiff).resolve_right hne
  exact Int.cast_injective (α := ℂ) (by push_cast; linear_combination -hz)

/-- Scalar coefficient of the anticommutator `{psi e₁ x₁ s₁, psi e₂ x₂ s₂}`. -/
def anticomm (e₁ e₂ : Bool) (x₁ x₂ : Site G) : ℂ :=
  if x₁ = x₂ then (if e₁ = e₂ then 0 else if e₁ then 1 else -1) else 0

lemma anticomm_norm_le_one (e₁ e₂ : Bool) (x₁ x₂ : Site G) : ‖anticomm e₁ e₂ x₁ x₂‖ ≤ 1 := by
  unfold anticomm
  split_ifs <;> norm_num

lemma psi_anticomm (e₁ e₂ : Bool) (x₁ x₂ : Site G) (s₁ s₂ : Spin) :
    psi e₁ x₁ s₁ * psi e₂ x₂ s₂ + psi e₂ x₂ s₂ * psi e₁ x₁ s₁ =
      (anticomm e₁ e₂ x₁ x₂ * eps s₁ s₂) • (1 : Op G) := by
  have hcc (a b : Mode G) : cre a * cre b + cre b * cre a = 0 := by
    by_cases h : a = b
    · subst b; simp [cre_nil]
    · rw [cre_cre a b h, neg_add_cancel]
  have haa (a b : Mode G) : ann a * ann b + ann b * ann a = 0 := by
    rw [swap_ann_ann a b, neg_add_cancel]
  have hca (a b : Mode G) : cre a * ann b + ann b * cre a = if a = b then 1 else 0 := by
    rw [add_comm, swap_ann_cre b a]
    simp [eq_comm]
  have hneg (X Y : Op G) : X * (-Y) + (-Y) * X = -(X * Y + Y * X) := by
    rw [op_mul_neg, op_neg_mul, neg_add]
  have hnegL (X Y : Op G) : (-X) * Y + Y * (-X) = -(X * Y + Y * X) := by
    rw [op_neg_mul, op_mul_neg, neg_add]
  have hneg2 (X Y : Op G) : (-X) * (-Y) + (-Y) * (-X) = X * Y + Y * X := by
    rw [op_neg_mul, op_mul_neg, neg_neg, op_neg_mul, op_mul_neg, neg_neg]
  cases e₁ <;> cases e₂ <;> fin_cases s₁ <;> fin_cases s₂
  · simp [psi, anticomm, eps, haa]
  · simp [psi, anticomm, eps, haa]
  · simp [psi, anticomm, eps, haa]
  · simp [psi, anticomm, eps, haa]
  · simp [psi, anticomm, eps, swap_ann_cre]
  · by_cases hx : x₁ = x₂
    · subst hx
      simp [psi, anticomm, eps, hneg, swap_ann_cre]; module
    · simp [psi, anticomm, eps, hx, hneg, swap_ann_cre]
  · by_cases hx : x₁ = x₂
    · subst hx
      simp [psi, anticomm, eps, swap_ann_cre]
    · simp [psi, anticomm, eps, hx, swap_ann_cre]
  · simp [psi, anticomm, eps, hneg, swap_ann_cre]
  · simp [psi, anticomm, eps, hca]
  · by_cases hx : x₁ = x₂
    · subst hx
      simp [psi, anticomm, eps, hca]
    · simp [psi, anticomm, eps, hx, hca]
  · by_cases hx : x₁ = x₂
    · subst hx
      simp [psi, anticomm, eps, hnegL, hca]; module
    · simp [psi, anticomm, eps, hx, hnegL, hca]
  · simp [psi, anticomm, eps, hnegL, hca]
  · simp [psi, anticomm, eps, hcc]
  · simp [psi, anticomm, eps, hneg, hcc]
  · simp [psi, anticomm, eps, hnegL, hcc]
  · simp [psi, anticomm, eps, hneg2, hcc]

end Hubbard.GraphPair.Reflect.Extended.Triplet
