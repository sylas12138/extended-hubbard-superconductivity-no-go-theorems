module

public import NoGo.WardSchur
public import Mathlib.Analysis.Normed.Algebra.Basic

@[expose] public section

/-!
# Contract the two matched families before taking norms

All contractions in this module are algebraic identities. No absolute
value is inserted inside the sum over profiles.
-/

noncomputable section
namespace Hubbard.Ward
open Finset

variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {I E F : Type} [Fintype I] [Fintype E] [Fintype F]

def W (a : E → ℂ) (p : E → A) := ∑ e, a e • p e

def W2 (a b : E → ℂ) (p : E → E → A) := W a fun e => W b (p e)
def W3 (a b c : E → ℂ) (p : E → E → E → A) := W a fun e => W2 b c (p e)
def W4 (a b c d : E → ℂ) (p : E → E → E → E → A) :=
  W a fun e => W3 b c d (p e)

variable (a b : E → ℂ) (p : E → A) (x : A)

theorem J_WL : J (W a p) x = W a fun e => J (p e) x := by
  simp only [J,W,sum_mul,mul_sum,smul_add,smul_mul_assoc,mul_smul_comm,
    sum_add_distrib]

theorem J_WR : J x (W a p) = W a fun e => J x (p e) := by
  simp only [J,W,sum_mul,mul_sum,smul_add,smul_mul_assoc,mul_smul_comm,
    sum_add_distrib]

theorem Cmt_WL : Cmt (W a p) x = W a fun e => Cmt (p e) x := by
  simp only [Cmt,W,sum_mul,mul_sum,smul_sub,smul_mul_assoc,mul_smul_comm,
    sum_sub_distrib]

theorem Cmt_WR : Cmt x (W a p) = W a fun e => Cmt x (p e) := by
  simp only [Cmt,W,sum_mul,mul_sum,smul_sub,smul_mul_assoc,mul_smul_comm,
    sum_sub_distrib]

omit [Algebra ℂ A] in
theorem J_rev (x y : A) : J x y = J y x := add_comm _ _

theorem Cmt_W (q : E → A) : Cmt (W b q) (W a p) =
    W2 a b (fun e f => Cmt (q f) (p e)) := by
  rw [Cmt_WR]
  simp only [Cmt_WL,W2]

theorem double_W (c : E → ℂ) (q r : E → A) :
    Cmt (W a p) (Cmt (W b q) (W c r)) =
    W3 a b c (fun e f g => Cmt (p e) (Cmt (q f) (r g))) := by
  rw [Cmt_WL b q, Cmt_WL]
  simp only [Cmt_WR,W3,W2]

theorem double_W2 (c d : E → ℂ) (q : E → A) (P : E → E → A) :
    Cmt (W a p) (Cmt (W b q) (W2 c d P)) =
    W4 a b c d (fun e f g h => Cmt (p e) (Cmt (q f) (P g h))) := by
  rw [Cmt_WL b q, Cmt_WL]
  simp only [Cmt_WR,W4,W3,W2]

theorem W_swap (P : E → E → A) : W a (fun e => W b (P e)) =
    W b fun f => W a fun e => P e f := by
  simp only [W, Finset.smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

theorem J_pair (c d : E → ℂ) (P Q : E → E → A) :
    J (W2 a c P) (W2 b d Q) =
    W4 a b c d (fun i j k l => J (P i k) (Q j l)) := by
  unfold W4 W3 W2
  rw [J_WL]
  apply congrArg (W a)
  funext i
  rw [J_WR]
  apply congrArg (W b)
  funext j
  rw [J_WL]
  simp only [J_WR]

theorem W_sum (a : I → E → ℂ) (p : E → A) :
    ∑ i, W (a i) p = W (fun e => ∑ i, a i e) p := by
  simp only [W,Finset.sum_smul]
  exact sum_comm

theorem W_push {c : F → ℂ} (X : I → F → A) :
    ∑ i, W c (X i) = W c (fun f => ∑ i, X i f) := by
  simp only [W, Finset.smul_sum]
  exact sum_comm

theorem W2_sum (a : I → E → ℂ) (P : E → E → A) :
    ∑ i, W2 (a i) (star (a i)) P =
    ∑ e, W (gram a a e) (P e) := by
  simp only [W2,W,gram,Pi.star_apply,Finset.smul_sum,smul_smul,Finset.sum_smul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem W_row (a : I → E → ℂ) (e : E) :
    (∑ i, a i e • W (star (a i)) p) = W (gram a a e) p := by
  simp only [W,gram,Pi.star_apply,Finset.smul_sum,smul_smul,Finset.sum_smul]
  exact sum_comm

theorem W4_sum (u v : I → E → ℂ) (P : E → E → E → E → A) :
    (∑ i, ∑ j, W4 (u i) (star (u i)) (v j) (star (v j)) P) =
    ∑ a, ∑ b, ∑ c, ∑ d,
      (gram u u a b * gram v v c d) • P a b c d := by
  have h (j) : (∑ i, W4 (u i) (star (u i)) (v j) (star (v j)) P) =
      ∑ a, W (gram u u a) (fun b => W2 (v j) (star (v j)) (P a b)) :=
    W2_sum u (fun a b => W2 (v j) (star (v j)) (P a b))
  rw [sum_comm]
  simp_rw [h]
  rw [sum_comm]
  simp only [W_push,W2_sum]
  simp only [W,Finset.smul_sum,smul_smul]

theorem W_Jrow (u : I → E → ℂ) (P Q : E → A) :
    (∑ i, J (W (u i) P) (W (star (u i)) Q)) =
    ∑ a, J (P a) (W (gram u u a) Q) := by
  simp only [J_WL]
  unfold W
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  change (∑ i, u i a • J (P a) (W (star (u i)) Q)) = J (P a) (W (gram u u a) Q)
  rw [← W_row]
  simp only [J,smul_add,sum_add_distrib,mul_sum,sum_mul,smul_mul_assoc,mul_smul_comm]

theorem W3_sum_J (u v : I → E → ℂ) (P : E → E → E → A) (Q : E → A) :
    (∑ i, ∑ j, J (W3 (u i) (star (u i)) (v j) P) (W (star (v j)) Q)) =
    ∑ a, ∑ b, ∑ c, gram u u a b • J (P a b c) (W (gram v v c) Q) := by
  have h (j) : (∑ i, J (W3 (u i) (star (u i)) (v j) P) (W (star (v j)) Q)) =
      ∑ a, W (gram u u a) (fun b => J (W (v j) (P a b)) (W (star (v j)) Q)) := by
    unfold W3 W2
    simp only [J_WL]
    exact W2_sum u (fun a b => W (v j) (fun c => J (P a b c) (W (star (v j)) Q)))
  rw [sum_comm]
  simp_rw [h]
  rw [sum_comm]
  simp only [W_push,W_Jrow]
  simp only [W, Finset.smul_sum]

omit [Algebra ℂ A] in
theorem J_sum (x : A) (y : I → A) :
    J x (∑ i, y i) = ∑ i, J x (y i) := by
  simp only [J,sum_mul,mul_sum,sum_add_distrib]

theorem W2_sum_nested (u v : I → E → ℂ) (O : E → E → A) (X Y : E → A) :
    (∑ i, ∑ j,
      J (W (star (v j)) Y) (J (W2 (u i) (v j) O) (W (star (u i)) X))) =
    ∑ a, ∑ b, J (W (gram v v b) Y) (J (O a b) (W (gram u u a) X)) := by
  have h (j) : (∑ i, J (W (star (v j)) Y)
        (J (W2 (u i) (v j) O) (W (star (u i)) X))) =
      ∑ a, J (W (star (v j)) Y) (J (W (v j) (O a)) (W (gram u u a) X)) := by
    unfold W2
    rw [← J_sum, W_Jrow, J_sum]
  rw [sum_comm]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have h' (j) : J (W (star (v j)) Y) (J (W (v j) (O a)) (W (gram u u a) X)) =
      J (W (v j) (fun b => J (O a b) (W (gram u u a) X))) (W (star (v j)) Y) := by
    rw [J_rev, J_WL]
  simp_rw [h']
  rw [W_Jrow]
  exact sum_congr rfl fun b _ => J_rev _ _

#print axioms W4_sum
#print axioms W3_sum_J
#print axioms W2_sum_nested

end Hubbard.Ward
