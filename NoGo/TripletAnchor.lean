module
public import NoGo.TripletSquare
@[expose] public section
/-! # Pairwise algebra of the actual remote-anchor operators -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound Measurement
open scoped ComplexOrder Matrix
variable {Δ : ℕ} {G : Graph Δ} {ι κ : Type} [Fintype ι] [Fintype κ]

lemma anticommutes_bilinear {a b c : Op G}
    (h : a*b = -(b*a)) (k : a*c = -(c*a)) : Commute a (b*c) := by
  show a * (b*c) = b*c*a
  rw [← mul_assoc,h,Pseudospin.nmOp,mul_assoc,k,Pseudospin.mnOp,neg_neg,mul_assoc]

lemma ann_anti (a b : Mode G) : ann a * ann b = -(ann b * ann a) := by
  by_cases he : a = b
  · simp [he,ann_nil]
  · exact ann_ann a b he

lemma lower_anti (e : ι → Mode G) (z : ι → ℂ) (A : Op G)
    (h : ∀ i, ann (e i) * A = -(A * ann (e i))) :
    lower e z * A = -(A * lower e z) := by
  simp only [lower,sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,h,smul_neg,sum_neg_distrib]

lemma ann_lower_anti (a : Mode G) (e : ι → Mode G) (z : ι → ℂ) :
    ann a * lower e z = -(lower e z * ann a) := by
  rw [lower_anti e z (ann a) (fun i => ann_anti _ _),neg_neg]

lemma ann_upper_anti (a : Mode G) (e : ι → Mode G) (z : ι → ℂ) (h : ∀ i, a ≠ e i) :
    ann a * upper e z = -(upper e z * ann a) := by
  have ht (i : ι) := ann_cre a (e i) (h i)
  simp only [upper,sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,ht,smul_neg,sum_neg_distrib]

lemma anchor_comm {K B : ℕ} {o : Site G} (s t : Spin)
    (Q : Matrix (Exterior K B o) (Fin K) ℂ) (i j : Fin K) :
    Commute (anchorPair s t Q i) (anchorPair s t Q j) := by
  unfold anchorPair
  apply Commute.mul_left
  · exact anticommutes_bilinear
      (lower_anti _ _ _ (fun _ => ann_lower_anti _ _ _))
      (lower_anti _ _ _ (fun _ => ann_anti _ _))
  · exact anticommutes_bilinear (ann_lower_anti _ _ _) (ann_anti _ _)

lemma anchor_nil {K B : ℕ} {o : Site G} (s t : Spin)
    (Q : Matrix (Exterior K B o) (Fin K) ℂ) (i : Fin K) :
    anchorPair s t Q i * anchorPair s t Q i = 0 := by
  unfold anchorPair
  rw [mul_assoc,← mul_assoc (ann _),ann_lower_anti,Pseudospin.nmOp,mul_assoc _ (ann _) (ann _),
    ann_nil,mul_zero,neg_zero,mul_zero]

lemma remote_ne {K B : ℕ} {o : Site G} (s t : Spin) (i : Fin K) (a : Exterior K B o) :
    (lineSite o i,s) ≠ (a.val,t) := by
  intro h
  have he : lineSite o i = a.val := congrArg Prod.fst h
  exact (mem_filter.mp a.property).2 i (mem_ball.mpr (he ▸ Near.refl B _))

lemma anchor_dag_comm {K B : ℕ} {o : Site G} (s t : Spin)
    (Q : Matrix (Exterior K B o) (Fin K) ℂ) (hQ : Qᴴ * Q = 1)
    (hK : K ≤ G.n) (i j : Fin K) (hij : i ≠ j) :
    Commute (anchorPair s t Q i) (dag (anchorPair s t Q j)) := by
  let e (a : Exterior K B o) : Mode G := (a.val,t)
  have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg Prod.fst h)
  have ha : (lineSite o i,s) ≠ (lineSite o j,s) := fun h =>
    hij (lineSite_inj hK o (congrArg Prod.fst h))
  have hb := partner_car he Q hQ i j
  rw [ite_eq_right hij] at hb
  have hd (z : Exterior K B o → ℂ) : dag (lower e z) = upper e z :=
    dag_unique (lower_adj _ _)
  unfold anchorPair
  rw [dag_mul,dag_ann,hd]
  apply Commute.mul_left
  · exact anticommutes_bilinear (lower_anti e _ _ (fun a =>
      ann_cre _ _ (Ne.symm (remote_ne s t j a)))) (eq_neg_of_add_eq_zero_left hb)
  · exact anticommutes_bilinear (ann_cre _ _ ha)
      (ann_upper_anti _ e _ (fun a => remote_ne s t i a))

lemma anchor_bound {K B : ℕ} {o : Site G} (s t : Spin)
    (Q : Matrix (Exterior K B o) (Fin K) ℂ) (hQ : Qᴴ * Q = 1) (i : Fin K) :
    OpBound (anchorPair s t Q i) 1 := by
  let e (a : Exterior K B o) : Mode G := (a.val,t)
  have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg Prod.fst h)
  have h : ∑ a, ‖star (Q a i)‖^2 ≤ 1 := by
    simp only [norm_star,← col_dot Q i,hQ,Matrix.one_apply_eq,Complex.one_re,le_refl]
  exact ((unit (lower_contract he h)).mul (unit (ann_contract _)) zero_le_one).mono (by norm_num)

/-- Works on *any* nonempty subset of anchors represented by an injection. -/
theorem anchor_square [Nonempty ι] {K B : ℕ} {o : Site G} (s t : Spin)
    (Q : Matrix (Exterior K B o) (Fin K) ℂ) (hQ : Qᴴ * Q = 1)
    (hK : K ≤ G.n) (x : State G) (hx : overlap x x = 1)
    (e : ι ↪ Fin K) :
    let A := pairMean (fun j => anchorPair s t Q (e j))
    dotR (A x) (A x) ^ 2 - 2 / Fintype.card ι ≤ dotR (A (A x)) (A (A x)) :=
  mean_square_survives _ (fun _ => anchor_bound s t Q hQ _)
    (fun i j hij => anchor_dag_comm s t Q hQ hK (e i) (e j) (e.injective.ne hij)) x hx
#print axioms anchor_comm
#print axioms anchor_nil
#print axioms anchor_dag_comm
#print axioms anchor_square
end Hubbard.GraphPair.Reflect.Extended.Triplet
