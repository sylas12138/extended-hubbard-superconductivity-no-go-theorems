module
public import NoGo.Covariance
public import NoGo.Upstream
@[expose] public section
/-! # Hermitian components of arbitrary composite operators and their variance -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended
open Matrix Finset SpinBound
open scoped ComplexOrder
variable {Δ p m : ℕ} {G : Graph Δ} {A B : Op G}

def dag (A : Op G) : Op G := (LinearMap.toMatrix' A)ᴴ.mulVecLin

lemma dag_ov (A : Op G) (x y : State G) : overlap (A x) y = overlap x (dag A y) := by
  change (star (A x)) ⬝ᵥ y = (star x) ⬝ᵥ (LinearMap.toMatrix' A)ᴴ *ᵥ y
  rw [← LinearMap.toMatrix'_mulVec A x,star_mulVec,dotProduct_mulVec]

lemma dag_unique {B : Op G} (h : ∀ x y, overlap (A x) y = overlap x (B y)) : dag A = B := by
  apply LinearMap.ext
  intro y
  by_contra hn
  have ht := dotR_pos (sub_ne_zero.mpr hn)
  rw [dotR,ov_sub,← dag_ov,h,sub_self] at ht
  exact lt_irrefl _ ht

lemma dag_dag (A : Op G) : dag (dag A) = A := by
  apply dag_unique
  intro x y
  rw [← ov_flip,← dag_ov,ov_flip]

lemma dag_adj (A : Op G) : Cost.Adj A (dag A) := by
  intro x y
  rw [dotR_comm x,dotR,dotR,← dag_ov]

lemma dag_mul (A B : Op G) : dag (A*B) = dag B * dag A := by
  apply dag_unique
  intro x y
  rw [mul_apply_eq_comp,mul_apply_eq_comp,dag_ov,dag_ov]

lemma dag_add (A B : Op G) : dag (A+B) = dag A + dag B := by
  apply dag_unique
  intro x y
  rw [LinearMap.add_apply,LinearMap.add_apply,plus_left,ov_add,dag_ov,dag_ov]

lemma dag_sum {ι : Type} [Fintype ι] (f : ι → Op G) :
    dag (∑ i, f i) = ∑ i, dag (f i) := by
  apply dag_unique
  intro x y
  simp only [LinearMap.sum_apply,ov_sum_left,ov_sum,dag_ov]

lemma dag_smul (c : ℂ) (A : Op G) : dag (c • A) = star c • dag A := by
  apply dag_unique
  intro x y
  rw [LinearMap.smul_apply,LinearMap.smul_apply,ov_smul_left,ov_smul,dag_ov]

lemma dag_ann (i : Mode G) : dag (ann i) = cre i := dag_unique (adj_ann i)
lemma dag_cre (i : Mode G) : dag (cre i) = ann i := dag_unique (adj_cre i)

lemma contract_of_bound (ha : OpBound A 1) : Contract A := by
  intro z
  rw [← length_sq,← length_sq]
  exact pow_le_pow_left₀ (length_nonneg _) ((ha z).trans_eq (one_mul _)) 2

lemma dag_bound {a : ℝ} (h : OpBound A a) (ha : 0 ≤ a) : OpBound (dag A) a :=
  Cost.adj_bound (dag_adj A) ha h

def quadrature (q : Bool) (A : Op G) :=
  if q then (-Complex.I/2) • (A - dag A) else (2:ℂ)⁻¹ • (A + dag A)

lemma quadrature_bound (q : Bool) (h : OpBound A 1) : OpBound (quadrature q A) 1 := by
  have hd := dag_bound h zero_le_one
  cases q
  · exact half h hd
  · exact ((h.sub hd).smul (-Complex.I/2)).mono (by norm_num [norm_div])

lemma quadrature_symm (q : Bool) (A : Op G) :
    ∀ x y, dotR x (quadrature q A y) = dotR y (quadrature q A x) := by
  have he : dag (quadrature q A) = quadrature q A := by
    cases q <;> simp only [quadrature,ite_true,ite_false,Bool.false_eq_true,
      sub_eq_add_neg,← neg_one_smul ℂ (dag _),dag_smul,dag_add,dag_dag,Complex.star_def,
      map_neg,map_one,map_inv₀,map_div₀,Complex.conj_I,map_ofNat] <;> module
  exact fun x y => (dag_adj _ x y).trans (by rw [he])

lemma quadrature_mean (q : Bool) (A : Op G) (z : State G) :
    dotR z (quadrature q A z) =
      if q then (expect A z).im else (expect A z).re := by
  have hd : overlap z (dag A z) = star (overlap z (A z)) := by rw [ov_flip,dag_ov]
  cases q <;> simp [expect,quadrature,dotR,ov_smul,ov_add,ov_sub,hd,Complex.mul_re] <;> ring

lemma quadrature_average (q : Bool) (f : Fin m → Op G) :
    quadrature q (average f) = average (fun i => quadrature q (f i)) := by
  have hs : star ((m:ℂ)⁻¹) = (m:ℂ)⁻¹ := by simp
  cases q <;> simp only [quadrature,average,ite_true,ite_false,Bool.false_eq_true,
    dag_smul,hs,dag_sum,← Finset.smul_sum,
    sum_add_distrib,sum_sub_distrib] <;> module

lemma variance_sum (A : Op G) (z : State G) (hz : expect A z = 0) :
    dotR (A z) (A z) ≤
      2 * (axisVar (quadrature false A) z + axisVar (quadrature true A) z) := by
  have he : A = quadrature false A + Complex.I • quadrature true A := by
    simp only [quadrature,ite_true,ite_false,Bool.false_eq_true,smul_smul]
    rw [← mul_div_assoc, mul_neg, Complex.I_mul_I,neg_neg]
    module
  have hi (x : State G) : dotR (Complex.I • x) (Complex.I • x) = dotR x x := by
    rw [dotR,ov_smul_left,ov_smul,← mul_assoc,Complex.star_def,Complex.conj_I,neg_mul,
      Complex.I_mul_I,neg_neg,one_mul]
    rfl
  have hl (x y : State G) : dotR (x+y) (x+y) ≤ 2 * (dotR x x + dotR y y) := by
    have h := dot_nonneg (x-y)
    simp only [dr_add_left,dotR_add,dr_sub,dot_sub_l] at h ⊢
    linarith
  have hb := hl (quadrature false A z) (Complex.I • quadrature true A z)
  rw [hi,← LinearMap.smul_apply,← LinearMap.add_apply,← he] at hb
  simpa only [axisVar,quadrature_mean,hz,ite_true,ite_false,Bool.false_eq_true,Complex.zero_re,
    Complex.zero_im,zero_pow (show 2 ≠ 0 by decide),sub_zero] using hb


abbrev Components (p : ℕ) := Indices p × Bool

def realSignal (f : Fin m → Fin p → Orbital G) (c : Fin m → ℂ) :=
  quadrature false (segment f c)

def testOp (f : Fin m → Fin p → Orbital G) (j : Components p) :=
  quadrature j.2 (moment f j.1)

lemma component_norm (f : Fin m → Fin p → Orbital G) (z : State G) :
    (∑ j, dotR z (testOp f j z)^2) = tensorNorm f z := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [testOp,Fintype.sum_bool,quadrature_mean,ite_true,ite_false,Bool.false_eq_true,
    means,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

lemma score_identity (a : ℝ) (f : Fin m → Fin p → Orbital G) (c : Fin m → ℂ)
    (z : State G) :
    Measurement.score a (realSignal f c) (testOp f) z =
      (expect (segment f c) z).re + a * tensorNorm f z := by
  rw [Measurement.score,realSignal,quadrature_mean,component_norm]
  rfl

lemma realSignal_mean (f : Fin m → Fin p → Orbital G) (c : Fin m → ℂ)
    (z : State G) : dotR z (realSignal f c z) = (expect (segment f c) z).re :=
  quadrature_mean false _ _

/-- The variance estimate for every fixed positive even charge. The state
on which the measurement is made may be a spin rotation of the original
one. The score, energy and normalization are exactly preserved. -/
theorem force_variance (Δ R p r : ℕ) {t u b w : ℝ} (ht : 0 < t) (hb : 0 < b)
    (hp : 0 < p) {a : ℝ} (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {G : Graph Δ} (C : Couplings G t u b w R)
      (x z : State G) (o : Site G) {m : ℕ} (_ : 0 < m)
      (f : Fin m → Fin p → Orbital G) (c : Fin m → ℂ),
      G.Bipartite → Canonical (phys C.K C.K C.W) x → overlap z z = 1 →
      deltaE C.K C.W x z ≤ ε → (∀ i a, OnBall o r (f i a)) → (∀ i, ‖c i‖ ≤ 1) →
      a ≤ dotR z (realSignal f c z) →
      ∃ (z' : State G) (j : Components p), overlap z' z' = 1 ∧
        deltaE C.K C.W x z' = deltaE C.K C.W x z ∧
        Measurement.score a (realSignal f c) (testOp f) z' =
          Measurement.score a (realSignal f c) (testOp f) z ∧
        a^4/16 ≤ axisVar (testOp f j) z' := by
  obtain ⟨ε,hε,hh⟩ := moment_uniform Δ R p r (u:=u) (w:=w) ht hb
    (δ:=a^4/2) (by positivity)
  refine ⟨ε,hε,?_⟩
  intro G C x z o m hm f c he hg hz hE hf hc hv
  obtain ⟨y,hy,hyE,hys,hyt,hy0⟩ := center_tensor hp f c C.K C.W x z
  have hn : overlap y y = 1 := hy.trans hz
  have hscore : Measurement.score a (realSignal f c) (testOp f) y =
      Measurement.score a (realSignal f c) (testOp f) z := by
    rw [score_identity,score_identity,hys,hyt]
  have hbound : ‖expect (segment f c) y‖^4 ≤
      2 * dotR (moment f (lowest p) y) (moment f (lowest p) y) + a^4/2 :=
    hh C x y o hm f f c he hg hn (hyE.le.trans hE) hf (fun i a => (hf i a).norm) hc
  have hlow : a^4 ≤ ‖expect (segment f c) y‖^4 := by
    rw [hys]
    rw [realSignal_mean] at hv
    exact pow_le_pow_left₀ ha.le (hv.trans (Complex.re_le_norm _)) 4
  have hs := variance_sum (moment f (lowest p)) y hy0
  by_cases h : a^4/16 ≤ axisVar (quadrature false (moment f (lowest p))) y
  · exact ⟨y,(lowest p,false),hn,hyE,hscore,h⟩
  refine ⟨y,(lowest p,true),hn,hyE,hscore,?_⟩
  change a^4/16 ≤ axisVar (quadrature true (moment f (lowest p))) y
  linarith only [hbound,hlow,hs,h]

end Hubbard.GraphPair.Reflect.Extended
