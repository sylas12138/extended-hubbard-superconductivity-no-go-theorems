module
public import NoGo.TripletSynthesis
@[expose] public section

/-!
# From uniform low-energy means to strong segment decay and Gram eigenvalues

The measured state may mix particle numbers. The total excitation budget
and the support radius, not volume-density estimates, control the error.
The proof works for any local family closed under complex weights of
modulus at most one. It also applies to a fixed spin component.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset Measurement
variable {Δ r R m : ℕ} {G : Graph Δ} {l u b w : ℝ}

lemma real_square_le (A : Op G) (z : State G) :
    dotR (A z) (A z) ≤ 2 * (axisVar (quadrature false A) z +
      axisVar (quadrature true A) z + ‖expect A z‖^2) := by
  have he : A = quadrature false A + Complex.I • quadrature true A := by
    simp only [quadrature,ite_true,ite_false,Bool.false_eq_true,smul_smul]
    rw [← mul_div_assoc,mul_neg,Complex.I_mul_I,neg_neg]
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
  rw [← quad_norm,Fintype.sum_bool]
  unfold axisVar
  linarith only [hb]

lemma line_quadrature (F : Site G → Op G) (q : Bool) (m : ℕ) (i : Site G) :
    lineOp (fun j => quadrature q (F j)) m i = quadrature q (lineOp F m i) :=
  (quadrature_average q (fun j : Fin m => F (lineSite i j))).symm

lemma abs_quadrature (q : Bool) (A : Op G) (z : State G) :
    |dotR z (quadrature q A z)| ≤ ‖expect A z‖ := by
  rw [quadrature_mean]
  split
  · exact Complex.abs_im_le_norm _
  · exact Complex.abs_re_le_norm _

lemma cost_threshold (Δ R r : ℕ) (u w : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ {m : ℕ}, N ≤ m → 0 < m ∧ cost Δ R r u w / m ≤ η := by
  obtain ⟨N,hN⟩ := exists_nat_gt (cost Δ R r u w / η)
  refine ⟨N+1,?_⟩
  intro m hm
  have hp : 0 < m := by omega
  refine ⟨hp,?_⟩
  rw [div_le_iff₀ (Nat.cast_pos.mpr hp),mul_comm η]
  exact ((div_lt_iff₀ hη).mp (hN.trans_le (Nat.cast_le.mpr (by omega : N ≤ m)))).le

/-- A variance which persists would produce a low-energy state with a
large mean. Here we use the actual positive measurement outcome. -/
lemma variance_transfer (C : Couplings G l u b w R) (hb : 0 < b)
    (he : G.Bipartite) {x z : State G} (hg : Canonical (phys C.K C.K C.W) x)
    (hz : overlap z z = 1) (i : Site G) {F : Site G → Op G}
    (hf : ∀ i, LocalUnit i r (F i)) (hm : 0 < m) (hmG : m ≤ G.n) (q : Bool)
    {η e : ℝ} (hη : 0 < η) (hE : deltaE C.K C.W x z ≤ e/8)
    (hc : cost Δ R r u w / m ≤ e/8)
    (hsmall : ∀ y : State G, overlap y y = 1 → deltaE C.K C.W x y ≤ e →
       ‖expect (lineOp F m i) y‖ < η) :
    axisVar (quadrature q (lineOp F m i)) z ≤ 8*η := by
  let A := fun j => quadrature q (F j)
  have hu (j) : LocalUnit j r (A j) := (hf j).real q
  have hs := symm_line A (fun _ => quadrature_symm _ _) m i
  have hh := contract_of_bound (line_bound hu hm i)
  obtain ⟨p,t,y,y',hp,ht,hpt,hy,hy',_,_,hplus,_,test⟩ :=
    outcomes hs hh hz (mean_bound hh hz)
  have h0 := div_nonneg (cost_nonneg Δ R r u w) (Nat.cast_nonneg (α:=ℝ) m)
  have hsymm := phys_symm C.kHerm C.kHerm (psd_of_gap hb.le C.wGap).isHermitian
  have hcost := test _ _ h0 hsymm (local_double C A A hu hu hm hmG i)
  have hyE := (energy_both C hb he hg hy hy' hp ht hpt (z:=z) (e:=cost Δ R r u w / m)
    (hcost.trans (by linarith only [h0]))).1
  have hE' : deltaE C.K C.W x y ≤ e := by linarith only [hyE,hE,hc]
  have he' : 0 ≤ e := by linarith only [h0,hc]
  have hzy := (abs_lt.mp ((abs_quadrature q _ y).trans_lt (hsmall y hy hE'))).2
  have hzz := (abs_lt.mp ((abs_quadrature q _ z).trans_lt
    (hsmall z hz (by linarith only [he',hE])))).1
  unfold A at hplus
  rw [line_quadrature] at hplus
  have hs' := mul_le_mul_of_nonneg_left
    (show dotR y (quadrature q (lineOp F m i) y) - dotR z (quadrature q (lineOp F m i) z) ≤
      2*η by linarith only [hzy,hzz]) (show 0 ≤ p by linarith only [hp])
  linarith only [hs',hplus,mul_le_mul_of_nonneg_right
    (show p ≤ 1 by linarith only [ht,hpt]) hη.le]

structure Law (Δ r : ℕ) where
  allows : (G : Graph Δ) → Site G → Op G → Prop
  loc : ∀ {G : Graph Δ} {i : Site G} {A : Op G}, allows G i A → LocalUnit i r A
  scale : ∀ {G : Graph Δ} {i : Site G} {A : Op G} {c : ℂ}, allows G i A →
    ‖c‖ ≤ 1 → allows G i (c • A)

namespace Law
variable (P : Law Δ r)

def tag : Tags Δ := fun G i => {A : Op G // P.allows G i A}
def X : (context P.tag).Ops := fun e => e.2.2.val

def QuietMeans (R : ℕ) (l u b w : ℝ) :=
  Small R l u b w P.X

lemma real_small (hp : P.QuietMeans R l u b w) {σ : ℝ} (hσ : 0 < σ) :
    ∃ N : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ {G : Graph Δ} (C : Couplings G l u b w R)
      (x z : State G) (i : Site G) (F : Site G → Op G) {m : ℕ}, (∀ j, P.allows G j (F j)) →
      N ≤ m → m ≤ G.n → G.Bipartite → Canonical (phys C.K C.K C.W) x →
      overlap z z = 1 → deltaE C.K C.W x z ≤ ε → dotR z (lineOp F m i z) < σ := by
  obtain ⟨N,ε,hε,h⟩ := hp σ hσ
  exact ⟨N,ε,hε,fun C x z i F _ hf hm hG he hg hz hx =>
    h C x z i (fun j => ⟨F j,hf j⟩) hm hG he hg hz hx⟩

lemma norm_small (hp : P.QuietMeans R l u b w) {σ : ℝ} (hσ : 0 < σ) :
    ∃ N : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ {G : Graph Δ} (C : Couplings G l u b w R)
      (x z : State G) (i : Site G) (F : Site G → Op G) {m : ℕ}, (∀ j, P.allows G j (F j)) →
      N ≤ m → m ≤ G.n → G.Bipartite → Canonical (phys C.K C.K C.W) x →
      overlap z z = 1 → deltaE C.K C.W x z ≤ ε → ‖expect (lineOp F m i) z‖ < σ := by
  obtain ⟨N,ε,hε,h⟩ := P.real_small hp hσ
  refine ⟨N,ε,hε,?_⟩
  intro G C x z i F m hf hm hG he hg hz hx
  obtain ⟨c,hc,hc'⟩ := magnetic_phase (expect (lineOp F m i) z)
  have H := h C x z i (fun j => star c • F j)
    (fun j => P.scale (hf j) (by rw [norm_star,hc])) hm hG he hg hz hx
  have heq : lineOp (fun j => star c • F j) m i = star c • lineOp F m i := by
    rw [lineOp,lineOp,← Finset.smul_sum,smul_comm]
  rw [← hc']
  rw [heq,LinearMap.smul_apply,dotR,ov_smul] at H
  exact H

theorem strong (hp : P.QuietMeans R l u b w) (hb : 0 < b) {σ : ℝ} (hσ : 0 < σ) :
    ∃ N : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ {G : Graph Δ} (C : Couplings G l u b w R)
      (x z : State G) (i : Site G) (F : Site G → Op G) {m : ℕ}, (∀ j, P.allows G j (F j)) →
      N ≤ m → m ≤ G.n → G.Bipartite → Canonical (phys C.K C.K C.W) x →
      overlap z z = 1 → deltaE C.K C.W x z ≤ ε →
      dotR (lineOp F m i z) (lineOp F m i z) < σ := by
  let η := min 1 (σ/40)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨N,e,he,hh⟩ := P.norm_small hp hη
  obtain ⟨M,hM⟩ := cost_threshold Δ R r u w (show 0 < e/8 by positivity)
  refine ⟨max M N,e/8,by positivity,?_⟩
  intro G C x z i F m hf hm hG hB hg hz hx
  obtain ⟨hm',hc⟩ := hM (max_le_iff.mp hm).1
  have huv := fun y => hh C x y i F hf (max_le_iff.mp hm).2 hG hB hg
  have ha := fun q => variance_transfer C hb hB hg hz i (fun j => P.loc (hf j))
    hm' hG q hη hx hc huv
  have hn := huv z hz (hx.trans (by linarith only [he]))
  have ht : ‖expect (lineOp F m i) z‖^2 ≤ η :=
    (pow_le_pow_left₀ (norm_nonneg _) hn.le 2).trans
      (by rw [sq]; exact mul_le_of_le_one_right hη.le (min_le_left _ _))
  linarith only [real_square_le (lineOp F m i) z, ha true, ha false, ht,
    show η ≤ σ/40 from min_le_right _ _, hσ]

theorem weight (hp : P.QuietMeans R l u b w) (hb : 0 < b) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x v : State G)
      (F : Site G → Op G), N ≤ G.n → G.Bipartite → Canonical (phys C.K C.K C.W) x →
      overlap v v = 1 → (∀ j, P.allows G j (F j)) →
      (∑ i, ‖overlap v (F i x)‖^2) < ρ * G.n := by
  obtain ⟨N,e,he,hh⟩ := P.strong hp hb (σ:=ρ^2) (by positivity)
  refine ⟨N,?_⟩
  intro G C x v F hG hB hg hv hf
  let c := fun i => star (overlap v (F i x))
  have hc (i) : ‖c i‖ ≤ 1 := by
    unfold c
    rw [norm_star]
    exact ov_unit_bound (normalized_dot hv).le
      (((contract_of_bound (P.loc (hf i)).bnd) x).trans (normalized_dot hg.1.1).le)
  let A := fun i => c i • F i
  have h := hh C x x ⟨0,G.pos⟩ A (fun i => P.scale (hf i) (hc i)) hG le_rfl hB hg hg.1.1
    (by rw [deltaE,sub_self]; exact he.le)
  rw [whole_line,← length_sq] at h
  have ht : dotR v (whole A x) = (G.n:ℝ)⁻¹ * ∑ i, ‖overlap v (F i x)‖^2 := by
    rw [whole,LinearMap.smul_apply,LinearMap.sum_apply,← Complex.ofReal_natCast,
      ← Complex.ofReal_inv,dotR_rmul,dotR_sum]
    congr 1
    refine sum_congr rfl (fun i _ => ?_)
    simp only [A,c,LinearMap.smul_apply,dotR,ov_smul,Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have ht' := dot_le_length v (whole A x)
  rw [length_one hv,one_mul] at ht'
  have hlt : stateLength (whole A x) < ρ := by nlinarith only [h,hρ]
  have hl' := ht'.trans_lt hlt
  rw [ht,inv_mul_lt_iff₀ (Nat.cast_pos.mpr G.pos),mul_comm (G.n:ℝ)] at hl'
  exact hl'

theorem gram_small (hp : P.QuietMeans R l u b w) (hb : 0 < b) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x : State G)
      (F : Site G → Op G), N ≤ G.n → G.Bipartite → Canonical (phys C.K C.K C.W) x →
      (∀ j, P.allows G j (F j)) → 0 ≤ occupation F x ∧ occupation F x / G.n < ρ := by
  obtain ⟨N,hN⟩ := P.weight hp hb hρ
  refine ⟨N,?_⟩
  intro G C x F hG hB hg hf
  obtain ⟨hn,v,hv,hu⟩ := gram_dual_majorant F (sites_nonempty G) x
  exact ⟨hn,(div_lt_iff₀ (Nat.cast_pos.mpr G.pos)).mpr (hu.trans_lt (hN C x v F hG hB hg hv hf))⟩

#print axioms strong
#print axioms gram_small
end Law
end Hubbard.GraphPair.Reflect.Extended.Triplet
