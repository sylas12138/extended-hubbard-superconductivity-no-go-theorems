module
public import NoGo.TripletPH
@[expose] public section

/-!
# PR 110 §3 and §6. A common quartic estimate for mixed and same-spin probes

We extend the trace proof in `NoGo.Moment` (which credits B. Fauseweh,
FullDensity.lean F1/F2, CC BY 4.0). The left word may contain annihilators
and creators, while the right action is any contraction. Putting a bounded
scalar coefficient outside the left word permits a normalized, unweighted
reflected probe even at sites where the original weight vanishes.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Matrix Finset SpinBasis
open scoped Topology ComplexOrder
variable {Δ R p r m : ℕ} {G : Graph Δ} {t u b w : ℝ}

def LeftWord (A : Op G) (L : Mat (SpinSet G)) : Prop :=
  ∃ (c : ℂ) (B : Op G) (D : Mat (SpinSet G)), ‖c‖ ≤ 1 ∧
    MatContract D ∧ Action B L D ∧ A = c • B

def mixMag (s : Fin p → Bool) (f : Fin p → Orbital G) (X : Mat (SpinSet G)) :=
  mixed s f * X * (mixed s f)ᴴ

def mixAvg (s : Fin p → Bool) (f : Fin m → Fin p → Orbital G) (X : Mat (SpinSet G)) :=
  (m:ℂ)⁻¹ • ∑ i, mixMag s (f i) X

lemma avg_ph (s : Fin p → Bool) (f : Fin m → Fin p → Orbital G) (z : State G)
    {B : Fin m → Op G} (hb : ∀ i, Action (B i) (mixed s (f i)) (mixed s (f i))ᴴ) :
    adjusted (average B z) = mixAvg s f (adjusted z) := by
  simp only [average,mixAvg,mixMag,LinearMap.smul_apply,LinearMap.sum_apply,
    adjusted_smul,adjusted_sum,fun i => hb i z]

lemma mag_inner (s : Fin p → Bool) (f g : Fin p → Orbital G) (X : Mat (SpinSet G)) :
    ip (mixMag s f X) (mixMag s g X) =
      tau X X ((mixed s f)ᴴ * mixed s g) ((mixed s f)ᴴ * mixed s g) := by
  have hh := ip_sandwich (mixed s f)ᴴ X (mixMag s g X)
  rw [conjTranspose_conjTranspose,sandwich_apply,sandwich_apply] at hh
  change ip (mixed s f * X * (mixed s f)ᴴ) (mixMag s g X) = _
  rw [← hh]
  simp only [mixMag,tau,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

lemma mag_tau (s : Fin p → Bool) (f g : Fin p → Orbital G) (z : State G) (P Q : Mat (SpinSet G)) :
    tau (blockPlus z P Q) (blockMinus z P Q) (mixedOverlap s f g) (mixedOverlap s f g) =
    ip (mixMag s f P) (mixMag s g P) + ip (mixMag s f Q) (mixMag s g Q) -
      2 * ip (mixMag s f (adjusted z)) (mixMag s g (adjusted z)) := by
  rw [blockPlus,blockMinus,mixedOverlap,tau_dup,mag_inner,mag_inner,mag_inner]
  rfl

lemma mean_ip (s : Fin p → Bool) (f : Fin m → Fin p → Orbital G) (A X : Mat (SpinSet G)) :
    ip A (mixAvg s f X) = (m:ℝ)⁻¹ * ∑ i, ip A (mixMag s (f i) X) := by
  rw [mixAvg,← Complex.ofReal_natCast,← Complex.ofReal_inv,ip_smul,ip_sum]

lemma mean_square (s : Fin p → Bool) (f : Fin m → Fin p → Orbital G) (X : Mat (SpinSet G)) :
    ip (mixAvg s f X) (mixAvg s f X) =
    (m:ℝ)⁻¹ * ((m:ℝ)⁻¹ * ∑ i, ∑ j, ip (mixMag s (f i) X) (mixMag s (f j) X)) := by
  rw [mean_ip]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [ip_comm,mean_ip]

theorem mixed_identity (s : Fin p → Bool) (f : Fin m → Fin p → Orbital G) (z : State G)
    (P Q : Mat (SpinSet G)) {B : Fin m → Op G}
    (hb : ∀ i, Action (B i) (mixed s (f i)) (mixed s (f i))ᴴ) :
    ip (mixAvg s f P) (mixAvg s f P) + ip (mixAvg s f Q) (mixAvg s f Q) -
      2 * dotR (average B z) (average B z) =
    1 / (m:ℝ)^2 * ∑ i, ∑ j, tau (blockPlus z P Q) (blockMinus z P Q)
      (mixedOverlap s (f i) (f j)) (mixedOverlap s (f i) (f j)) := by
  rw [← adjusted_ip,avg_ph s f z hb]
  simp only [mean_square,mag_tau,sum_sub_distrib,sum_add_distrib,← mul_sum]
  ring

theorem mixed_lower {K : Mat (Site G)} {W : Matrix (Site G) (Site G) ℝ}
    {x z : State G} {P Q : Mat (SpinSet G)} (hp : WPolar K W x z P Q)
    (hm : 0 < m) (s : Fin p → Bool) (f : Fin m → Fin p → Orbital G)
    {A : Fin m → Op G} (hA : ∀ i, LeftWord (A i) (mixed s (f i))) :
    ‖expect (average A) z‖^4 ≤ ip (mixAvg s f P) (mixAvg s f P) := by
  let v := fun i => overlap z (A i z)
  have ha (i : Fin m) : ‖v i‖^2 ≤ ip P (mixMag s (f i) P) := by
    obtain ⟨c,B,D,hc,hd,he,hv⟩ := hA i
    unfold v
    rw [hv,LinearMap.smul_apply,ov_smul,norm_mul]
    refine (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) hc) 2).trans ?_
    rw [← adjusted_overlap,he z]
    exact reflect_contract hp.factors hp.hq1 _ _ hd
  have hh : ‖(m:ℂ)⁻¹ * ∑ i, v i‖^2 ≤ ip P (mixAvg s f P) := by
    rw [norm_mul,norm_inv,Complex.norm_natCast,mean_ip]
    refine (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (norm_sum_le univ _) (by positivity)) 2).trans ?_
    have hsum := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun i => ‖v i‖)
    rw [card_univ,Fintype.card_fin] at hsum
    have hn : (m:ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans ?_
    rw [sq,mul_assoc,← mul_assoc (m:ℝ)⁻¹ (m:ℝ),inv_mul_cancel₀ hn,one_mul]
    exact mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => ha i)) (by positivity)
  simp only [expect,average,LinearMap.smul_apply,LinearMap.sum_apply,ov_smul,ov_sum]
  rw [show 4 = 2*2 from rfl,pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) hh 2).trans
    ((ip_cauchy _ _).trans_eq (by rw [hp.hp1,one_mul]))

theorem quartic_uniform (Δ R r : ℕ) (s : Fin p → Bool) {t u b w : ℝ}
    (ht : 0 < t) (hb : 0 < b) {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {G : Graph Δ} (C : Couplings G t u b w R)
      (x z : State G) (o : Site G) {m : ℕ} (_ : 0 < m)
      (f : Fin m → Fin p → Orbital G) (A B : Fin m → Op G),
      G.Bipartite → Canonical (phys C.K C.K C.W) x → overlap z z = 1 →
      deltaE C.K C.W x z ≤ ε → (∀ i a, OnBall o r (f i a)) →
      (∀ i, LeftWord (A i) (mixed s (f i))) →
      (∀ i, Action (B i) (mixed s (f i)) (mixed s (f i))ᴴ) →
      ‖expect (average A) z‖^4 ≤ 2 * dotR (average B z) (average B z) + δ := by
  obtain ⟨ε,hε,hh⟩ := mixed_uniform Δ R r s (u:=u) (w:=w) ht hb hd
  refine ⟨ε,hε,?_⟩
  intro G C x z o m hm f A B he hg hz hE hf hA hB
  obtain ⟨P,Q,hp⟩ := wpolar he C.kzero C.kHerm (psd_of_gap hb.le C.wGap) x hz
  have hbound : (∑ i, ∑ j, tau (blockPlus z P Q) (blockMinus z P Q)
      (mixedOverlap s (f i) (f j)) (mixedOverlap s (f i) (f j))) ≤ (m:ℝ)^2 * δ := by
    refine (sum_le_sum (fun i _ => sum_le_sum (fun j _ =>
      hh C x z P Q o (f i) (f j) he hg hz hE hp (hf i) (hf j)))).trans ?_
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by ring)
  have h := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 1/(m:ℝ)^2)
  rw [← mixed_identity s f z P Q hB] at h
  have hm' : (m:ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  rw [← mul_assoc,one_div,inv_mul_cancel₀ (pow_ne_zero _ hm'),one_mul] at h
  exact (mixed_lower hp hm s f hA).trans (by linarith only [h,ip_nonneg (mixAvg s f Q)])

#print axioms quartic_uniform
end Hubbard.GraphPair.Reflect.Extended.Triplet
