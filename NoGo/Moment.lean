module
public import NoGo.Products
@[expose] public section

/-! # The composite polar moment bound, with an unrestricted right orbital

The finite Hilbert–Schmidt argument extends FullDensity.lean, Lemmas F1/F2,
by B. Fauseweh (CC BY 4.0). Here every left factor can be a word in p
arbitrary normalized orbitals. Only a common ball for the left orbitals
enters the uniformity estimate. -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended
open Matrix Finset SpinBasis
open scoped Topology ComplexOrder
variable {Δ R p r m : ℕ} {G : Graph Δ} {t u b w : ℝ}

def overlapWord (f g : Fin p → Orbital G) := dup ((word f)ᴴ * word g)

theorem word_uniform (Δ R p r : ℕ) {t u b w : ℝ} (ht : 0 < t) (hb : 0 < b)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {G : Graph Δ} (C : Couplings G t u b w R) (x z : State G)
      (P Q : Mat (SpinSet G)) (o : Site G) (f g : Fin p → Orbital G),
      G.Bipartite → Canonical (phys C.K C.K C.W) x → overlap z z = 1 →
      deltaE C.K C.W x z ≤ ε → WPolar C.K C.W x z P Q →
      (∀ a, OnBall o r (f a)) → (∀ a, OnBall o r (g a)) →
      tau (blockPlus z P Q) (blockMinus z P Q) (overlapWord f g) (overlapWord f g) ≤ δ := by
  let Good := fun (G : Graph Δ) (A : Mat (Doubling G)) =>
    ∃ (o : Site G) (f g : Fin p → Orbital G), (∀ a, OnBall o r (f a)) ∧
      (∀ a, OnBall o r (g a)) ∧ A = overlapWord f g
  have hshort {L : ℕ → Graph Δ} {A : Blocks L} (h : ∀ n, Good (L n) (A n)) : ShortPoly L A := by
    choose o f g hf hg he using h
    rw [show A = (fun n => overlapWord (f n) (g n)) from funext he]
    exact word_short (o:=o) (f:=f) (g:=g) hf hg
  obtain ⟨ε,hε,hh⟩ := polar_uniform Δ R (u:=u) (w:=w) ht hb Good hshort hd
  exact ⟨ε,hε,fun C x z P Q o f g he hg hz hE hp hf hg' =>
    hh C x z P Q _ he hg hz hE hp ⟨o,f,g,hf,hg',rfl⟩⟩

def mag (f : Fin p → Orbital G) (X : Mat (SpinSet G)) := word f * X * (word f)ᴴ

def meanMag (f : Fin m → Fin p → Orbital G) (X : Mat (SpinSet G)) :=
  (m:ℂ)⁻¹ • ∑ i, mag (f i) X

def average (A : Fin m → Op G) : Op G := (m:ℂ)⁻¹ • ∑ i, A i

lemma mean_ph (f : Fin m → Fin p → Orbital G) (z : State G) :
    adjusted (average (fun i => spinWord (f i)) z) = meanMag f (adjusted z) := by
  simp only [average,meanMag,mag,LinearMap.smul_apply,LinearMap.sum_apply,
    adjusted_smul,adjusted_sum,spinWord_ph]

lemma mag_inner (f g : Fin p → Orbital G) (X : Mat (SpinSet G)) :
    ip (mag f X) (mag g X) = tau X X ((word f)ᴴ * word g) ((word f)ᴴ * word g) := by
  have hh := ip_sandwich (word f)ᴴ X (mag g X)
  rw [conjTranspose_conjTranspose,sandwich_apply,sandwich_apply] at hh
  change ip (word f * X * (word f)ᴴ) (mag g X) = _
  rw [← hh]
  simp only [mag,tau,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

lemma mag_tau (f g : Fin p → Orbital G) (z : State G) (P Q : Mat (SpinSet G)) :
    tau (blockPlus z P Q) (blockMinus z P Q) (overlapWord f g) (overlapWord f g) =
    ip (mag f P) (mag g P) + ip (mag f Q) (mag g Q) -
      2 * ip (mag f (adjusted z)) (mag g (adjusted z)) := by
  rw [blockPlus,blockMinus,overlapWord,tau_dup,mag_inner,mag_inner,mag_inner]
  rfl

lemma mean_ip (f : Fin m → Fin p → Orbital G) (A X : Mat (SpinSet G)) :
    ip A (meanMag f X) = (m:ℝ)⁻¹ * ∑ i, ip A (mag (f i) X) := by
  rw [meanMag,← Complex.ofReal_natCast,← Complex.ofReal_inv,ip_smul,ip_sum]

lemma mean_square (f : Fin m → Fin p → Orbital G) (X : Mat (SpinSet G)) :
    ip (meanMag f X) (meanMag f X) =
    (m:ℝ)⁻¹ * ((m:ℝ)⁻¹ * ∑ i, ∑ j, ip (mag (f i) X) (mag (f j) X)) := by
  rw [mean_ip]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [ip_comm,mean_ip]

/-- Exact identity (8), before the low-excess limit. -/
theorem moment_identity (f : Fin m → Fin p → Orbital G) (z : State G)
    (P Q : Mat (SpinSet G)) :
    ip (meanMag f P) (meanMag f P) + ip (meanMag f Q) (meanMag f Q) -
      2 * dotR (average (fun i => spinWord (f i)) z) (average (fun i => spinWord (f i)) z) =
    1 / (m:ℝ)^2 * ∑ i, ∑ j, tau (blockPlus z P Q) (blockMinus z P Q)
      (overlapWord (f i) (f j)) (overlapWord (f i) (f j)) := by
  rw [← adjusted_ip,mean_ph]
  simp only [mean_square,mag_tau,sum_sub_distrib,sum_add_distrib,← mul_sum]
  ring


/-- Quartic estimate (7), valid before any locality input. -/
theorem moment_lower {K : Mat (Site G)} {W : Matrix (Site G) (Site G) ℝ}
    {x z : State G} {P Q : Mat (SpinSet G)} (hp : WPolar K W x z P Q)
    (hm : 0 < m) (f g : Fin m → Fin p → Orbital G) (c : Fin m → ℂ)
    (hc : ∀ i, ‖c i‖ ≤ 1) (hg : ∀ i a, (∑ j, ‖g i a j‖^2) ≤ 1) :
    ‖overlap z (average (fun i => c i • channelWord (f i) (g i)) z)‖^4 ≤
      ip (meanMag f P) (meanMag f P) := by
  let v := fun i => c i * overlap z (channelWord (f i) (g i) z)
  have ha (i : Fin m) : ‖v i‖^2 ≤ ip P (mag (f i) P) := by
    unfold v
    rw [norm_mul]
    exact (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (hc i)) 2).trans
      (channel_estimate hp _ _ (hg i))
  have hh : ‖(m:ℂ)⁻¹ * ∑ i, v i‖^2 ≤ ip P (meanMag f P) := by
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
  simp only [average,LinearMap.smul_apply,LinearMap.sum_apply,ov_smul,ov_sum]
  rw [show 4 = 2*2 from rfl,pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) hh 2).trans
    ((ip_cauchy _ _).trans_eq (by rw [hp.hp1,one_mul]))

/-- The bound is uniform in the graph, in all normalized coefficients, in
the unrestricted right orbitals, and even in the number of summands when
the left orbitals all stay inside the specified ball. -/
theorem moment_uniform (Δ R p r : ℕ) {t u b w : ℝ} (ht : 0 < t) (hb : 0 < b)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {G : Graph Δ} (C : Couplings G t u b w R)
      (x z : State G) (o : Site G) {m : ℕ} (_ : 0 < m)
      (f g : Fin m → Fin p → Orbital G) (c : Fin m → ℂ),
      G.Bipartite → Canonical (phys C.K C.K C.W) x → overlap z z = 1 →
      deltaE C.K C.W x z ≤ ε → (∀ i a, OnBall o r (f i a)) →
      (∀ i a, (∑ j, ‖g i a j‖^2) ≤ 1) → (∀ i, ‖c i‖ ≤ 1) →
      ‖overlap z (average (fun i => c i • channelWord (f i) (g i)) z)‖^4 ≤
        2 * dotR (average (fun i => spinWord (f i)) z)
          (average (fun i => spinWord (f i)) z) + δ := by
  obtain ⟨ε,hε,hh⟩ := word_uniform Δ R p r (u:=u) (w:=w) ht hb hd
  refine ⟨ε,hε,?_⟩
  intro G C x z o m hm f g c he hg hz hE hf hg' hc
  obtain ⟨P,Q,hp⟩ := wpolar he C.kzero C.kHerm (psd_of_gap hb.le C.wGap) x hz
  have hbound : (∑ i, ∑ j, tau (blockPlus z P Q) (blockMinus z P Q)
      (overlapWord (f i) (f j)) (overlapWord (f i) (f j))) ≤ (m:ℝ)^2 * δ := by
    refine (sum_le_sum (fun i _ => sum_le_sum (fun j _ =>
      hh C x z P Q o (f i) (f j) he hg hz hE hp (hf i) (hf j)))).trans ?_
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by ring)
  have h := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 1/(m:ℝ)^2)
  rw [← moment_identity] at h
  have hm' : (m:ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  rw [← mul_assoc,one_div,inv_mul_cancel₀ (pow_ne_zero _ hm'),one_mul] at h
  exact (moment_lower hp hm f g c hc hg').trans (by linarith only [h,ip_nonneg (meanMag f Q)])

end Hubbard.GraphPair.Reflect.Extended
