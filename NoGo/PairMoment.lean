module
public import NoGo.PairTrial

@[expose] public section
noncomputable section
namespace Hubbard.GraphPair.Singlet
open Matrix Finset Reflect Reflect.SpinBound Reflect.Extended Cost Rotation SpinBasis
open scoped ComplexOrder
variable {Δ R : ℕ} {t₀ u₀ b₀ w₀ : ℝ} {L : Graph Δ}
variable {x z : State L} {m M : ℕ} {f : Family L}

/- Adapted from B. Fauseweh, FullDensity.lean (CC BY 4.0, see PROVENANCE.md).
   Complex hopping, general density interactions and spin-scalar readout. -/
/-- Lemma F1, second assertion. The set need not be a segment and the
graph need not exceed any additional size threshold. -/
theorem spin_moment_uniform (Δ R : ℕ) {t₀ u₀ b₀ w₀ : ℝ} (ht : 0 < t₀) (hu : 0 < b₀) (m : ℕ) (hm : 0 < m)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {L : Graph Δ} (C : Couplings L t₀ u₀ b₀ w₀ R) (x z : State L) (I : Finset (Site L))
      (P Q : Mat (SpinSet L)), I.card = m →
      (∀ i ∈ I, ∀ j ∈ I, Near (3*(m-1)) i j) →
      L.Bipartite → Canonical (phys C.K C.K C.W) x → overlap z z = 1 → deltaE C.K C.W x z ≤ ε →
      WPolar C.K C.W x z P Q →
      (ip (setMag I P) (setMag I P) + ip (setMag I Q) (setMag I Q))/2 ≤
        dotR (setB I z) (setB I z) + δ := by
  obtain ⟨ε,hε,hlink⟩ := link_uniform Δ R (u:=u₀) (w:=w₀) ht hu (3*(m-1)) (δ:=2*δ) (by positivity)
  refine ⟨ε,hε,?_⟩
  intro L C x z I P Q hI hr he hg hz hx hp
  have hs : (∑ i ∈ I, ∑ j ∈ I,
      tau (blockPlus z P Q) (blockMinus z P Q) (dblLink i j) (dblLink i j)) ≤
      ∑ _ ∈ I, ∑ _ ∈ I, 2*δ :=
    sum_le_sum fun i hi => sum_le_sum fun j hj => hlink C x z P Q i j he hg hz hx hp (hr i hi j hj)
  have h := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (1:ℝ)/(I.card:ℝ)^2)
  rw [← spin_moment] at h
  simp only [sum_const, nsmul_eq_mul, hI] at h
  have hc : (m:ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  rw [show 1 / (m:ℝ)^2 * ((m:ℝ) * ((m:ℝ) * (2*δ))) = 2*δ by field_simp] at h
  linarith only [h]


variable {P Q : Mat (SpinSet L)}

lemma polar_single {C : Couplings L t₀ u₀ b₀ w₀ R} (hp : WPolar C.K C.W x z P Q)
    (i : Site L) (f : Family L) (hf : ∑ j, ‖f i j‖^2 ≤ 1) :
    ‖overlap z (pairOp f 0 1 i z)‖^2 ≤ ip P (magAt i P) := by
  let g (j : Site L) := f i j * (checker j:ℂ)
  have hg : ∑ j, ‖g j‖^2 ≤ 1 := by
    simpa only [g, norm_mul, SpinBound.checker_norm, mul_one] using hf
  have he : adjusted (pairOp f 0 1 i z) =
      oneAnn i * adjusted z * (∑ j, g j • oneAnn j) := by
    simp only [pairOp, packet, mul_apply_eq_comp, LinearMap.sum_apply, LinearMap.smul_apply,
      adjusted_smul, adjusted_sum, adjusted_pair, Finset.mul_sum, mul_smul_comm, smul_smul, g]
  rw [← adjusted_overlap, he]
  exact reflect_contract hp.factors hp.hq1 _ _ (matrix_field hg)

lemma polar_mean {C : Couplings L t₀ u₀ b₀ w₀ R} (hp : WPolar C.K C.W x z P Q) (I : Finset (Site L)) (hm : 0 < I.card)
    (a : Site L → ℂ) (ha : ∀ j ∈ I, ‖a j‖^2 ≤ ip P (magAt j P)) :
    ‖(I.card:ℂ)⁻¹ * ∑ j ∈ I, a j‖^4 ≤ ip (setMag I P) (setMag I P) := by
  have hh : ‖(I.card:ℂ)⁻¹ * ∑ j ∈ I, a j‖^2 ≤ ip P (setMag I P) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, setMag_ip]
    refine (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (norm_sum_le I _) (by positivity)) 2).trans ?_
    have hsum := sq_sum_le_card_mul_sum_sq (s:=I) (f:=fun i => ‖a i‖)
    have hc : (I.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans ?_
    rw [sq, mul_assoc, ← mul_assoc (I.card:ℝ)⁻¹ (I.card:ℝ), inv_mul_cancel₀ hc, one_mul]
    exact mul_le_mul_of_nonneg_left (sum_le_sum ha) (by positivity)
  rw [show 4 = 2*2 from rfl, pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) hh 2).trans
    ((ip_cauchy _ _).trans_eq (by rw [hp.hp1, one_mul]))

/-- Appendix F. The orbitals need only satisfy the row bounds at vertices in I. -/
theorem one_sided (Δ R : ℕ) {t₀ u₀ b₀ w₀ : ℝ} (ht : 0 < t₀) (hu : 0 < b₀) (hm : 0 < m) {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {L : Graph Δ} (C : Couplings L t₀ u₀ b₀ w₀ R) (x z : State L) (I : Finset (Site L)) (f : Family L),
      I.card = m → (∀ i ∈ I, ∀ j ∈ I, Near (3*(m-1)) i j) →
      L.Bipartite → Canonical (phys C.K C.K C.W) x → overlap z z = 1 → deltaE C.K C.W x z ≤ ε →
      (∀ j ∈ I, ∑ k, ‖f j k‖^2 ≤ 1) →
      ‖(I.card:ℂ)⁻¹ * ∑ j ∈ I, overlap z (pairOp f 0 1 j z)‖^4 ≤
        2 * (dotR (setB I z) (setB I z) + δ) := by
  obtain ⟨ε,hε,hM⟩ := spin_moment_uniform Δ R (u₀:=u₀) (w₀:=w₀) ht hu m hm hd
  refine ⟨ε,hε,?_⟩
  intro L C x z I f hI hr he hg hz hx hf
  obtain ⟨P,Q,hp⟩ := wpolar he C.kzero C.kHerm (psd_of_gap hu.le C.wGap) x hz
  have h := hM C x z I P Q hI hr he hg hz hx hp
  have h' : ip (setMag I P) (setMag I P) ≤ 2 * (dotR (setB I z) (setB I z) + δ) := by
    linarith only [h, ip_nonneg (setMag I Q)]
  have hc : 0 < I.card := hI.symm ▸ hm
  exact (polar_mean hp I hc _ (fun j hj => polar_single hp j f (hf j hj))).trans h'

/-- The segment needed in Lemma 2 is one of the sets covered by Appendix F. -/
theorem one_sided_uniform (Δ R : ℕ) {t₀ u₀ b₀ w₀ : ℝ} (ht : 0 < t₀) (hu : 0 < b₀) (hm : 0 < m) {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {L : Graph Δ} (C : Couplings L t₀ u₀ b₀ w₀ R) (x z : State L) (i : Site L) (f : Family L),
      m ≤ L.n → L.Bipartite → Canonical (phys C.K C.K C.W) x → overlap z z = 1 →
      deltaE C.K C.W x z ≤ ε → (∀ j : Fin m, ∑ k, ‖f (lineSite i j) k‖^2 ≤ 1) →
      ‖amp f 0 1 m i z‖^4 ≤ 2 * (dotR (lineB m i z) (lineB m i z) + δ) := by
  obtain ⟨ε,hε,hI⟩ := one_sided Δ R (u₀:=u₀) (w₀:=w₀) ht hu hm hd
  refine ⟨ε,hε,?_⟩
  intro L C x z i f hl he hg hz hx hf
  let g : Fin m → Site L := fun k => lineSite i k
  let I := univ.image g
  have hinj : Function.Injective g := lineSite_inj hl i
  have hcard : I.card = m := (card_image_of_injective univ hinj).trans (by simp)
  have hr : ∀ u ∈ I, ∀ v ∈ I, Near (3*(m-1)) u v := by
    intro u hu v hv
    obtain ⟨k,_,rfl⟩ := mem_image.mp hu
    obtain ⟨l,_,rfl⟩ := mem_image.mp hv
    exact lineSite_close i k l
  have hfI : ∀ j ∈ I, ∑ k, ‖f j k‖^2 ≤ 1 := by
    intro j hj
    obtain ⟨k,_,rfl⟩ := mem_image.mp hj
    exact hf k
  have h := hI C x z I f hcard hr he hg hz hx hfI
  rw [amp_sum]
  simp only [setB, hcard, I, sum_image hinj.injOn] at h
  exact h


end Hubbard.GraphPair.Singlet
