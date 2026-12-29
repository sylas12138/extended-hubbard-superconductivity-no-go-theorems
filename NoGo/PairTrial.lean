module
public import NoGo.PairCost

@[expose] public section
noncomputable section
namespace Hubbard.GraphPair.Singlet
open Matrix Finset Reflect Reflect.SpinBound Reflect.Extended Cost Rotation SpinBasis
open scoped ComplexOrder
variable {Δ R : ℕ} {t₀ u₀ b₀ w₀ : ℝ} {L : Graph Δ}
variable {x z : State L} {m M : ℕ} {f : Family L}

/- Adapted from B. Fauseweh, FullDensity.lean (CC BY 4.0, see PROVENANCE.md).
   Complex hopping, general density interactions and spin-scalar readout. -/
lemma rawExt (C : Couplings L t₀ u₀ b₀ w₀ R) (hu : 0 < b₀) (_hl : 1 ≤ L.n) (he : L.Bipartite) (hg : Canonical (phys C.K C.K C.W) x)
    (hf : Balanced f) (s t : Spin) :
    dotR (pairSum f s t x) (shifted (phys C.K C.K C.W) (dotR x (phys C.K C.K C.W x)) (pairSum f s t x))
      ≤ price Δ u₀ w₀ * (L.n:ℝ) * Real.sqrt L.n := by
  have hpos := psd_of_gap hu.le C.wGap
  have hsym := phys_symm C.kHerm C.kHerm hpos.isHermitian
  have hmin := canonical_bottom he C.kzero C.kHerm hpos hg
  let B : Op L := shifted (phys C.K C.K C.W) (dotR x (phys C.K C.K C.W x))
  have hs (u v : State L) : dotR u (B v) = dotR v (B u) := by
    simp only [B, shifted_apply, dr_sub, dotR_rmul, hsym u v, dotR_comm u v]
  have hz : B x = 0 := by
    rw [show B = _ from rfl, shifted_apply]
    exact sub_eq_zero.mpr (hmin.equation hsym hg.1.1)
  have hp (v : State L) : 0 ≤ dotR v (B v) := by
    rw [show B = _ from rfl, shifted_apply, dr_sub, dotR_rmul, sub_nonneg]
    exact hmin.bound v
  have hb : dotR x (bracket (dualSum f s t) (bracket B (pairSum f s t)) x)
      ≤ price Δ u₀ w₀ * (L.n:ℝ) * Real.sqrt L.n := by
    unfold B
    rw [shifted_bracket_eq]
    refine (dot_le_length _ _).trans ?_
    have h := charge_cost C hf s t x
    rw [length_one hg.1.1, mul_one] at h
    rw [length_one hg.1.1, one_mul]
    exact h
  rw [double_identity f s t B hs hz] at hb
  exact (le_add_of_nonneg_right (hp _)).trans hb
lemma costExt (C : Couplings L t₀ u₀ b₀ w₀ R) (hu : 0 < b₀) (hl : 4 ≤ L.n) (he : L.Bipartite) (hg : Canonical (phys C.K C.K C.W) x)
    (hf : Balanced f) (s t : Spin) :
    let w := x + average f s t x
    1 ≤ dotR w w ∧ dotR w w ≤ 2 ∧
      (dotR w (phys C.K C.K C.W w) - dotR x (phys C.K C.K C.W x) * dotR w w) * Real.sqrt L.n ≤ price Δ u₀ w₀ := by
  intro w
  let v := average f s t x
  have hn : 2 ≤ L.n := by omega
  have hsec := half_sector hg.1
  have hv := average_sector f s t hsec
  have hnorm : dotR w w = 1 + dotR v v := by
    change dotR (x+v) (x+v) = _
    rw [dr_add_left, dotR_add, dotR_add, normalized_dot hg.1.1, dotR_comm v x,
      sector_orthogonal hsec hv (by omega), add_zero, zero_add]
  have hgrand : dotR w (phys C.K C.K C.W w) = dotR x (phys C.K C.K C.W x) + dotR v (phys C.K C.K C.W v) := by
    change dotR (x+v) (phys C.K C.K C.W (x+v)) = _
    rw [map_add, dr_add_left, dotR_add, dotR_add,
      sector_orthogonal hsec (phys_sector C.K C.K C.W hv) (by omega),
      sector_orthogonal hv (phys_sector C.K C.K C.W hsec) (by omega), add_zero, zero_add]
  have hcost : dotR v (shifted (phys C.K C.K C.W) (dotR x (phys C.K C.K C.W x)) v) * Real.sqrt L.n ≤ price Δ u₀ w₀ := by
    have hp : (0:ℝ) < L.n := Nat.cast_pos.mpr (by omega)
    simp only [v, average, LinearMap.smul_apply, map_smul, dr_left, dotR_rmul]
    have hr := mul_le_mul_of_nonneg_right (rawExt C hu (by omega) he hg hf s t)
      (Real.sqrt_nonneg (L.n:ℝ))
    rw [mul_assoc (price Δ u₀ w₀ * _), ← sq, Real.sq_sqrt hp.le] at hr
    field_simp
    linarith only [hr]
  rw [hnorm,hgrand]
  refine ⟨le_add_of_nonneg_right (dot_nonneg _), ?_, ?_⟩
  · rw [show (2:ℝ) = 1+1 by norm_num]
    exact add_le_add le_rfl (average_unit (by omega) hg.1.1 hf s t)
  · rw [shifted_apply, dr_sub, dotR_rmul] at hcost
    linarith only [hcost]

lemma trialExt (C : Couplings L t₀ u₀ b₀ w₀ R) {w : State L} {M : ℕ} {D k : ℝ}
    (hw : 1 ≤ dotR w w)
    (hc : (dotR w (phys C.K C.K C.W w)-dotR x (phys C.K C.K C.W x)*dotR w w)*k ≤ D)
    (hk : D*((M:ℝ)+1) < k) (hp : 0 < k) :
    deltaE C.K C.W x (unitState w) ≤ 1 / (M+1:ℝ) := by
  have hwp := zero_lt_one.trans_le hw
  have h : dotR w (phys C.K C.K C.W w) - dotR x (phys C.K C.K C.W x)*dotR w w ≤ 1 / (M+1:ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hp
    linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (M:ℝ)+1),hk]
  rw [deltaE,e0,e0,unit_scale _ hwp,sub_le_iff_le_add,div_le_iff₀ hwp]
  linarith only [h,mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 1/((M:ℝ)+1))]
lemma sectorExt (hg : Admissible x) (hl : 4 ≤ L.n) (f : Family L) (s t : Spin) :
    let A := average f s t
    dotR (x + A x) (A (x + A x)) = dotR (A x) (A x) := by
  intro A
  have hn : 4 ≤ L.n := by omega
  have hs := half_sector hg
  have hv := average_sector f s t hs
  have hw := average_sector f s t hv
  rw [map_add, dr_add_left, dotR_add, dotR_add, sector_orthogonal hs hv (by omega),
    sector_orthogonal hs hw (by omega), sector_orthogonal hv hw (by omega)]
  ring


def sig (f : Family L) (m : ℕ) (i : Site L) (z : State L) : ℝ :=
  (signal f 0 1 m i z - signal f 1 0 m i z) / 2

def Sym (f : Family L) : Prop := ∀ i j, f j i = f i j

lemma avg_flip (hs : Sym f) : average f 1 0 = -average f 0 1 := by
  have h : pairSum f 1 0 = -pairSum f 0 1 := by
    rw [pairSum_eq,pairSum_eq,sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hs i j,swap_ann_ann,smul_neg]
  rw [average,average,h,smul_neg]

variable {c : ℝ}

lemma segmentExt (hl : 1 ≤ L.n) (hm : 0 < m) (hs : Sym f) (z : State L)
    (h : c ≤ dotR z (average f 0 1 z)) : ∃ i, c ≤ sig f m i z := by
  by_contra! h'
  have hp : (0:ℝ) < L.n := Nat.cast_pos.mpr hl
  have hn : (univ : Finset (Site L)).Nonempty := ⟨⟨0,hl⟩,mem_univ _⟩
  have hsum := sum_lt_sum_of_nonempty hn (fun i _ => h' i)
  simp only [sig, ← sum_div, sum_sub_distrib, sum_signal hm, sum_const, nsmul_eq_mul, card_univ,
    show Fintype.card (Site L) = L.n by simp [Site]] at hsum
  have he := congrArg (fun A : Op L => dotR z (A z)) (avg_flip hs)
  rw [LinearMap.neg_apply, Measurement.neg_dot, average_dot, average_dot, ← mul_neg] at he
  have ee := mul_left_cancel₀ (inv_ne_zero hp.ne') he
  rw [ee] at hsum
  rw [average_dot, le_inv_mul_iff₀ (by positivity)] at h
  linarith only [h,hsum]

theorem segment_trialExt (C : Couplings L t₀ u₀ b₀ w₀ R) (hu : 0 < b₀) (hl : 4 ≤ L.n) (he : L.Bipartite) (hg : Canonical (phys C.K C.K C.W) x)
    (hf : Balanced f) (hsym : Sym f) (hm : 0 < m) (hk : price Δ u₀ w₀ * ((M:ℝ)+1) < Real.sqrt L.n)
    (hc : 0 < c) {v : State L} (hv : dotR v v ≤ 1) (h : c ≤ dotR v (average f 0 1 x)) :
    ∃ (z : State L) (i : Site L), overlap z z = 1 ∧ deltaE C.K C.W x z ≤ 1 / ((M:ℝ)+1) ∧
      c^2/2 ≤ sig f m i z := by
  let w := x + average f 0 1 x
  obtain ⟨hw,hw2,hk'⟩ := costExt C hu hl he hg hf 0 1
  have hp : 0 < dotR w w := zero_lt_one.trans_le hw
  have hv1 : stateLength v ≤ 1 := (Real.sqrt_le_sqrt hv).trans_eq Real.sqrt_one
  have hnorm := (h.trans (dot_le_length _ _)).trans (mul_le_of_le_one_left (length_nonneg _) hv1)
  have hs : c^2/2 ≤ dotR (unitState w) (average f 0 1 (unitState w)) := by
    rw [unit_scale _ hp, sectorExt hg.1 hl f 0 1]
    rw [div_le_div_iff₀ (by norm_num) hp]
    have hn := pow_le_pow_left₀ hc.le hnorm 2
    rw [length_sq] at hn
    linarith only [hn, mul_le_mul_of_nonneg_left hw2 (sq_nonneg c)]
  obtain ⟨i,hi⟩ := segmentExt (by omega) hm hsym _ hs
  exact ⟨unitState w,i,unit_overlap hp,trialExt C hw hk' hk
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr L.pos)),hi⟩


end Hubbard.GraphPair.Singlet
