module
public import NoGo.Exclusion
@[expose] public section

/-! # Charged trial in the physical Hamiltonian

Adapted from the trial in B. Fauseweh, FullDensity.lean (CC BY 4.0).
The excitation bound is order 1/V, not 1/√V, since every factor used
here is supported in a fixed ball. The charge can be any positive integer
compatible with the even CAR support condition. -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended
open Matrix Finset
variable {Δ p r R m k : ℕ} {G : Graph Δ} {l u b w : ℝ} {x z : State G}

def Lowers (k : ℕ) (A : Op G) :=
  ∀ ⦃n : ℕ⦄ ⦃y : State G⦄, Sector n y → Sector (n-k) (A y)

lemma Lowers.scale {A : Op G} (ha : Lowers k A) (z : ℂ) : Lowers k (z • A) :=
  fun _ _ h => sector_smul (ha h) _

lemma Lowers.add {A B : Op G} (ha : Lowers k A) (hb : Lowers k B) : Lowers k (A+B) :=
  fun _ _ h => add_sector (ha h) (hb h)

lemma Lowers.mul {A B : Op G} {q : ℕ} (ha : Lowers k A) (hb : Lowers q B) : Lowers (q+k) (A*B) := by
  intro n y h
  rw [mul_apply_eq_comp,← Nat.sub_sub]
  exact ha (hb h)

lemma Lowers.sum {ι : Type} [Fintype ι] {A : ι → Op G} (ha : ∀ i, Lowers k (A i)) :
    Lowers k (∑ i, A i) := by
  intro n y h
  rw [LinearMap.sum_apply]
  exact sector_sum _ (fun i => ha i h)

lemma packet_lowers (f : Orbital G) (s : Spin) : Lowers 1 (packet f s) :=
  Lowers.sum (fun i => (show Lowers 1 (ann (i,s)) from fun _ _ h => ann_sector _ h).scale _)

lemma signal_lowers (f : Fin p → Orbital G) : Lowers (2*p) (signal f) := by
  induction p with
  | zero =>
    simp only [signal,channelWord,List.ofFn_zero,List.prod_nil,mul_zero]
    exact fun _ _ h => h
  | succ p ih =>
    unfold signal
    rw [channelWord_succ,Nat.mul_succ]
    exact ((packet_lowers (f 0) 1).mul (packet_lowers (f 0) 0)).mul (ih _)

def whole (F : Site G → Op G) : Op G := (G.n:ℂ)⁻¹ • ∑ i, F i

lemma whole_line (F : Site G → Op G) (i : Site G) :
    lineOp F G.n i = whole F := by
  let q : Site G → Site G := fun a => lineSite i a
  have hi : Function.Injective q := lineSite_inj le_rfl i
  let he := Equiv.ofBijective q ⟨hi,Finite.surjective_of_injective hi⟩
  exact congrArg (fun A : Op G => (G.n:ℂ)⁻¹ • A) (Equiv.sum_comp he F)

lemma whole_dag (F : Site G → Op G) : dag (whole F) = whole (fun i => dag (F i)) := by
  simp only [whole,dag_smul,dag_sum,star_inv₀,star_natCast]

lemma whole_charge (F : Site G → Op G) (hf : ∀ i, Lowers k (F i)) : Lowers k (whole F) :=
  (Lowers.sum hf).scale _

lemma whole_unit (F : Site G → Op G) (hf : ∀ i, LocalUnit i r (F i)) :
    OpBound (whole F) 1 := by
  let i : Site G := ⟨0,G.pos⟩
  rw [← whole_line _ i]
  exact line_bound hf G.pos i

lemma whole_segment (F : Site G → Op G) (hm : 0 < m) {c : ℝ} (z : State G)
    (h : c ≤ dotR z (whole F z)) : ∃ i, c ≤ dotR z (lineOp F m i z) := by
  let g (j : Site G) := dotR z (F j z)
  have shift (k : Fin m) : (∑ i, g (lineSite i k)) = ∑ i, g i :=
    Equiv.sum_comp (Equiv.ofBijective _ (lineSite_perm k)) g
  have hsum : (∑ i, dotR z (lineOp F m i z)) = ∑ i, g i := by
    simp only [lineOp_dot,← mul_sum]
    rw [sum_comm]
    change (m:ℝ)⁻¹ * ∑ k : Fin m, ∑ i, g (lineSite i k) = _
    simp only [shift,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ (by positivity : (m:ℝ) ≠ 0)]
  by_contra! h'
  have hp : (0:ℝ) < G.n := Nat.cast_pos.mpr G.pos
  have hn : (univ : Finset (Site G)).Nonempty := ⟨⟨0,G.pos⟩,mem_univ _⟩
  have hl := sum_lt_sum_of_nonempty hn (fun i _ => h' i)
  rw [hsum,sum_const,nsmul_eq_mul,card_univ,show Fintype.card (Site G) = G.n by simp [Site]] at hl
  rw [whole,LinearMap.smul_apply,LinearMap.sum_apply,← Complex.ofReal_natCast,
    ← Complex.ofReal_inv,dotR_rmul,dotR_sum,le_inv_mul_iff₀ hp] at h
  exact hl.not_ge h

/-- The nesting order agrees exactly with the norm estimate. -/
lemma double_formula (F H : Op G) (hs : Cost.Adj H H) (hx : H x = 0) :
    dotR x (bracket (dag F) (bracket F H) x) =
      -(dotR (F x) (H (F x)) + dotR (dag F x) (H (dag F x))) := by
  have ha (v : State G) : dotR x (dag F v) = dotR (F x) v :=
    congrArg Complex.re (dag_ov F x v).symm
  have hb (v : State G) : dotR x (F v) = dotR (dag F x) v := by
    rw [dag_adj F,dotR_comm v]
  have hz (v : State G) : dotR x (H v) = 0 := by
    rw [hs,hx]
    simp [dotR,overlap]
  have hØ : dotR (F x) 0 = 0 := by simp [dotR,overlap]
  simp only [bracket,LinearMap.sub_apply,mul_apply_eq_comp,hx,map_zero,dr_sub,
    ha,hb,hz,hØ]
  ring


lemma whole_energy (C : Couplings G l u b w R) (hb : 0 < b)
    (he : G.Bipartite) (hg : Canonical (phys C.K C.K C.W) x)
    (F : Site G → Op G) (hf : ∀ i, LocalUnit i r (F i)) :
    dotR (whole F x) (phys C.K C.K C.W (whole F x)) -
      e0 C.K C.W x * dotR (whole F x) (whole F x) ≤ cost Δ R r u w / G.n := by
  let A := phys C.K C.K C.W
  let B := shifted A (e0 C.K C.W x)
  have hm := psd_of_gap hb.le C.wGap
  have hbot := canonical_bottom he C.kzero C.kHerm hm hg
  have hs : Cost.Adj A A := phys_symm C.kHerm C.kHerm hm.isHermitian
  have hs' : Cost.Adj B B := by
    intro y z
    simp only [B,shifted_apply,dr_sub,dotR_rmul,hs y z,dotR_comm y z]
  have hx : B x = 0 := by
    unfold B
    rw [shifted_apply]
    exact sub_eq_zero.mpr (hbot.equation hs hg.1.1)
  have hp (v : State G) : 0 ≤ dotR v (B v) := by
    unfold B
    rw [shifted_apply,dr_sub,dotR_rmul,sub_nonneg]
    exact hbot.bound v
  have hh : OpBound (bracket (dag (whole F)) (bracket (whole F) B))
      (cost Δ R r u w / G.n) := by
    let i : Site G := ⟨0,G.pos⟩
    rw [whole_dag,← whole_line F i,← whole_line (fun i => dag (F i)) i]
    have heq (Y : Op G) : bracket Y B = bracket Y A := by
      have h (X Z : Op G) : bracket X Z = -(bracket Z X) := by
        rw [bracket,bracket,neg_sub]
      rw [h Y B,h Y A,show B = shifted A _ from rfl,shifted_bracket_eq]
    rw [heq]
    exact local_double C _ _ (fun i => (hf i).star) hf G.pos le_rfl i
  have h := mean_of_opBound hh _ hg.1.1
  rw [double_formula _ _ hs' hx,abs_neg] at h
  have h₁ := (le_add_of_nonneg_right (hp (dag (whole F) x))).trans (le_of_abs_le h)
  simpa only [B,A,shifted_apply,dr_sub,dotR_rmul] using h₁

/-- A charged signal of nonvanishing size produces arbitrary fixed-length
segments with nonvanishing mean and excitation vanishing as 1/V. -/
theorem trial (C : Couplings G l u b w R) (hb : 0 < b)
    (he : G.Bipartite) (hg : Canonical (phys C.K C.K C.W) x)
    (F : Site G → Op G) (hf : ∀ i, LocalUnit i r (F i))
    (hk : 0 < k) (hl : 2*k ≤ G.n) (hch : ∀ i, Lowers k (F i))
    (hm : 0 < m) {σ : ℝ} (h : σ ≤ dotR (whole F x) (whole F x)) :
    ∃ (z : State G) (i : Site G), overlap z z = 1 ∧
      deltaE C.K C.W x z ≤ cost Δ R r u w / G.n ∧
      σ / 2 ≤ dotR z (lineOp F m i z) := by
  let A := whole F
  let v := A x
  let y := x + v
  let H := phys C.K C.K C.W
  have hs := half_sector hg.1
  have hA := whole_charge F hch
  have hv : Sector (G.n-k) v := hA hs
  have hw : Sector (G.n-k-k) (A v) := hA hv
  have hnorm : dotR y y = 1 + dotR v v := by
    change dotR (x+v) (x+v) = _
    rw [dr_add_left,dotR_add,dotR_add,normalized_dot hg.1.1,dotR_comm v x,
      sector_orthogonal hs hv (by omega),add_zero,zero_add]
  have h0 : 1 ≤ dotR y y := (le_add_of_nonneg_right (dot_nonneg _)).trans hnorm.ge
  have hy := zero_lt_one.trans_le h0
  have h1 : dotR y y ≤ 2 := by
    have hbnd : dotR v v ≤ dotR x x := contract_of_bound (whole_unit F hf) x
    rw [normalized_dot hg.1.1] at hbnd
    linarith only [hnorm,hbnd]
  have hE : dotR y (H y) = e0 C.K C.W x + dotR v (H v) := by
    change dotR (x+v) (H (x+v)) = _
    rw [map_add,dr_add_left,dotR_add,dotR_add,
      sector_orthogonal hs (phys_sector C.K C.K C.W hv) (by omega),
      sector_orthogonal hv (phys_sector C.K C.K C.W hs) (by omega),add_zero,zero_add]
    rfl
  have hyA : dotR y (A y) = dotR v v := by
    change dotR (x+v) (A (x+v)) = _
    rw [map_add,dr_add_left,dotR_add,dotR_add]
    change dotR x v + dotR x (A v) + (dotR v v + dotR v (A v)) = _
    rw [sector_orthogonal hs hv (by omega),sector_orthogonal hs hw (by omega),
      sector_orthogonal hv hw (by omega)]
    ring
  have havg : σ/2 ≤ dotR (unitState y) (A (unitState y)) := by
    rw [unit_scale _ hy,hyA]
    refine (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    exact div_le_div_of_nonneg_left (dot_nonneg _) hy h1
  obtain ⟨i,hi⟩ := whole_segment F hm _ havg
  refine ⟨unitState y,i,unit_overlap hy,?_,hi⟩
  have hc : dotR v (H v) - e0 C.K C.W x * dotR v v ≤ cost Δ R r u w / G.n :=
    whole_energy C hb he hg F hf
  have hpos := div_nonneg (cost_nonneg Δ R r u w) (Nat.cast_nonneg G.n)
  change dotR (unitState y) (H (unitState y)) - e0 C.K C.W x ≤ _
  rw [unit_scale _ hy,sub_le_iff_le_add,div_le_iff₀ hy,hE]
  linarith only [hc,mul_le_mul_of_nonneg_left h0 hpos,congrArg (fun a => e0 C.K C.W x*a) hnorm]

end Hubbard.GraphPair.Reflect.Extended
