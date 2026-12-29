module
public import NoGo.TripletCovariance
public import NoGo.Composite
@[expose] public section

/-!
# PR 110 §5. No coherent signal on long segments for mixed words

Each word uses a charge pattern shared across the segment. Orbitals and
phases can vary arbitrarily from site to site. The estimate is uniform
in the Hamiltonian, graph, family and low-total-excitation trial state.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset Measurement
variable {Δ p r R m : ℕ} {G : Graph Δ} {l u b w : ℝ}

def multi (s : Fin p → Bool) (F : Composite G p r) (i : Site G) : Op G :=
  F.c i • signedPair s (F.f i)

lemma multi_local (s : Fin p → Bool) (F : Composite G p r) (i : Site G) :
    LocalUnit i r (multi s F i) := (pair_unit s (F.orbit i)).scale (F.weight i)

def mixedProbe (s : Fin p → Bool) (F : Composite G p r) : Probe G r (Components p) where
  D := fun i => quadrature false (multi s F i)
  M := fun j i => quadrature j.2 (signedTensor s (F.f i) j.1)
  dunit := fun i => (multi_local s F i).real _
  munit := fun j i => (tensor_unit s (F.orbit i) j.1).real _
  dsymm := fun _ => quadrature_symm _ _
  msymm := fun _ _ => quadrature_symm _ _

lemma multi_eq (s : Fin p → Bool) (F : Composite G p r) (m : ℕ) (i : Site G) (z : State G) :
    (mixedProbe s F).value m i z = (expect (signalAvg s (F.slice m i) (F.amplitudes m i)) z).re := by
  refine Eq.trans ?_ (quadrature_mean false _ z)
  rw [signalAvg,quadrature_average]
  rfl

lemma multi_m (s : Fin p → Bool) (F : Composite G p r) (m : ℕ) (i : Site G) (j : Components p) :
    lineOp ((mixedProbe s F).M j) m i =
      quadrature j.2 (tensorAvg s (F.slice m i) j.1) := by
  rw [tensorAvg,quadrature_average]
  rfl

lemma quad_norm (A : Op G) (z : State G) :
    (∑ q : Bool, dotR z (quadrature q A z)^2) = ‖expect A z‖^2 := by
  simp only [Fintype.sum_bool,quadrature_mean,ite_true,ite_false,Bool.false_eq_true,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

lemma multi_score (s : Fin p → Bool) (F : Composite G p r) (a : ℝ)
    (m : ℕ) (i : Site G) (z : State G) :
    (mixedProbe s F).score a m i z =
      (expect (signalAvg s (F.slice m i) (F.amplitudes m i)) z).re +
        a * ∑ j, ‖amplitudes s (F.slice m i) z j‖^2 := by
  rw [← multi_eq,Probe.score,Measurement.score,Fintype.sum_prod_type]
  simp only [multi_m,quad_norm]
  rfl

theorem mixed_force (Δ R r : ℕ) (s : Fin p → Bool) (hs : excess s ≠ 0)
    {l u b w : ℝ} (hl : 0 < l) (hb : 0 < b) {a : ℝ} (ha : 0 < a)
    (m : ℕ) (hm : 0 < m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {G : Graph Δ} (C : Couplings G l u b w R)
      (x z : State G) (i : Site G) (F : Composite G p r),
      G.Bipartite → Canonical (phys C.K C.K C.W) x → overlap z z = 1 →
      deltaE C.K C.W x z ≤ ε → a ≤ (mixedProbe s F).value m i z →
      ∃ (y : State G) (j : Components p), overlap y y = 1 ∧
        deltaE C.K C.W x y = deltaE C.K C.W x z ∧
        (mixedProbe s F).score a m i y = (mixedProbe s F).score a m i z ∧
        a^4/16 ≤ axisVar (lineOp ((mixedProbe s F).M j) m i) y := by
  obtain ⟨ε,hε,h⟩ := quartic_uniform Δ R (3*m+r) s (u:=u) (w:=w) hl hb
    (δ:=a^4/2) (by positivity)
  refine ⟨ε,hε,?_⟩
  intro G C x z i F he hg hz hE hv
  let f := F.slice m i
  let c := F.amplitudes m i
  obtain ⟨y,hy,hyE,hys,hyt,hy0⟩ := center_mixed s hs f c C.K C.W x z
  have hn : overlap y y = 1 := hy.trans hz
  have hscore : (mixedProbe s F).score a m i y = (mixedProbe s F).score a m i z := by
    rw [multi_score,multi_score]
    change (expect (signalAvg s f c) y).re + a * (∑ j, ‖amplitudes s f y j‖^2) = _
    rw [hys,hyt]
  have hf : ∀ j a, OnBall i (3*m+r) (f j a) := F.support m i
  have hA (j) : LeftWord (c j • signedPair s (f j)) (mixed s (f j)) :=
    ⟨c j,_,_,F.weight _,right_contract s _ (fun a => (hf j a).norm),pair_ph s _,rfl⟩
  let T := tensorAvg s f (chosen s)
  have hbound : ‖expect (signalAvg s f c) y‖^4 ≤ 2 * dotR (T y) (T y) + a^4/2 :=
    h C x y i hm f (fun j => c j • signedPair s (f j))
      (fun j => signedTensor s (f j) (chosen s)) he hg hn (hyE.le.trans hE)
      hf hA (fun j => tensor_ph s _)
  have hlow : a^4 ≤ ‖expect (signalAvg s f c) y‖^4 := by
    rw [hys]
    rw [multi_eq] at hv
    exact pow_le_pow_left₀ ha.le (hv.trans (Complex.re_le_norm _)) 4
  have hvar := variance_sum T y hy0
  by_cases hq : a^4/16 ≤ axisVar (quadrature false T) y
  · refine ⟨y,(chosen s,false),hn,hyE,hscore,?_⟩
    rw [multi_m]; exact hq
  refine ⟨y,(chosen s,true),hn,hyE,hscore,?_⟩
  rw [multi_m]
  change a^4/16 ≤ axisVar (quadrature true T) y
  linarith only [hbound,hlow,hvar,hq]

/-- The output is a single good length. The next lemma explains why it
suffices for *all* long segments. -/
theorem mixed_cut (Δ R r : ℕ) (s : Fin p → Bool) (hs : excess s ≠ 0)
    {l u b w : ℝ} (hl : 0 < l) (hb : 0 < b) {σ : ℝ} (hσ : 0 < σ) :
    ∃ m : ℕ, 0 < m ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x z : State G) (i : Site G)
        (F : Composite G p r), m ≤ G.n → G.Bipartite →
        Canonical (phys C.K C.K C.W) x → overlap z z = 1 → deltaE C.K C.W x z ≤ ε →
        dotR z (lineOp (multi s F) m i z) < σ := by
  by_contra! h
  let d : ℝ := 1 + Fintype.card (Components p)
  have hd : 0 < d := by unfold d; positivity
  let a := σ / d
  have ha : 0 < a := div_pos hσ hd
  let Good := fun (G : Graph Δ) (P : Probe G r (Components p)) =>
    ∃ F : Composite G p r, mixedProbe s F = P
  refine exclude Δ R r (l:=l) (u:=u) (w:=w) hb Good ha
    (show 0 < a^4/16 by positivity) ?_ ?_
  · intro m hm
    obtain ⟨ε,hε,hf⟩ := mixed_force Δ R r s hs (u:=u) (w:=w) hl hb ha m hm
    refine ⟨ε,hε,?_⟩
    rintro G C x z i _ _ he hg hz hE ⟨F,rfl⟩ hD
    exact hf C x z i F he hg hz hE hD
  intro m hm ε hε
  obtain ⟨G,C,x,z,i,F,hG,he,hg,hz,hE,hv⟩ := h m hm ε hε
  refine ⟨G,C,x,z,i,mixedProbe s F,hG,he,hg,hz,hE,⟨F,rfl⟩,?_⟩
  rw [multi_eq]
  change σ/d * d ≤ _
  rw [div_mul_cancel₀ _ hd.ne']
  exact hv

lemma cut_to_long (f : ℕ → ℝ) {j : ℕ} (hj : 0 < j) {σ : ℝ} (hσ : 0 ≤ σ)
    (hf : ∀ i, f i ≤ 1) (hcut : ∀ i, (∑ k ∈ range j, f (i+k)) ≤ j*σ) :
    ∀ (m i : ℕ), (∑ k ∈ range m, f (i+k)) ≤ m*σ + j := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i
    by_cases hm : m < j
    · refine (sum_le_sum (s:=range m) (g:=fun _ => (1:ℝ)) (fun k _ => hf _)).trans ?_
      rw [sum_const,card_range,nsmul_eq_mul,mul_one]
      exact (Nat.cast_le.mpr hm.le).trans (le_add_of_nonneg_left (by positivity))
    have hm' : m = j + (m-j) := by omega
    have htail := ih (m-j) (by omega) (i+j)
    rw [hm',sum_range_add]
    simp only [← Nat.add_assoc,Nat.cast_add]
    linarith only [hcut i,htail]

theorem mixed_small (Δ R r : ℕ) (s : Fin p → Bool) (hs : excess s ≠ 0)
    {l u b w : ℝ} (hl : 0 < l) (hb : 0 < b) {σ : ℝ} (hσ : 0 < σ) :
    ∃ N : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x z : State G) (i : Site G)
        (F : Composite G p r) {m : ℕ}, N ≤ m → m ≤ G.n → G.Bipartite →
        Canonical (phys C.K C.K C.W) x → overlap z z = 1 → deltaE C.K C.W x z ≤ ε →
        dotR z (lineOp (multi s F) m i z) < σ := by
  obtain ⟨j,hj,ε,hε,hcut⟩ := mixed_cut Δ R r s hs (u:=u) (w:=w) hl hb (half_pos hσ)
  obtain ⟨N,hN⟩ := exists_nat_gt ((j:ℝ)/(σ/2))
  refine ⟨N+j, ε, hε, ?_⟩
  intro G C x z i F m hm hG he hg hz hx
  let f (k : ℕ) := dotR z (multi s F (lineSite i k) z)
  have hf (k : ℕ) : f k ≤ 1 :=
    (le_abs_self _).trans (mean_bound (contract_of_bound (multi_local s F _).bnd) hz)
  have hh (a : ℕ) : (∑ k ∈ range j, f (a+k)) ≤ j*(σ/2) := by
    have h := hcut C x z (lineSite i a) F (by omega) he hg hz hx
    rw [lineOp_dot,inv_mul_lt_iff₀ (by positivity : (0:ℝ)<j)] at h
    rw [← Fin.sum_univ_eq_sum_range]
    refine le_trans ?_ h.le
    exact le_of_eq (sum_congr rfl (fun k _ => by unfold f; rw [Nat.add_comm,lineSite_add]))
  have hp : 0 < m := by omega
  rw [lineOp_dot,inv_mul_lt_iff₀ (by positivity : (0:ℝ)<m)]
  change ∑ k : Fin m, f k < _
  rw [Fin.sum_univ_eq_sum_range]
  have h := cut_to_long f hj (half_pos hσ).le hf hh m 0
  simp only [zero_add] at h
  have ht := (div_lt_iff₀ (half_pos hσ)).mp
    (hN.trans_le (Nat.cast_le.mpr (by omega : N ≤ m)))
  linarith only [h,ht]

#print axioms mixed_small
end Hubbard.GraphPair.Reflect.Extended.Triplet
