module
public import NoGo.PairReadout

@[expose] public section
noncomputable section
namespace Hubbard.GraphPair.Singlet
open Matrix Finset Reflect Reflect.SpinBound Reflect.Extended Cost Rotation SpinBasis
open scoped ComplexOrder
variable {Δ R : ℕ} {t₀ u₀ b₀ w₀ : ℝ} {L : Graph Δ}
variable {x z : State L} {m M : ℕ} {f : Family L}

/- Adapted from B. Fauseweh, FullDensity.lean (CC BY 4.0, see PROVENANCE.md).
   Complex hopping, general density interactions and spin-scalar readout. -/

open Reflect.Measurement
variable {a b : ℝ}

lemma energy_ext {u v : State L} {p q e : ℝ} (C : Couplings L t₀ u₀ b₀ w₀ R) (hu : 0 < b₀) (he : L.Bipartite) (hg : Canonical (phys C.K C.K C.W) x)
    (hu' : overlap u u = 1) (hv' : overlap v v = 1)
    (hp : 1/4 ≤ p) (hq : 1/4 ≤ q) (hs : p+q = 1)
    (hc : |p*dotR u (phys C.K C.K C.W u) + q*dotR v (phys C.K C.K C.W v) - dotR z (phys C.K C.K C.W z)| ≤ e) :
    deltaE C.K C.W x u ≤ 4*(deltaE C.K C.W x z + e) ∧ deltaE C.K C.W x v ≤ 4*(deltaE C.K C.W x z + e) := by
  have hb : p*deltaE C.K C.W x u + q*deltaE C.K C.W x v ≤ deltaE C.K C.W x z + e := by
    have h := congrArg (fun r : ℝ => r*dotR x (phys C.K C.K C.W x)) hs
    unfold deltaE e0
    linarith only [h,(abs_le.mp hc).2]
  have h₁ := delta_nonneg C hu he hg hu'
  have h₂ := delta_nonneg C hu he hg hv'
  constructor <;> linarith only [hb,h₁,h₂,mul_le_mul_of_nonneg_right hp h₁,
    mul_le_mul_of_nonneg_right hq h₂]

/-- The score on the segment with starting point i and length m. -/
def localScore (a : ℝ) (f : Family L) (m : ℕ) (i : Site L) : State L → ℝ :=
  score a (readout f m i) (fun c => component c m i)

lemma localScore_bound (ha : 0 ≤ a) (hm : 0 < m) (f : Family L)
    (i : Site L) (hz : overlap z z = 1) :
    localScore a f m i z ≤ sig f m i z + a*3 := by
  rw [← readout_mean]
  exact score_bound (A:=fun c => component c m i) (by simp) ha _ hz
    (fun c => component_contract c hm i)

/-- Appendix I, including Lemma 3 as the named subproof `exclude.gain`.
The score after a single measurement on a long segment would exceed
the supremum at a shorter length, even with its own energy threshold. -/
theorem exclude (hu : 0 < b₀) (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b)
    (hforce : ∀ m : ℕ, 0 < m → ∃ ε : ℝ, 0 < ε ∧
      ∀ {L : Graph Δ} (C : Couplings L t₀ u₀ b₀ w₀ R) (x z : State L) (i : Site L) (f : Family L),
        m ≤ L.n → L.Bipartite → Canonical (phys C.K C.K C.W) x → overlap z z = 1 →
        deltaE C.K C.W x z ≤ ε → (∀ j : Fin m, ∑ k, ‖f (lineSite i j) k‖^2 ≤ 1) →
        a ≤ sig f m i z → ∃ c, b ≤ axisVar (component c m i) z)
    (hstart : ∀ m : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε →
      ∃ (L : Graph Δ) (C : Couplings L t₀ u₀ b₀ w₀ R) (x z : State L) (i : Site L) (f : Family L),
        m ≤ L.n ∧ L.Bipartite ∧ Canonical (phys C.K C.K C.W) x ∧ overlap z z = 1 ∧
        deltaE C.K C.W x z ≤ ε ∧ (∀ j : Fin m, ∑ k, ‖f (lineSite i j) k‖^2 ≤ 1) ∧
        4*a ≤ sig f m i z) : False := by
  have dpos : 0 ≤ disturbance Δ u₀ := by unfold disturbance; positivity
  let γ := a*b^2/8
  have hγ : 0 < γ := by unfold γ; positivity
  choose! tol htol hK using hforce
  let ε (m : ℕ) := min (tol m) (1 / (m:ℝ))
  have hε (m : ℕ) (hm : 0 < m) : 0 < ε m := lt_min (htol m hm) (by positivity)
  let scores (m : ℕ) : Set ℝ := {y |
    ∃ (L : Graph Δ) (C : Couplings L t₀ u₀ b₀ w₀ R) (x z : State L) (i : Site L) (f : Family L),
      m ≤ L.n ∧ L.Bipartite ∧ Canonical (phys C.K C.K C.W) x ∧ overlap z z = 1 ∧
      deltaE C.K C.W x z ≤ ε m ∧ (∀ j : Fin m, ∑ k, ‖f (lineSite i j) k‖^2 ≤ 1) ∧
      4*a ≤ y ∧ localScore a f m i z = y}
  have hne (m : ℕ) (hm : 0 < m) : (scores m).Nonempty := by
    obtain ⟨L,C,x,z,i,f,hL,he,hg,hz,hx,hf,hD⟩ := hstart m hm (ε m) (hε m hm)
    refine ⟨_,L,C,x,z,i,f,hL,he,hg,hz,hx,hf,?_,rfl⟩
    rw [localScore,score,readout_mean]
    exact hD.trans (le_add_of_nonneg_right
      (mul_nonneg ha.le (sum_nonneg fun _ _ => sq_nonneg _)))
  have hbdd (m : ℕ) (hm : 0 < m) : BddAbove (scores m) := by
    refine ⟨1 + a*3, ?_⟩
    rintro _ ⟨L,C,x,z,i,f,_,_,_,hz,_,hf,_,rfl⟩
    exact (localScore_bound ha.le hm f i hz).trans (add_le_add_left (sig_le hm i hf hz) _)
  have hlo (m : ℕ) (_ : 0 < m) : ∀ y ∈ scores m, 4*a ≤ y := by
    rintro _ ⟨_,_,_,_,_,_,_,_,_,_,_,_,hy,_⟩
    exact hy
  obtain ⟨k,hk,hnear⟩ := near_extrema scores hγ hne hbdd hlo
  -- First fix the shorter length k. Then take a multiple m large enough
  -- for both the energy and score errors to be small.
  let δ := min (ε k / 8) (γ/7)
  have hd' : 0 < δ := lt_min (div_pos (hε k hk) (by norm_num)) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt ((8 + disturbance Δ u₀)/δ)
  let q := N + 1
  let m := q*k
  have hq : 0 < q := Nat.succ_pos _
  have hm : 0 < m := Nat.mul_pos hq hk
  have hqm : N + 1 ≤ m := Nat.le_mul_of_pos_right q hk
  have hδ : (8 + disturbance Δ u₀)/m ≤ δ := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hm),mul_comm δ]
    exact ((div_lt_iff₀ hd').mp (hN.trans_le (Nat.cast_le.mpr (by omega : N ≤ m)))).le
  obtain ⟨_,⟨L,C,x,z,i,f,hL,he,hg,hz,hx,hf,hscore,rfl⟩,hclose⟩ := hnear m hm
  have hD : a ≤ sig f m i z := by
    linarith only [hscore.trans (localScore_bound ha.le hm f i hz)]
  obtain ⟨c,hc⟩ := hK m hm C x z i f hL he hg hz (hx.trans (min_le_left _ _)) hf hD
  obtain ⟨w,_,hw,hw',hgrowth⟩ := gain C hu ha ha' hb hm hL he hg hz f i hf hc
  have henergy : deltaE C.K C.W x w ≤ ε k := by
    have hh : δ ≤ ε k / 8 := min_le_left _ _
    have hl : deltaE C.K C.W x z ≤ (8 + disturbance Δ u₀)/m :=
      (hx.trans (min_le_right _ _)).trans (div_le_div_of_nonneg_right
        (by linarith [show 0 ≤ disturbance Δ u₀ by unfold disturbance; positivity]) (by positivity))
    linarith only [hw',hl,hδ,hh]
  -- Use the same state on a k-site subsegment. The orbital bounds
  -- restrict to that subsegment without assumptions outside the original one.
  obtain ⟨l,hj⟩ := split_score (readout_averages f) component_averages ha.le hk hq i w
  let j := lineSite i (k*l.val)
  have hsub (u : Fin k) : ∑ v, ‖f (lineSite j u) v‖^2 ≤ 1 := by
    have hpos : lineSite i (finProdFinEquiv (l,u)).val = lineSite j u :=
      lineSite_add i (k*l.val) u.val
    rw [← hpos]
    exact hf _
  have hstep : localScore a f m i z + γ ≤ localScore a f k j w := by
    apply le_trans _ hj
    have hh : δ ≤ γ/7 := min_le_right _ _
    change _ ≤ localScore a f m i w
    linarith only [hgrowth,hδ,hh,show γ = a*b^2/8 from rfl]
  have hmem : localScore a f k j w ∈ scores k :=
    ⟨L,C,x,w,j,f,(Nat.le_mul_of_pos_left k hq).trans hL,he,hg,hw,henergy,hsub,
      hscore.trans ((le_add_of_nonneg_right hγ.le).trans hstep),rfl⟩
  exact (hclose.trans_le hstep).not_ge (le_csSup (hbdd k hk) hmem)
where
  /-- Lemma 3. One of the two conditional states gains at least
  ab²/4 − 7eₘ in score and has excess energy at most 4(Γ + eₘ). -/
  gain {L : Graph Δ} {m : ℕ} {a b : ℝ} {x z : State L} {c : Option Bool}
      (C : Couplings L t₀ u₀ b₀ w₀ R) (hu : 0 < b₀) (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b)
      (hm : 0 < m) (hmL : m ≤ L.n) (he : L.Bipartite) (hg : Canonical (phys C.K C.K C.W) x)
      (hz : overlap z z = 1) (f : Family L) (i : Site L)
      (hf : ∀ j : Fin m, ∑ k, ‖f (lineSite i j) k‖^2 ≤ 1)
      (hv : b ≤ axisVar (component c m i) z) :
      ∃ w : State L, (Conditional (component c m i) z w ∨ Conditional (-(component c m i)) z w) ∧
        overlap w w = 1 ∧ deltaE C.K C.W x w ≤ 4 * (deltaE C.K C.W x z + (8 + disturbance Δ u₀) / m) ∧
        localScore a f m i z + a*b^2/4 - 7*((8 + disturbance Δ u₀)/m) ≤
          localScore a f m i w := by
    let A (j : Option Bool) := component j m i
    let D := readout f m i
    have hd := readout_symm f m i
    have hs (j : Option Bool) := component_symm j m i
    have hc (j : Option Bool) := component_contract j hm i
    obtain ⟨p,q,u,v,hp,hq,hpq,hu',hv',huK,hvK,hplus,hminus,h⟩ :=
      outcomes (hs c) (hc c) hz (mean_bound (hc c) hz)
    have hp0 : 0 < p := by linarith only [hp]
    have hq0 : 0 < q := by linarith only [hq]
    let δ (j : Option Bool) := p*(dotR u (A j u) - dotR z (A j z))^2 +
        q*(dotR v (A j v) - dotR z (A j z))^2
    have hδ : (axisVar (A c) z)^2 / 4 ≤ ∑ j, δ j :=
      (weighted_variance hp0 hq0 hpq hplus hminus).2.trans
        (single_le_sum (f:=δ) (fun j _ => by unfold δ; positivity) (mem_univ c))
    have dpos : 0 ≤ disturbance Δ u₀ := by unfold disturbance; positivity
    let e := (8 + disturbance Δ u₀)/m
    have he0 : 0 ≤ e := by unfold e; positivity
    have hG : (disturbance Δ u₀ / m)/16 ≤ e := by
      unfold e
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right (by linarith [show 0 ≤ disturbance Δ u₀ by unfold disturbance; positivity]) (by positivity)
    have hJ : (1 / (m:ℝ))/16 ≤ e := by
      unfold e
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right (by linarith [show 0 ≤ disturbance Δ u₀ by unfold disturbance; positivity]) (by positivity)
    have hD := (abs_le.mp ((h _ _ (by positivity) hd (readout_double hm hmL c i hf)).trans hJ)).1
    have hspin := sum_le_sum (s:=univ) (fun j _ => gain_square hpq
      (mean_bound (hc j) hz) ((h _ _ (by positivity) (hs j) (component_double c j hm hmL i)).trans hJ))
    rw [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      sum_add_distrib (f:=fun j => p * dotR u (A j u)^2),
      ← mul_sum (a:=p), ← mul_sum (a:=q)] at hspin
    have he' : (Fintype.card (Option Bool) : ℝ) * (2 * e) ≤ 3 * (2 * e) :=
      mul_le_mul_of_nonneg_right (by simp) (by positivity)
    let S := score a D A
    change b ≤ axisVar (A c) z at hv
    have hgain : S z + a*b^2/4 - 7*e ≤ p*S u + q*S v := by
      dsimp only [S, score]
      dsimp only [δ] at hδ
      linarith only [hD, mul_le_mul_of_nonneg_left hspin ha.le,
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hv 2) ha.le,
        mul_le_mul_of_nonneg_left hδ ha.le, mul_le_mul_of_nonneg_left he' ha.le,
        mul_le_mul_of_nonneg_right ha' he0]
    obtain ⟨h₁,h₂⟩ := energy_ext C hu he hg hu' hv' hp hq hpq
      ((h _ (disturbance Δ u₀ / m) (by positivity) (phys_symm C.kHerm C.kHerm (psd_of_gap hu.le C.wGap).isHermitian) (phys_double C c hm hmL i)).trans hG)
    rcases le_total (S u) (S v) with hh | hh
    · refine ⟨v,Or.inr hvK,hv',h₂,hgain.trans ?_⟩
      change _ ≤ S v
      linarith only [mul_le_mul_of_nonneg_left hh hp0.le,congrArg (fun r : ℝ => r*S v) hpq]
    · refine ⟨u,Or.inl huK,hu',h₁,hgain.trans ?_⟩
      change _ ≤ S u
      linarith only [mul_le_mul_of_nonneg_left hh hq0.le,congrArg (fun r : ℝ => r*S u) hpq]


end Hubbard.GraphPair.Singlet
