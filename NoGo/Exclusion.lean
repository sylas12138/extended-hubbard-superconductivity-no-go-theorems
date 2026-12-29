module
public import NoGo.Boost
@[expose] public section

/-! # The score contradiction at two different lengths

This is the finite-component extension of the variational argument in
FullDensity.lean, Lemma 3 and Theorem no_persistent (B. Fauseweh,
CC BY 4.0). The spin rotation is allowed to depend on both the state and the
observables. The threshold is imposed on total excitation, never on its density.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended
open Finset Measurement

theorem exclude (Δ R r : ℕ) {l u b w : ℝ} (hb : 0 < b)
    {J : Type} [Fintype J] (Good : ∀ G : Graph Δ, Probe G r J → Prop)
    {a v : ℝ} (ha : 0 < a) (hv : 0 < v)
    (hforce : ∀ m : ℕ, 0 < m → ∃ ε : ℝ, 0 < ε ∧
      ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x z : State G) (i : Site G)
        (P : Probe G r J), m ≤ G.n → G.Bipartite →
        Canonical (phys C.K C.K C.W) x → overlap z z = 1 →
        deltaE C.K C.W x z ≤ ε → Good G P → a ≤ P.value m i z →
        ∃ (y : State G) (j : J), overlap y y = 1 ∧
          deltaE C.K C.W x y = deltaE C.K C.W x z ∧ P.score a m i y = P.score a m i z ∧
          v ≤ axisVar (lineOp (P.M j) m i) y)
    (hstart : ∀ m : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε →
      ∃ (G : Graph Δ) (C : Couplings G l u b w R) (x z : State G)
        (i : Site G) (P : Probe G r J), m ≤ G.n ∧ G.Bipartite ∧
        Canonical (phys C.K C.K C.W) x ∧ overlap z z = 1 ∧
        deltaE C.K C.W x z ≤ ε ∧ Good G P ∧
        a * (1 + Fintype.card J) ≤ P.value m i z) : False := by
  let γ := a*v^2/8
  let d : ℝ := 1+2*a*Fintype.card J
  have hγ : 0 < γ := by unfold γ; positivity
  have hd : 0 < d := by unfold d; positivity
  choose! tol htol hK using hforce
  let ε (m : ℕ) := min (tol m) (1 / (m:ℝ))
  have hε (m : ℕ) (hm : 0 < m) : 0 < ε m := lt_min (htol m hm) (by positivity)
  let lo := a * (1 + Fintype.card J)
  let scores (m : ℕ) : Set ℝ := {y |
    ∃ (G : Graph Δ) (C : Couplings G l u b w R) (x z : State G)
      (i : Site G) (P : Probe G r J), m ≤ G.n ∧ G.Bipartite ∧
      Canonical (phys C.K C.K C.W) x ∧ overlap z z = 1 ∧
      deltaE C.K C.W x z ≤ ε m ∧ Good G P ∧ lo ≤ y ∧ P.score a m i z = y}
  have hne (m : ℕ) (hm : 0 < m) : (scores m).Nonempty := by
    obtain ⟨G,C,x,z,i,P,hG,he,hg,hz,hx,hP,hD⟩ := hstart m hm (ε m) (hε m hm)
    exact ⟨_,G,C,x,z,i,P,hG,he,hg,hz,hx,hP,hD.trans (P.signal_le_score ha.le m i z),rfl⟩
  have hbdd (m : ℕ) (hm : 0 < m) : BddAbove (scores m) := by
    refine ⟨1+a*Fintype.card J,?_⟩
    rintro _ ⟨G,C,x,z,i,P,_,_,_,hz,_,_,_,rfl⟩
    exact (P.score_le ha.le hm i hz).trans (add_le_add_left (P.value_le hm i hz) _)
  have hlo (m : ℕ) (_ : 0 < m) : ∀ y ∈ scores m, lo ≤ y := by
    rintro _ ⟨_,_,_,_,_,_,_,_,_,_,_,_,hy,_⟩
    exact hy
  obtain ⟨k,hk,hnear⟩ := near_extrema scores hγ hne hbdd hlo
  let δ := min (ε k / 8) (γ/d)
  have hd' : 0 < δ := lt_min (div_pos (hε k hk) (by norm_num)) (div_pos hγ hd)
  let M := cost Δ R r u w
  have hM : 0 ≤ M := cost_nonneg _ _ _ _ _
  obtain ⟨N,hN⟩ := exists_nat_gt ((1+M)/δ)
  let q := N + 1
  let m := q*k
  have hq : 0 < q := Nat.succ_pos _
  have hm : 0 < m := Nat.mul_pos hq hk
  have hqm : N + 1 ≤ m := Nat.le_mul_of_pos_right q hk
  have hδ : (1+M)/m ≤ δ := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hm),mul_comm δ]
    exact ((div_lt_iff₀ hd').mp (hN.trans_le (Nat.cast_le.mpr (by omega : N ≤ m)))).le
  have hcost : M/m ≤ δ :=
    (div_le_div_of_nonneg_right (by linarith : M ≤ 1+M) (by positivity)).trans hδ
  obtain ⟨_,⟨G,C,x,z,i,P,hG,he,hg,hz,hx,hP,hscore,rfl⟩,hclose⟩ := hnear m hm
  have hD : a ≤ P.value m i z := by
    unfold lo at hscore
    linarith only [hscore.trans (P.score_le ha.le hm i hz)]
  obtain ⟨y,j,hy,hyE,hyS,hvar⟩ := hK m hm C x z i P hG he hg hz
    (hx.trans (min_le_left _ _)) hP hD
  obtain ⟨z',hz',hzE,hgrowth⟩ := P.gain C hb ha hv hm hG he hg hy i hvar
  rw [hyE] at hzE
  rw [hyS] at hgrowth
  have henergy : deltaE C.K C.W x z' ≤ ε k := by
    have hh : δ ≤ ε k / 8 := min_le_left _ _
    have hl : deltaE C.K C.W x z ≤ δ :=
      (hx.trans (min_le_right _ _)).trans ((div_le_div_of_nonneg_right
        (le_add_of_nonneg_right hM) (by positivity)).trans hδ)
    change deltaE C.K C.W x z' ≤ 4 * (deltaE C.K C.W x z + M/m) at hzE
    linarith only [hzE,hl,hcost,hh]
  obtain ⟨s,hs⟩ := P.split ha.le hk hq i z'
  let i' := lineSite i (k*s.val)
  have hstep : P.score a m i z + γ ≤ P.score a k i' z' := by
    apply le_trans _ hs
    have hh : d*(M/m) ≤ γ := by
      rw [mul_comm d]
      exact (le_div_iff₀ hd).mp (hcost.trans (min_le_right _ _))
    change P.score a m i z + a*v^2/4 - d*(M/m) ≤ P.score a m i z' at hgrowth
    change _ ≤ P.score a m i z'
    linarith only [hgrowth,hh,show γ = a*v^2/8 from rfl]
  have hmem : P.score a k i' z' ∈ scores k :=
    ⟨G,C,x,z',i',P,(Nat.le_mul_of_pos_left k hq).trans hG,he,hg,hz',henergy,hP,
      hscore.trans ((le_add_of_nonneg_right hγ.le).trans hstep),rfl⟩
  exact (hclose.trans_le hstep).not_ge (le_csSup (hbdd k hk) hmem)

end Hubbard.GraphPair.Reflect.Extended
