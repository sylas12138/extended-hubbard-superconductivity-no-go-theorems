module
public import NoGo.PairMoment

@[expose] public section
noncomputable section
namespace Hubbard.GraphPair.Singlet
open Matrix Finset Reflect Reflect.SpinBound Reflect.Extended Cost Rotation SpinBasis
open scoped ComplexOrder
variable {Δ R : ℕ} {t₀ u₀ b₀ w₀ : ℝ} {L : Graph Δ}
variable {x z : State L} {m M : ℕ} {f : Family L}

open SpinTurn
variable {i : Site L} {T : Op L} {S : Mat Spin} {O : Matrix3}

lemma sig_rotate (hw : Implements (spin L) S T) (hd : S.det = 1)
    (f : Family L) (m : ℕ) (i : Site L) (z : State L) :
    sig f m i (T z) = sig f m i z := by
  have ident (B : Mat Spin) :
      (S*B*Sᵀ) 0 1 - (S*B*Sᵀ) 1 0 = B 0 1 - B 1 0 := by
    calc
      _ = S.det * (B 0 1 - B 1 0) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.det_fin_two]
        ring
      _ = _ := by rw [hd,one_mul]
  let A (v : State L) := amplitudes f m i v
  have h : A (T z) 0 1 - A (T z) 1 0 = A z 0 1 - A z 1 0 := by
    unfold A
    rw [covariance hw,ident]
  have he := congrArg Complex.re h
  rw [Complex.sub_re,Complex.sub_re] at he
  exact congrArg (fun r : ℝ => r / 2) he

lemma quiet_rotate {d : ℝ} (hw : Implements (spin L) S T) (ho : Rotates T O)
    (hq : Quiet m i d z) : Quiet m i d (T z) := by
  unfold Quiet
  rw [ho.variance hw.unitary]
  exact hq

/-- The uniform energy tolerance may shrink with segment length. The variance
threshold is independent of that length. Only spin SU(2) is used. -/
theorem force (Δ R : ℕ) {t₀ u₀ b₀ w₀ c : ℝ} (ht : 0 < t₀) (hb : 0 < b₀)
    (hc : 0 < c) (hm : 0 < m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {L : Graph Δ} (C : Couplings L t₀ u₀ b₀ w₀ R)
      (x z : State L) (i : Site L) (f : Family L), m ≤ L.n →
      L.Bipartite → Canonical (phys C.K C.K C.W) x → overlap z z = 1 →
      deltaE C.K C.W x z ≤ ε → (∀ j : Fin m, ∑ k, ‖f (lineSite i j) k‖^2 ≤ 1) →
      c ≤ sig f m i z → ∃ j : Option Bool, (c/2)^4/26 ≤ axisVar (component j m i) z := by
  let p := c / 2
  let d := p^4 / 26
  have hp : 0 < p := by unfold p; positivity
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨ε,hε,hK⟩ := one_sided_uniform Δ R (u₀:=u₀) (w₀:=w₀) ht hb hm hd
  refine ⟨ε,hε,?_⟩
  intro L C x z i f hl he hg hz hx hf ha
  have mixed (v : State L) (hv : overlap v v = 1) (he' : deltaE C.K C.W x v ≤ ε)
      (hqv : Quiet m i d v) (hcv : Centered m i v) :
      ‖amp f 0 1 m i v‖ ≤ p := by
    have hh := hK C x v i f hl he hg hv he' hf
    have hlw := hqv.transverse hcv hv
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hp.le
    unfold d at hh hlw
    linarith only [hh,hlw]
  by_contra! h
  have hq : Quiet m i d z := quiet_of_small h
  obtain ⟨D,_,hD,_⟩ := spin_rotation L quarter_columns
  have hs := spins_of_quarter hD
  obtain ⟨S,W,O,hdW,hW,hO,hcenter⟩ := center_spin hD.unitary hs m i z
  let v := W z
  have hv : overlap v v = 1 := (hW.unitary _ _).trans hz
  have hvE : deltaE C.K C.W x v ≤ ε := (hW.delta _ _ _ _).trans_le hx
  have hqv := quiet_rotate hW hO hq
  have h₁ := mixed v hv hvE hqv hcenter
  have ho := quarter_rotates hD.unitary hs
  have h₂ := mixed (D (D v)) ((hD.unitary _ _).trans ((hD.unitary _ _).trans hv))
    ((hD.delta _ _ _ _).trans_le ((hD.delta _ _ _ _).trans_le hvE))
    (quiet_rotate hD ho (quiet_rotate hD ho hqv)) (hcenter.twice hD.unitary hs)
  rw [(Rotation.swap hD.unitary hs f m i v).1,norm_neg] at h₂
  have heq : c ≤ sig f m i v := ha.trans_eq (sig_rotate hW hdW f m i z).symm
  have ha' : signal f 0 1 m i v ≤ p := (Complex.re_le_norm _).trans h₁
  have hb' : -signal f 1 0 m i v ≤ p := (neg_le_abs _).trans
    ((Complex.abs_re_le_norm _).trans h₂)
  unfold sig at heq
  unfold p at ha' hb'
  linarith only [hc,heq,ha',hb']

end Hubbard.GraphPair.Singlet
