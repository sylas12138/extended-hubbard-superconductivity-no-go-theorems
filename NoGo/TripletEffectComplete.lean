module
public import NoGo.TripletEffectFilter
public import NoGo.TripletLR
public import NoGo.TripletSpectralFilter
@[expose] public section

/-!
# Closing the remote-effect window

First fix a uniform spectral first-moment bound. The positive-frequency
filter then determines a finite time and an error. Only after both are
known do we choose the buffer. Nothing in this order depends on the
volume, graph, Hamiltonian, measured effect, or time mesh.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound Measurement
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem exists_filter_window (Δ R m : ℕ) (l u b w α ε : ℝ)
    (hb : 0 < b) (ha : 0 < α) (he : 0 < ε) :
    ∃ d, FilterWindow Δ R m l u b w α ε d := by
  have hM : 0 ≤ m * lrStrength Δ R u w :=
    mul_nonneg (Nat.cast_nonneg m) (lrStrength_nonneg _ _ _ _)
  obtain ⟨W,δ,_,hδ,hfilter⟩ := spectral_filter_uniform α ε _ ha he hM
  obtain ⟨d,hd⟩ := finite_propagation Δ R m W (l:=l) (u:=u) (w:=w) hb hδ
  refine ⟨d,?_⟩
  intro G C x X S F hx hbot hm hS hF hs hns hf hnf
  obtain ⟨hstatic,hdyn⟩ := hd C X S F hm hS hF hns hnf
  exact hfilter (phys C.K C.K C.W) S F x hx hbot
    (phys_symm C.kHerm C.kHerm (psd_of_gap hb.le C.wGap).isHermitian)
    hs hns hf hnf hstatic hdyn


/-- The remote-effect estimate (2), as a standalone physical-space
consequence. The mass cutoff, the target signal and the total excitation
tolerance are fixed before choosing a buffer. -/
theorem remote_effect_trial (Δ R m : ℕ) (l u b w g p₀ ε : ℝ)
    (hb : 0 < b) (hg : 0 < g) (hg1 : g ≤ 1) (hp : 0 < p₀) (he : 0 < ε) :
    ∃ d : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x : State G)
      (X : Finset (Site G)) (S F : Op G),
      overlap x x = 1 → AtBottom (phys C.K C.K C.W) x → X.card ≤ m →
      EvenAt X S → EvenAt (univ \ enlarged d X) F →
      (∀ a z, dotR a (S z) = dotR z (S a)) → OpBound S 1 →
      0 ≤ LinearMap.toMatrix' F → OpBound F 1 →
      p₀ ≤ dotR x (F x) → g*dotR x (F x)/2 ≤ dotR x (F (S x)) →
      ∃ z : State G, overlap z z = 1 ∧
        deltaE C.K C.W x z ≤ ε ∧ g/4 ≤ dotR z (S z) := by
  let α := 32 / (g*p₀)
  have ha : 0 < α := by unfold α; positivity
  obtain ⟨d,hd⟩ := exists_filter_window Δ R m l u b w α ε hb ha he
  refine ⟨d,?_⟩
  intro G C x X S F hx hbot hm hS hF hs hns hf hnf hp' hsig
  obtain ⟨Q,hQ,hq,hpQ,hE,hC,hv⟩ := hd C x X S F hx hbot hm hS hF hs hns hf hnf
  have hlarge : 32 ≤ α * g * dotR x (F x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hp' (mul_pos ha hg).le)
    rw [mul_assoc,div_mul_cancel₀ _ (mul_pos hg hp).ne']
  have hdisj : Disjoint X (univ \ enlarged d X) := by
    apply disjoint_left.mpr
    intro a ha ha'
    exact (mem_sdiff.mp ha').2 (mem_biUnion.mpr ⟨a,ha,mem_ball.mpr (Near.refl _ _)⟩)
  have hcomm : F (S x) = S (F x) := DFunLike.congr_fun (hS.comm hF hdisj).symm.eq x
  rw [hcomm,hs,dotR_comm (F x)] at hsig
  exact smoothed_trial _ Q S x he ha hg1 hlarge hx hbot
    (phys_symm C.kHerm C.kHerm (psd_of_gap hb.le C.wGap).isHermitian)
    hs hns hQ hq hpQ hE hC ((sub_le_sub hsig le_rfl).trans hv)

#print axioms exists_filter_window
#print axioms remote_effect_trial
end Hubbard.GraphPair.Reflect.Extended.Triplet
