module
public import NoGo.PairWeight

@[expose] public section
noncomputable section
namespace Hubbard.GraphPair.Singlet
open Matrix Finset Reflect Reflect.SpinBound Reflect.Extended Cost Rotation SpinBasis
open scoped ComplexOrder
variable {Δ R : ℕ} {t₀ u₀ b₀ w₀ : ℝ} {L : Graph Δ}
variable {x z : State L} {m M : ℕ} {f : Family L}

/-- Dual bound, uniform in graph, orbital flux, allowed density interaction,
ground state, normalized test vector, and the separation of the endpoints. -/
theorem weight_bound (Δ R : ℕ) {t₀ u₀ b₀ w₀ ρ : ℝ}
    (ht : 0 < t₀) (hb : 0 < b₀) (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ {L : Graph Δ} (C : Couplings L t₀ u₀ b₀ w₀ R),
      N ≤ L.n → L.Bipartite → ∀ (x v : State L), Canonical (phys C.K C.K C.W) x →
      dotR v v ≤ 1 → ∑ i, ∑ j, ‖weight x v i j‖^2 < ρ * (L.n:ℝ) := by
  by_contra! h
  let a := min (ρ^2/8) 1
  have ha : 0 < a := lt_min (by positivity) zero_lt_one
  refine Singlet.exclude (Δ:=Δ) (R:=R) (t₀:=t₀) (u₀:=u₀) (w₀:=w₀) hb ha
    (min_le_right _ _) (b:=(a/2)^4/26) (by positivity) (fun m hm => force Δ R ht hb ha hm) ?_
  intro m hm ε hε
  obtain ⟨M,hM⟩ := exists_nat_gt (1/ε)
  obtain ⟨K,hK⟩ := exists_nat_gt ((price Δ u₀ w₀ * ((M:ℝ)+1))^2)
  obtain ⟨G,C,hG,he,x,v,hg,hv,hbig⟩ := h (m+K+4)
  have hk : price Δ u₀ w₀ * ((M:ℝ)+1) < Real.sqrt G.n :=
    Real.lt_sqrt_of_sq_lt (hK.trans_le (Nat.cast_le.mpr (by omega)))
  have hf := balanced_orbit (normalized_dot hg.1.1).le hv
  have ht' : ρ ≤ dotR v (average (orbit x v) 0 1 x) := by
    rw [avg_weight,le_inv_mul_iff₀ (Nat.cast_pos.mpr G.pos),mul_comm]
    exact hbig
  obtain ⟨z,i,hz,hx,hs⟩ := segment_trialExt C hb (by omega) he hg hf
    (sym_orbit x v) hm hk hρ hv ht'
  refine ⟨G,C,x,z,i,orbit x v,by omega,he,hg,hz,hx.trans ?_,fun j => hf.1 _,?_⟩
  · rw [div_le_iff₀ (by positivity),mul_comm]
    exact ((div_lt_iff₀ hε).mp (hM.trans_le (by linarith))).le
  · exact le_trans (by linarith only [show a ≤ ρ^2/8 from min_le_left _ _]) hs

end Hubbard.GraphPair.Singlet
