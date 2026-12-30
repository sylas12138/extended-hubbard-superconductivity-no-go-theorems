module
public import NoGo.TripletCutGeometry
@[expose] public section
/-! # Selecting the finite parent length after fixing an interior window -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound Measurement
open scoped ComplexOrder Matrix
variable {Δ R : ℕ} {l u b w η σ : ℝ} {N : ℕ → ℕ} {ε : ℕ → ℝ}

theorem cut_scale {q k : ℕ} (hq : 0 < q) (hk : 0 < k) (hη : 0 < η) (d : ℕ) :
    ∃ n : ℕ, 0 < n ∧
       2 / (((n*q : ℕ):ℝ)*k) + 2 * ((d:ℝ) / (((n*q : ℕ):ℝ)*k)) ≤ η^4 / 4 := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((2 + 2*(d:ℝ)) / (η^4/4))
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have hpos : 0 < n := by exact_mod_cast hn'
  refine ⟨n,hpos,?_⟩
  rw [← mul_div_assoc, ← add_div, div_le_iff₀ (by positivity)]
  apply ((div_lt_iff₀ (by positivity : 0 < η^4/4)).mp hn).le.trans
  rw [mul_comm (n:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast (Nat.le_mul_of_pos_right n hq).trans (Nat.le_mul_of_pos_right _ hk)

/-- The radius is chosen at a fixed interior width, before the full parent length,
graph and witness frame are fixed. -/
theorem localCut_of_window (hη : 0 < η)
    (h : ∀ (k q : ℕ), 0 < k → 0 < q → N (3*k) ≤ q*k → ∃ b₀ : ℕ,
      ∀ {G : Graph Δ} {K B n : ℕ} (C : Couplings G l u b w R)
        (F : Frame G K B) (e : Fin ((n*q)*k) ↪ Fin K) (i : Fin n),
        b₀ ≤ B → Consecutive e → AtBottom (phys C.K C.K C.W) F.x →
        (Fintype.card (Fin q):ℝ)*(η^4/2) ≤ (∑ u : Fin q,
          let D := pairMean (fun j : Fin k => F.A (win e i (u,j)))
          dotR (F.cutY e i b₀ (F.cutY e i b₀ F.x)) (D (D F.x))) →
        Hit C F.x σ N ε) :
    LocalCut Δ R l u b w η σ N ε := by
  intro k hk
  let q := N (3*k) + 1
  have hq : 0 < q := Nat.succ_pos _
  have hN : N (3*k) ≤ q*k :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_right q hk)
  obtain ⟨b₀,hwin⟩ := h k q hk hq hN
  obtain ⟨n,hn,hscale⟩ := cut_scale hq hk hη ((q*k)*ballBound Δ b₀)
  refine ⟨n*q,b₀,(q*k)*ballBound Δ b₀,Nat.mul_pos hn hq,hscale,?_⟩
  intro G K B C F e hB he hx
  refine ⟨F.cutParent e b₀, F.cutParent_card e b₀, ?_⟩
  intro hs
  obtain ⟨i,hi⟩ := F.cut_score e b₀ hn hs
  exact hwin C F e i hB he hx hi

end Hubbard.GraphPair.Reflect.Extended.Triplet
