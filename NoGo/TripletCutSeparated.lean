module
public import NoGo.TripletSeparated
public import NoGo.TripletCutGeometry
@[expose] public section
/-! # The common geometric cut satisfies all fermion support and commutation conditions -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound Measurement
variable {Δ K B n q k : ℕ} {G : Graph Δ}

namespace Frame
variable (F : Frame G K B) (e : Fin ((n*q)*k) ↪ Fin K) (i : Fin n) (b₀ : ℕ)

lemma cut_retained_ne {j : Fin (n*q) × Fin k} (hj : j ∉ F.cutDel e i b₀)
    (a : Fin q × Fin k) : grid e j ≠ win e i a := by
  intro h
  have hr := F.cut_retained e i b₀ hj
  rw [h] at hr
  exact disjoint_left.mp (F.cut_disjoint e i b₀) (F.mem_cutSites e i a) hr

lemma cut_commute (P : Op G)
    (h : ∀ j, j ∉ F.cutDel e i b₀ → Commute (F.A (grid e j)) P) :
    Commute (F.cutY e i b₀) P := by
  unfold cutY trimmed pairMean
  refine Commute.smul_left (Commute.sum_left _ _ _ ?_) _
  intro j _
  split
  · exact Commute.zero_left _
  · exact h j ‹_›

theorem cut_sep (hB : b₀ ≤ B) :
    F.Separated (win e i) (F.cutSites e i) (F.cutFar e i b₀) (F.cutY e i b₀) := by
  have hr := F.cut_exterior e i b₀ hB
  refine ⟨F.cut_disjoint e i b₀, F.mem_cutSites e i, hr, ?_, ?_, ?_, ?_⟩
  · unfold cutY trimmed pairMean
    refine EvenAt.scale (EvenAt.sum ?_) _
    intro j
    split
    · exact EvenAt.zero
    · rename_i hj
      exact (F.d_odd _ hr (grid e j)).join (OddAt.destroy (F.cut_retained e i b₀ hj) F.s)
  · exact trimmed_bound (fun j => F.A (grid e j))
      (fun j => anchor_bound F.s F.t F.Q F.hQ (grid e j)) _
  · intro a b
    exact F.cut_commute e i b₀ _ (fun _ _ => F.anchor_edge _ _ _)
  · intro a b
    exact F.cut_commute e i b₀ _ (fun _ hj =>
      F.anchor_dag_edge (F.cut_retained_ne e i b₀ hj a) (F.cut_retained_ne e i b₀ hj b))

end Frame
end Hubbard.GraphPair.Reflect.Extended.Triplet
