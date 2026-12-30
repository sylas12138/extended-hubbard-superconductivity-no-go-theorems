module
public import NoGo.TripletBuffered
public import NoGo.TripletCutScale
public import NoGo.TripletCutSeparated
@[expose] public section
/-! # Fix all measurement parameters before the parent scale and the volume -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound Measurement
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {Δ K B : ℕ} {G : Graph Δ} {ι : Type}

variable {R : ℕ} {l u b w : ℝ} {N : ℕ → ℕ} {ε : ℕ → ℝ}

theorem cut_of_filter (hb : 0 < b) {η : ℝ} (hη : 0 < η) (h1 : η ≤ 1)
    (hε : ∀ i, 0 < ε i)
    (hw : ∀ (m : ℕ) (α t : ℝ), 0 < α → 0 < t → ∃ d, FilterWindow Δ R m l u b w α t d) :
    LocalCut Δ R l u b w η (((η^4/2)/4)/4) N ε := by
  apply localCut_of_window hη
  intro k q hk hq hN
  let g := (η^4/2)/4
  have hg : 0 < g := by unfold g; positivity
  have hg' : g ≤ 1 := by
    have h4 := pow_le_pow_left₀ hη.le h1 4
    unfold g
    linarith
  let M : ℝ := Fintype.card ((Fin q × Fin k) → Bool)
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  let p₀ := (g/2)/M
  have hp : 0 < p₀ := by unfold p₀; positivity
  have hsize : M * p₀ ≤ g/2 := (mul_div_cancel₀ _ hM.ne').le
  let α := 32/(g*p₀)
  have ha : 0 < α := by unfold α; positivity
  have ha1 : 32 ≤ α*g*p₀ := by
    rw [mul_assoc,div_mul_cancel₀ _ (mul_pos hg hp).ne']
  obtain ⟨d,hd⟩ := hw (q*k) α (ε (3*k)) ha (hε _)
  refine ⟨d,?_⟩
  intro G K B n C F e i hB he hx hscore
  exact Frame.Separated.trial C hb hx (F.cut_sep e i d hB) (he.win_block i)
    (F.cutSites_card e i) hk hq hN hε (a:=η^4/2) hg hg' hp hsize ha ha1 hd hscore

#print axioms cut_of_filter
end Hubbard.GraphPair.Reflect.Extended.Triplet
