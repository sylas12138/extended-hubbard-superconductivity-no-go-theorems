module
public import NoGo.TripletWindow
@[expose] public section
/-!
# Finite-volume reduction for the full spin-triplet Gram matrix
The window implication is isolated here and discharged in TripletUnrestricted.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound Measurement
open scoped ComplexOrder
variable {Δ R r : ℕ} {G : Graph Δ} {l u b w : ℝ}

theorem outside_card {m B : ℕ} (o : Site G) (h : m + m * ballBound Δ B ≤ G.n) :
    m ≤ (outside m B o).card := by
  let d : Fin m → Finset (Site G) := fun i => ball B (lineSite o i)
  have hd : (univ.biUnion d).card ≤ m * ballBound Δ B := by
    simpa only [card_univ,Fintype.card_fin] using
      card_biUnion_le_card_mul univ d (ballBound Δ B) (fun i _ => ball_card B (lineSite o i))
  have hs : (univ : Finset (Site G)) ⊆ outside m B o ∪ univ.biUnion d := by
    intro j hj
    by_cases hj' : ∀ k : Fin m, j ∉ ball B (lineSite o k)
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hj,hj'⟩))
    push Not at hj'
    obtain ⟨k,hk⟩ := hj'
    exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨k,mem_univ _,hk⟩))
  have hle := (card_le_card hs).trans (card_union_le _ _)
  simp only [card_univ, Site, Fintype.card_fin] at hle
  omega

theorem window_contraction {m : ℕ} (hm : m ≤ G.n) (B : ℕ) (o : Site G)
    (s t : Spin) (x v : State G) (hx : overlap x x = 1) (hv : overlap v v = 1)
    (z : Fin m → ℂ) :
    ∑ j : ↥(outside m B o), ‖∑ i : Fin m, z i *
      amplitude x v s t (lineSite o i) j.val‖^2 ≤ ∑ i, ‖z i‖^2 := by
  exact amplitude_contraction (e:=fun i : Fin m => lineSite o i)
    (f:=fun j : ↥(outside m B o) => j.val) (lineSite_inj hm o)
    Subtype.val_injective s t x v hx hv z

/-- A test before normalization, so all three bounds are homogeneous. -/
def TrialAt (C : Couplings G l u b w R) (x : State G) (r m : ℕ) (σ ε : ℝ) : Prop :=
  ∃ (y : State G) (o : Site G) (F : TripFamily G r) (a : Index),
    0 < dotR y y ∧
    e0 C.K C.W y - e0 C.K C.W x * dotR y y ≤ ε * dotR y y ∧
    σ * dotR y y ≤ dotR y (lineOp (F.D a) m o y)

lemma TrialAt.normalize {C : Couplings G l u b w R} {x : State G} {m : ℕ} {σ ε : ℝ}
    (h : TrialAt C x r m σ ε) :
    ∃ (z : State G) (o : Site G) (F : TripFamily G r) (a : Index),
      overlap z z = 1 ∧ deltaE C.K C.W x z ≤ ε ∧ σ ≤ dotR z (lineOp (F.D a) m o z) := by
  obtain ⟨y,o,F,a,hy,he,hs⟩ := h
  refine ⟨unitState y,o,F,a,unit_overlap hy,?_,?_⟩
  · rw [deltaE,e0,unit_scale _ hy,sub_le_iff_le_add,div_le_iff₀ hy]
    unfold e0 at *
    linarith only [he]
  · rw [unit_scale _ hy,le_div_iff₀ hy]
    exact hs

/-- Window transfer criterion. For a fixed density of matrix entries, the
local signal must be fixed BEFORE choosing the required segment length or energy.
The selected radius can depend on those two functions. -/
def WindowTransfer (Δ R : ℕ) (l u b w η : ℝ) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∀ (N : ℕ → ℕ) (ε : ℕ → ℝ), (∀ i, 0 < ε i) →
    ∃ K B : ℕ, 0 < K ∧ ∀ {G : Graph Δ} (C : Couplings G l u b w R)
      (x v : State G) (s t : Spin) (o : Site G),
      AtBottom (phys C.K C.K C.W) x → overlap x x = 1 → overlap v v = 1 →
      K ≤ G.n → K ≤ (outside K B o).card →
      (∀ z : Fin K → ℂ, ∑ j : ↥(outside K B o), ‖∑ i : Fin K, z i *
        amplitude x v s t (lineSite o i) j.val‖^2 ≤ ∑ i, ‖z i‖^2) →
      η * (K : ℝ) < ∑ i : Fin K, ∑ j ∈ outside K B o,
        ‖amplitude x v s t (lineSite o i) j‖^2 →
      ∃ r m : ℕ, N r ≤ m ∧ m ≤ G.n ∧ TrialAt C x r m σ (ε r)

theorem unrestricted_of_transfer (Δ R : ℕ) {l u b w ρ : ℝ}
    (hl : 0 < l) (hb : 0 < b) (hρ : 0 < ρ)
    (htransfer : WindowTransfer Δ R l u b w (ρ/8)) :
    ∃ V : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x : State G),
      V ≤ G.n → G.Bipartite → Canonical (phys C.K C.K C.W) x →
      0 ≤ unrestricted x ∧ unrestricted x < ρ * G.n := by
  obtain ⟨σ,hσ,hbridge⟩ := htransfer
  choose N ε hp hcut using fun r => component_uniform Δ R r (u:=u) (w:=w) hl hb hσ
  obtain ⟨K,B,hK,ht⟩ := hbridge N ε hp
  obtain ⟨M,hM⟩ := remote_window Δ R K B hK (u:=u) (w:=w) hl hb hρ
  refine ⟨M+(K+K*ballBound Δ B), ?_⟩
  intro G C x hV he hg
  refine ⟨(gram_dual_majorant (allBonds G) (all_nonempty G) x).1,?_⟩
  by_contra! hc
  obtain ⟨v,s,t,o,hv,hKG,hamp⟩ := hM C x (by omega) he hg hc
  have bot := canonical_bottom he C.kzero C.kHerm (psd_of_gap hb.le C.wGap) hg
  obtain ⟨r,m,hm,hmg,hy⟩ := ht C x v s t o bot hg.1.1 hv hKG
    (outside_card o (by omega)) (window_contraction hKG B o s t x v hg.1.1 hv) hamp
  obtain ⟨z,i,F,a,hz,hE,hs⟩ := hy.normalize
  exact (hcut r C x z i F a hm hmg he hg hz hE).not_ge hs

#print axioms outside_card
#print axioms window_contraction
#print axioms TrialAt.normalize
#print axioms unrestricted_of_transfer
end Hubbard.GraphPair.Reflect.Extended.Triplet
