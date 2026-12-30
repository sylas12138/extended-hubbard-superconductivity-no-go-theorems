module
public import NoGo.TripletMeasure
@[expose] public section
/-! # The physical trial certified by a buffered anchor block -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound Measurement
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {Δ K B : ℕ} {G : Graph Δ} {ι : Type}

open scoped Fin.CommRing
variable {q k d R : ℕ} {l u b w : ℝ} {N : ℕ → ℕ} {ε : ℕ → ℝ}

theorem Frame.Separated.trial
    (C : Couplings G l u b w R) (hb : 0 < b) {F : Frame G K B} (hbot : AtBottom (phys C.K C.K C.W) F.x)
    {e : Fin q × Fin k ↪ Fin K} {X : Finset (Site G)} {Y : Op G}
    (h : F.Separated e X (univ \ enlarged d X) Y)
    (hcon : Consecutive (finProdFinEquiv.symm.toEmbedding.trans e))
    (hx : X.card ≤ q*k) (hk : 0 < k) (hq : 0 < q)
    (hN : N (3*k) ≤ q*k) (hε : ∀ i, 0 < ε i)
    {a pmin α : ℝ} (hg : 0 < a/4) (h1 : a/4 ≤ 1) (hp : 0 < pmin)
    (hsize : (Fintype.card ((Fin q × Fin k) → Bool) : ℝ)*pmin ≤ (a/4)/2)
    (ha : 0 < α) (ha1 : 32 ≤ α*(a/4)*pmin)
    (hw : FilterWindow Δ R (q*k) l u b w α (ε (3*k)) d)
    (hs : (Fintype.card (Fin q):ℝ)*a ≤ ∑ i : Fin q,
      let A := pairMean (fun j : Fin k => F.A (e (i,j)))
      dotR (Y (Y F.x)) (A (A F.x))) :
    Hit C F.x ((a/4)/4) N ε := by
  let : NeZero k := ⟨hk.ne'⟩
  obtain ⟨r,v,t,hr,hh⟩ := F.four_axes Y (fun i j => e (i,j)) hs
  let f (_ : Fin q) (j : Fin k) := r-j
  have hinv : Function.Involutive (perm f) := by
    rintro ⟨i,j⟩
    simp only [perm,f,hr]
  have h0 : 0 < q*k := Nat.mul_pos hq hk
  have hi : 0 < Fintype.card (Fin q × Fin k) := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using h0
  have hm : q*k ≤ G.n := by
    have hK := Fintype.card_le_of_embedding e
    simp only [Fintype.card_prod,Fintype.card_fin] at hK
    exact hK.trans F.hK
  obtain ⟨E,hE,he,hbE,hmass,hval,hpos,hscore⟩ :=
    h.measure (perm f) hinv v t (g:=a/4) hi hh
  obtain ⟨o,z,hz,hz'⟩ := F.test_probe e f v t hcon
  refine hit_of_outcomes C hb F.x F.hx hbot hε o F.s f z hN h0 hm hz
    _ _ hg h1 hp hsize ha ha1 hmass hval hpos hscore ?_
  intro y _ _
  have hS := povm_probe_at (F.test_at e (perm f) v t h.inside) y
  rw [hz' y] at hS
  unfold povmVal povmMass
  rw [hz' y]
  exact hw C F.x X _ (E y) F.hx hbot hx hS (hE y)
    (quadrature_symm _ _) (probeS_bound _ _ _ _ h0 hm (hz y)) (he y) (hbE y)

#print axioms Frame.Separated.trial
end Hubbard.GraphPair.Reflect.Extended.Triplet
