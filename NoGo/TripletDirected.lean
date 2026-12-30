module
public import NoGo.TripletLocalStep
@[expose] public section
/-! # Realizing oriented equal-spin signals in the released local family -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound Measurement
variable {Δ R k p m r : ℕ} {G : Graph Δ} {l u b w : ℝ}

lemma trip_same (s : Spin) (x y : Site G) :
    tripOp x y (s,s) = ann (y,s) * ann (x,s) := by
  unfold tripOp
  module

def directedTest (o : Site G) (s : Spin) (j : Fin m → Site G) (z : Fin m → ℂ) : Op G :=
  (m:ℂ)⁻¹ • ∑ i : Fin m, z i • (ann (lineSite o i,s) * ann (j i,s))

/-- No injectivity of the *partner* map is required. This also allows zero
coefficients, fixed points and oppositely directed copies of the same pair. -/
theorem directed_as_line (o : Site G) (s : Spin) (j : Fin m → Site G) (z : Fin m → ℂ)
    (hm : m ≤ G.n) (hj : ∀ i : Fin m, Near r (lineSite o i) (j i)) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ∃ F : TripFamily G r, lineOp (F.D (s,s)) m o = directedTest o s j z := by
  have h (a : Site G) : ∃ (x : Site G) (c : ℂ), Near r a x ∧ ‖c‖ ≤ 1 ∧
      ∀ i : Fin m, lineSite o i = a → x = j i ∧ c = z i := by
    by_cases ha : ∃ i : Fin m, lineSite o i = a
    · obtain ⟨i,rfl⟩ := ha
      refine ⟨j i,z i,hj i,hz i,?_⟩
      intro t ht
      have hti : t = i := lineSite_inj hm o ht
      subst t
      exact ⟨rfl,rfl⟩
    · exact ⟨a,0,Near.refl r a,by simp,fun i hi => False.elim (ha ⟨i,hi⟩)⟩
  choose x c hx hc he using h
  let F : TripFamily G r := ⟨x,id,c,hx,Near.refl r,hc⟩
  refine ⟨F,?_⟩
  unfold lineOp directedTest
  congr 1
  refine sum_congr rfl (fun i _ => ?_)
  obtain ⟨h1,h2⟩ := he _ i rfl
  simp only [F,TripFamily.D,h1,h2,id_eq,trip_same]

lemma child_distance (o : Site G) (f : Fin p → Fin k → Fin k) (i : Fin (p*k)) :
    let a := (finProdFinEquiv (m:=p) (n:=k)).symm i
    Near (3*k) (lineSite o i) (lineSite o (finProdFinEquiv (a.1,f a.1 a.2)).val) := by
  obtain ⟨⟨u,v⟩,rfl⟩ := (finProdFinEquiv (m:=p) (n:=k)).surjective i
  simp only [Equiv.symm_apply_apply]
  have he (j : Fin k) : lineSite o (finProdFinEquiv (u,j)).val =
      lineSite (lineSite o (k*u.val)) j := lineSite_add o _ _
  rw [he,he]
  exact (lineSite_close _ _ _).mono (by omega)

def internalPartner (o : Site G) (f : Fin p → Fin k → Fin k) (i : Fin (p*k)) : Site G :=
  let a := (finProdFinEquiv (m:=p) (n:=k)).symm i
  lineSite o (finProdFinEquiv (a.1,f a.1 a.2)).val

theorem hit_of_directed {C : Couplings G l u b w R} {x y : State G}
    {σ : ℝ} {N : ℕ → ℕ} {ε : ℕ → ℝ}
    (o : Site G) (s : Spin) (f : Fin p → Fin k → Fin k) (z : Fin (p*k) → ℂ)
    (hN : N (3*k) ≤ p*k) (hm : p*k ≤ G.n) (hz : ∀ i, ‖z i‖ ≤ 1)
    (hn : overlap y y = 1) (hE : deltaE C.K C.W x y ≤ ε (3*k))
    (hh : σ ≤ dotR y (directedTest o s (internalPartner o f) z y)) :
    Hit C x σ N ε := by
  obtain ⟨F,hF⟩ := directed_as_line o s (internalPartner o f) z hm (r:=3*k)
    (child_distance o f) hz
  refine ⟨3*k,p*k,hN,hm,y,o,F,(s,s),?_,?_,?_⟩
  · rw [normalized_dot hn]; exact zero_lt_one
  · rw [normalized_dot hn,mul_one,mul_one]
    exact hE
  · rw [normalized_dot hn,mul_one,hF]
    exact hh
#print axioms directed_as_line
#print axioms hit_of_directed
end Hubbard.GraphPair.Reflect.Extended.Triplet
