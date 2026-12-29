module
public import NoGo.Trial
@[expose] public section
/-! # No macroscopic coherent signal for arbitrary fixed positive p

Every input consists of actual normalized orbitals on the physical graph,
one list per center. No spin rotation, energy, moment, or commutator
inequality is supplied as a hypothesis. -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended
open Finset
variable {Δ p r R m : ℕ} {G : Graph Δ} {l u b w : ℝ}

structure Composite (G : Graph Δ) (p r : ℕ) where
  f : Site G → Fin p → Orbital G
  c : Site G → ℂ
  orbit : ∀ i a, OnBall i r (f i a)
  weight : ∀ i, ‖c i‖ ≤ 1

namespace Composite
variable (F : Composite G p r)

def op (i : Site G) : Op G := F.c i • signal (F.f i)
lemma bounded (i : Site G) : LocalUnit i r (F.op i) :=
  (signal_unit (F.orbit i)).scale (F.weight i)

lemma lowers (i : Site G) : Lowers (2*p) (F.op i) :=
  Lowers.scale (signal_lowers (F.f i)) _

def probe : Probe G r (Components p) where
  D := fun i => quadrature false (F.op i)
  M := fun j i => quadrature j.2 (raw (F.f i) j.1)
  dunit := fun i => (F.bounded i).real _
  munit := fun j i => (raw_unit (F.orbit i) j.1).real _
  dsymm := fun _ => quadrature_symm _ _
  msymm := fun _ _ => quadrature_symm _ _

def slice (m : ℕ) (i : Site G) : Fin m → Fin p → Orbital G :=
  fun j => F.f (lineSite i j)
def amplitudes (m : ℕ) (i : Site G) : Fin m → ℂ :=
  fun j => F.c (lineSite i j)

lemma d_eq (m : ℕ) (i : Site G) :
    lineOp F.probe.D m i = realSignal (F.slice m i) (F.amplitudes m i) := by
  rw [realSignal,segment,quadrature_average]
  rfl

lemma m_eq (m : ℕ) (i : Site G) (j : Components p) :
    lineOp (F.probe.M j) m i = testOp (F.slice m i) j := by
  rw [testOp,moment,quadrature_average]
  rfl

lemma value_eq (m : ℕ) (i : Site G) (z : State G) :
    F.probe.value m i z = dotR z (lineOp F.op m i z) := by
  rw [Probe.value,d_eq,realSignal_mean]
  rfl

lemma score_eq (a : ℝ) (m : ℕ) (i : Site G) (z : State G) :
    F.probe.score a m i z =
      Measurement.score a (realSignal (F.slice m i) (F.amplitudes m i)) (testOp (F.slice m i)) z := by
  simp only [Probe.score,d_eq,m_eq]

lemma support (m : ℕ) (i : Site G) (j : Fin m) (a : Fin p) :
    OnBall i (3*m+r) (F.slice m i j a) :=
  (F.orbit _ _).move ((lineSite_reach i j).mono (Nat.mul_le_mul_left 3 j.isLt.le))
end Composite

theorem no_large_signal (Δ p r R : ℕ) {l u b w : ℝ} (hl : 0 < l) (hb : 0 < b)
    (hp : 0 < p) {σ : ℝ} (hσ : 0 < σ) :
    ∃ N : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x : State G)
      (F : Composite G p r), N ≤ G.n → G.Bipartite → Canonical (phys C.K C.K C.W) x →
      dotR (whole F.op x) (whole F.op x) < σ := by
  by_contra! h
  let d : ℝ := 1 + Fintype.card (Components p)
  have hd : 0 < d := by unfold d; positivity
  let a := (σ/2) / d
  have ha : 0 < a := by unfold a; positivity
  let Good := fun (G : Graph Δ) (P : Probe G r (Components p)) =>
    ∃ F : Composite G p r, F.probe = P
  refine exclude Δ R r (l:=l) (u:=u) (w:=w) hb Good ha
    (show 0 < a^4/16 by positivity) ?_ ?_
  · intro m hm
    obtain ⟨ε,hε,hf⟩ := force_variance Δ R p (3*m+r) (u:=u) (w:=w) hl hb hp ha
    refine ⟨ε,hε,?_⟩
    rintro G C x z i _ _ he hg hz hE ⟨F,rfl⟩ hD
    rw [Probe.value,F.d_eq] at hD
    obtain ⟨y,j,hy,hyE,hyS,hv⟩ := hf C x z i hm (F.slice m i) (F.amplitudes m i)
      he hg hz hE (F.support m i) (fun k => F.weight _) hD
    exact ⟨y,j,hy,hyE,by rw [F.score_eq,F.score_eq,hyS],by rw [F.m_eq]; exact hv⟩
  intro m hm ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (cost Δ R r u w / ε)
  obtain ⟨G,C,x,F,hG,he,hg,hv⟩ := h (N + m + 2*(2*p))
  obtain ⟨z,i,hz,hE,hD⟩ := trial C hb he hg F.op F.bounded (by omega : 0 < 2*p)
    (by omega) F.lowers hm hv
  refine ⟨G,C,x,z,i,F.probe,by omega,he,hg,hz,hE.trans ?_,⟨F,rfl⟩,?_⟩
  · rw [div_le_iff₀ (Nat.cast_pos.mpr G.pos),mul_comm ε]
    exact ((div_lt_iff₀ hε).mp (hN.trans_le (Nat.cast_le.mpr (by omega : N ≤ G.n)))).le
  · rw [F.value_eq]
    change σ/2/d * d ≤ _
    rwa [div_mul_cancel₀ _ hd.ne']

end Hubbard.GraphPair.Reflect.Extended
