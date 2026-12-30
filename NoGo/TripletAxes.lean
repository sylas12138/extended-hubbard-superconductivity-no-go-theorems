module
public import NoGo.TripletReflection
@[expose] public section
/-! # From complex directed scores to a common choice of Hermitian components -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound Measurement
open scoped ComplexOrder Matrix
variable {Δ K B : ℕ} {G : Graph Δ}
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def iPhase (q : Bool) : ℂ := if q then Complex.I else 1

lemma quad_split (A : Op G) :
    A = ∑ q : Bool, iPhase q • quadrature q A := by
  rw [Fintype.sum_bool]
  simpa [iPhase,add_comm] using (quad_decomp A).1

lemma axes_identity (Z M C : Op G) :
    Z*M*C = ∑ u : Bool, ∑ v : Bool, (quadrature u Z * quadrature v M) *
      ((iPhase u * iPhase v) • C) := by
  conv_lhs => rw [quad_split Z,quad_split M]
  simp only [sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,smul_sum,smul_smul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (iPhase j)]

/-- One pair of axes works across every directed edge. The individual local
test is still complex here. Commutation turns it into its real part below. -/
lemma axes_choice (x : State G) (Z : Op G) (M C : ι → Op G) (a : ℝ)
    (h : a ≤ ∑ i, dotR x ((Z * M i * C i) x)) :
    ∃ u v : Bool, a/4 ≤ ∑ i, dotR x (((quadrature u Z * quadrature v (M i)) *
      ((iPhase u * iPhase v) • C i)) x) := by
  let g (i : ι) (u v : Bool) := dotR x (((quadrature u Z * quadrature v (M i)) *
    ((iPhase u * iPhase v) • C i)) x)
  have he (i : ι) : dotR x ((Z * M i * C i) x) = ∑ u, ∑ v, g i u v := by
    rw [axes_identity]
    simp only [LinearMap.sum_apply,dotR_sum,g]
  simp only [he,Fintype.sum_bool,sum_add_distrib] at h
  change ∃ u v, a/4 ≤ ∑ i, g i u v
  by_contra! hn
  linarith only [h,hn false false,hn true false,hn false true,hn true true]

lemma axes_real (x : State G) (H C : Op G)
    (hh : dag H = H) (hc : Commute H (dag C)) :
    dotR x ((H*C) x) = dotR x ((H * quadrature false C) x) := by
  have h : H * quadrature false C = quadrature false (H*C) := by
    simp only [quadrature,Bool.false_eq_true,ite_false,dag_mul,hh,mul_smul_comm,
      mul_add,hc.eq]
  rw [h,quadrature_mean]
  rfl

def Frame.outerEdge (F : Frame G K B) (e : ι → κ → Fin K) [Sub κ] (r : κ) (a : ι × κ) :=
  F.d (e a.1 a.2) * F.d (e a.1 (r-a.2))

def Frame.innerEdge (F : Frame G K B) (e : ι → κ → Fin K) [Sub κ] (r : κ) (a : ι × κ) :=
  F.c (e a.1 a.2) * F.c (e a.1 (r-a.2))

theorem Frame.four_axes (F : Frame G K B) (Y : Op G)
    [AddCommGroup κ] [Nonempty κ] (e : ι → κ → Fin K) {a : ℝ}
    (h : (Fintype.card ι:ℝ) * a ≤ ∑ u,
      let D := pairMean (fun i => F.A (e u i))
      dotR (Y (Y F.x)) (D (D F.x))) :
    ∃ (r : κ) (u v : Bool), (∀ i, r - (r-i) = i) ∧
      (Fintype.card (ι × κ) : ℝ) * (a/4) ≤ ∑ i : ι × κ,
        dotR F.x (((quadrature u (-dag (Y*Y)) * quadrature v (F.outerEdge e r i)) *
          ((iPhase u * iPhase v) • F.innerEdge e r i)) F.x) := by
  obtain ⟨r,hr,hh⟩ := F.single_reflection Y e h
  have he : (Fintype.card (ι × κ) : ℝ)*a ≤
      ∑ i, dotR F.x ((-dag (Y*Y) * F.outerEdge e r i * F.innerEdge e r i) F.x) := by
    rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
    exact hh
  obtain ⟨u,v,hs⟩ := axes_choice _ _ _ _ _ he
  refine ⟨r,u,v,hr,?_⟩
  rw [← mul_div_assoc]
  exact hs
#print axioms axes_real
#print axioms Frame.four_axes
end Hubbard.GraphPair.Reflect.Extended.Triplet
