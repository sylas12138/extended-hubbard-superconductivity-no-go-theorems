module
public import NoGo.TripletLRNorm
public import NoGo.LocalityLR
@[expose] public section

/-!
# The physical Hamiltonian as a bounded-strength local interaction

The distance is the least radius in the original `Near` relation, so
every buffer below is exactly the one used by the triplet window proof.
We group the original Hamiltonian by rows and replace each row by its
Hermitian part. Individual rows need not be Hermitian. No volume growth
hypothesis is needed.
-/

noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Matrix Finset
open scoped Matrix.Norms.L2Operator
variable {Δ R : ℕ} {G : Graph Δ} {l u b w : ℝ}

namespace LR
open Hubbard.Ward.Locality (MetricGraph LocalAlgebra LocalHam)

lemma reachable (x y : Site G) : ∃ n, Near n x y := by
  induction G.connected x y with
  | refl => exact ⟨0,Near.refl _ _⟩
  | tail _ h ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1,hn.trans (Near.edge h)⟩

open scoped Classical in
def distance (x y : Site G) : ℕ := Nat.find (reachable x y)

lemma near_distance (x y : Site G) : Near (distance x y) x y := by
  classical
  exact Nat.find_spec (reachable x y)

lemma distance_le {x y : Site G} {n : ℕ} (h : Near n x y) : distance x y ≤ n := by
  classical
  exact Nat.find_min' (reachable x y) h

def metric (G : Graph Δ) : MetricGraph (Site G) where
  dist := distance
  dist_self := fun x => Nat.eq_zero_of_le_zero (distance_le (Near.refl 0 x))
  dist_symm := fun x y => le_antisymm (distance_le (near_distance y x).symm)
    (distance_le (near_distance x y).symm)
  dist_triangle := fun x y z => distance_le ((near_distance x y).trans (near_distance y z))

lemma dist_near {x y : Site G} {n : ℕ} : (metric G).dist x y ≤ n ↔ Near n x y :=
  ⟨fun h => (near_distance x y).mono h,distance_le⟩

lemma radius_diam (x : Site G) (n : ℕ) : (metric G).diam (ball n x) ≤ n+n := by
  apply Finset.sup_le
  intro p hp
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  exact distance_le ((mem_ball.mp h₁).symm.trans (mem_ball.mp h₂))

lemma card_centers (x : Site G) (n : ℕ) :
    (univ.filter (fun y : Site G => x ∈ ball n y)).card ≤ ballBound Δ n := by
  refine (card_le_card ?_).trans (ball_card n x)
  intro y hy
  exact mem_ball.mpr (mem_ball.mp (mem_filter.mp hy).2).symm

abbrev Config (G : Graph Δ) := Finset (Mode G)

def localAlg (s : Finset (Site G)) : Subalgebra ℂ (Mat (Config G)) where
  carrier := {M | ∃ X : Op G, EvenAt s X ∧ LinearMap.toMatrix' X = M}
  algebraMap_mem' c := ⟨c • (1 : Op G),EvenAt.one.scale c,by
    rw [map_smul,LinearMap.toMatrix'_one,Algebra.algebraMap_eq_smul_one]⟩
  add_mem' := by
    rintro _ _ ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩
    exact ⟨A+B,hA.add hB,map_add _ _ _⟩
  mul_mem' := by
    rintro _ _ ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩
    exact ⟨A*B,hA.mul hB,LinearMap.toMatrix'_mul _ _⟩
  zero_mem' := ⟨0,.zero,map_zero _⟩
  one_mem' := ⟨1,.one,LinearMap.toMatrix'_one⟩

def locality (G : Graph Δ) : LocalAlgebra (Site G) (Config G) where
  alg := localAlg
  mono := by
    rintro s t h _ ⟨A,hA,rfl⟩
    exact ⟨A,hA.mono h,rfl⟩
  disjoint_comm := by
    rintro s t hd _ ⟨A,hA,rfl⟩ _ ⟨B,hB,rfl⟩
    show LinearMap.toMatrix' A * LinearMap.toMatrix' B =
      LinearMap.toMatrix' B * LinearMap.toMatrix' A
    rw [← LinearMap.toMatrix'_mul,← LinearMap.toMatrix'_mul,(hA.comm hB hd).eq]

lemma local_mem {s : Finset (Site G)} {A : Op G} (h : EvenAt s A) :
    LinearMap.toMatrix' A ∈ (locality G).alg s := ⟨A,h,rfl⟩

lemma row_real (A : Op G) : dag (quadrature false A) = quadrature false A := by
  simp only [quadrature,Bool.false_eq_true,ite_false,dag_smul,dag_add,dag_dag,
    star_inv₀,star_ofNat,add_comm (dag A)]

lemma real_sum {ι : Type} [Fintype ι] (f : ι → Op G) :
    (∑ i, quadrature false (f i)) = quadrature false (∑ i, f i) := by
  simp only [quadrature,Bool.false_eq_true,ite_false,dag_sum,sum_add_distrib,← Finset.smul_sum]

lemma real_of_self {A : Op G} (ha : dag A = A) : quadrature false A = A := by
  simp only [quadrature,Bool.false_eq_true,ite_false,ha]
  module

def interaction (C : Couplings G l u b w R) : LocalHam (locality G) where
  Λ := Site G
  supp := ball (R+1)
  h i := LinearMap.toMatrix' (quadrature false (siteH C i))
  herm i := (matrix_hermitian_iff _).mpr (row_real (siteH C i))
  local_mem i := local_mem ((siteH_local C i).real false)

theorem interaction_full (C : Couplings G l u b w R) (hb : 0 < b) :
    (interaction C).HFull = LinearMap.toMatrix' (phys C.K C.K C.W) := by
  change (∑ i, LinearMap.toMatrix' (quadrature false (siteH C i))) = _
  rw [← map_sum,real_sum,← sum_H,real_of_self ((matrix_hermitian_iff _).mp
    (phys_matrix_hermitian C hb))]

theorem interaction_norm (C : Couplings G l u b w R) (i : Site G) :
    ‖(interaction C).h i‖ ≤ rowNorm Δ R u w := by
  have hn := rowNorm_nonneg Δ R u w
  have h := siteH_bound C i
  exact (opBound_iff_matrix hn).mp (SpinBound.half h (dag_bound h hn))

end LR

/-- A volume-independent upper bound on twice the sum of the interaction
norms through a single site. -/
def lrStrength (Δ R : ℕ) (u w : ℝ) : ℝ :=
  (ballBound Δ (R+1):ℝ) * (2 * rowNorm Δ R u w)

lemma lrStrength_nonneg (Δ R : ℕ) (u w : ℝ) : 0 ≤ lrStrength Δ R u w :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two (rowNorm_nonneg _ _ _ _))

namespace LR

theorem physical_bound (C : Couplings G l u b w R) :
    (interaction C).UniformBound (metric G) (R+1+(R+1)) (ballBound Δ (R+1))
      (lrStrength Δ R u w) := by
  refine ⟨lrStrength_nonneg _ _ _ _,?_,fun i => radius_diam i _,fun i => ball_card _ i,?_⟩
  · rw [ballBound]; omega
  intro x
  let U := univ.filter (fun y : Site G => x ∈ ball (R+1) y)
  change (∑ i ∈ U, 2 * ‖(interaction C).h i‖) ≤ _
  refine (sum_le_sum (s:=U) (g:=fun _ => 2 * rowNorm Δ R u w)
    (fun i _ => mul_le_mul_of_nonneg_left (interaction_norm C i) zero_le_two)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_centers x _))
    (mul_nonneg zero_le_two (rowNorm_nonneg _ _ _ _))

#print axioms interaction_full
#print axioms physical_bound
end LR
end Hubbard.GraphPair.Reflect.Extended.Triplet
