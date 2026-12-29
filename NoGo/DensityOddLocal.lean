module

public import NoGo.DensityFockBridge
public import NoGo.BilinearLocalAlgebra
public import NoGo.LocalityGraded

@[expose] public section

noncomputable section
namespace Hubbard.Density
open Matrix Finset Hubbard.Ward.Spectral Hubbard.Ward.Torus Hubbard.Ward.Weak
open Hubbard.Ward.Locality
open scoped Matrix.Norms.L2Operator

variable {L : ℕ} [NeZero L]

/-- Full CAR in the density project's actual ordered Fock basis. -/
theorem densityCAR : CARFamily (ann (L := L)) := by
  constructor
  · intro a b
    apply (FockBridge.reindexOp (L := L)).injective
    simp only [map_add, map_mul, map_zero, FockBridge.reindex_ann]
    exact (cPhys_car (L := L)).aa a b
  · intro a b
    change ann a * cre b + cre b * ann a = _
    by_cases h : a = b
    · subst b
      simpa [add_comm] using car_same a
    · simpa [h] using car_ne h

def densityBilin (a b : Mode L) : Hubbard.Ward.Spectral.Op (Fock L) := cre a * ann b

theorem densityBilin_comm (a b c d : Mode L) (hb : b.1 ≠ c.1) (ha : a.1 ≠ d.1) :
    Commute (densityBilin a b) (densityBilin c d) := by
  have hbc : b ≠ c := fun h => hb (congrArg Prod.fst h)
  have had : a ≠ d := fun h => ha (congrArg Prod.fst h)
  have h := (densityCAR (L := L)).comm_bilin a b c d
  rw [if_neg hbc, if_neg had, sub_zero] at h
  exact sub_eq_zero.mp h

def densityLocalAlgebra (L : ℕ) [NeZero L] : LocalAlgebra (Cell L) (Fock L) :=
  bilinearLocalAlgebra Prod.fst densityBilin densityBilin_comm

theorem densityBilin_mem {S : Finset (Cell L)} {a b : Mode L}
    (ha : a.1 ∈ S) (hb : b.1 ∈ S) :
    densityBilin a b ∈ (densityLocalAlgebra L).alg S :=
  bilinear_mem_alg Prod.fst densityBilin ha hb

theorem densityCharge_mem {S : Finset (Cell L)} {z : Cell L} (hz : z ∈ S) :
    siteCharge z ∈ (densityLocalAlgebra L).alg S := by
  unfold siteCharge num
  exact Subalgebra.sub_mem _ (Subalgebra.add_mem _
    (densityBilin_mem (a := (z,0)) (b := (z,0)) hz hz)
    (densityBilin_mem (a := (z,1)) (b := (z,1)) hz hz))
    (Subalgebra.one_mem _)

theorem densityHop_mem {S : Finset (Cell L)} {x y : Cell L}
    (hx : x ∈ S) (hy : y ∈ S) (s : Spin) :
    hopTerm x y s ∈ (densityLocalAlgebra L).alg S := by
  exact Subalgebra.add_mem _ (densityBilin_mem (a := (x,s)) (b := (y,s)) hx hy)
    (densityBilin_mem (a := (y,s)) (b := (x,s)) hy hx)

theorem ann_bilin_commute (x a b : Mode L) (ha : x ≠ a) (hb : x ≠ b) :
    Commute (ann x) (densityBilin a b) := by
  have ha' : ann x * cre a = -(cre a * ann x) :=
    eq_neg_of_add_eq_zero_left (car_ne ha)
  have hb' : ann x * ann b = -(ann b * ann x) :=
    eq_neg_of_add_eq_zero_left ((densityCAR (L := L)).aa x b)
  change ann x * (cre a * ann b) = (cre a * ann b) * ann x
  calc
    ann x * (cre a * ann b) = (ann x * cre a) * ann b := by simp [Matrix.mul_assoc]
    _ = -(cre a * ann x) * ann b := by rw [ha']
    _ = -(cre a * (ann x * ann b)) := by simp [Matrix.neg_mul, Matrix.mul_assoc]
    _ = (cre a * ann b) * ann x := by rw [hb']; simp [Matrix.mul_neg, Matrix.mul_assoc]

theorem ann_commute_local (x : Mode L) {S : Finset (Cell L)} (hx : x.1 ∉ S)
    {A : Hubbard.Ward.Spectral.Op (Fock L)} (hA : A ∈ (densityLocalAlgebra L).alg S) :
    Commute (ann x) A := by
  have hle : (densityLocalAlgebra L).alg S ≤
      Subalgebra.centralizer ℂ ({ann x} : Set (Hubbard.Ward.Spectral.Op (Fock L))) := by
    change bilinearAlg Prod.fst densityBilin S ≤ _
    apply Algebra.adjoin_le
    rintro A ⟨a,b,ha,hb,rfl⟩
    change densityBilin a b ∈ Subalgebra.centralizer ℂ ({ann x} : Set (Hubbard.Ward.Spectral.Op (Fock L)))
    rw [Subalgebra.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    exact (ann_bilin_commute x a b (fun h => hx (by simpa [← h] using ha))
      (fun h => hx (by simpa [← h] using hb))).eq
  exact ((Subalgebra.mem_centralizer_iff ℂ).mp (hle hA)) (ann x) (Set.mem_singleton _)

theorem cre_commute_local_herm (x : Mode L) {S : Finset (Cell L)} (hx : x.1 ∉ S)
    {A : Hubbard.Ward.Spectral.Op (Fock L)} (hA : A ∈ (densityLocalAlgebra L).alg S)
    (hh : A.IsHermitian) : Commute A (cre x) := by
  have he := congrArg Matrix.conjTranspose (ann_commute_local x hx hA).eq
  change A * cre x = cre x * A
  simpa only [Matrix.conjTranspose_mul, hh.eq, cre] using he

/-- Loose volume-independent onsite charge bound sufficient for locality. -/
theorem densityCharge_norm_le (z : Cell L) : ‖siteCharge z‖ ≤ 3 := by
  have h0 : ‖num (z, (0 : Spin))‖ ≤ 1 := (densityCAR (L := L)).norm_num_le_one (z,0)
  have h1 : ‖num (z, (1 : Spin))‖ ≤ 1 := (densityCAR (L := L)).norm_num_le_one (z,1)
  calc ‖siteCharge z‖ ≤ ‖num (z,0) + num (z,1)‖ + ‖(1 : Hubbard.Ward.Spectral.Op (Fock L))‖ := norm_sub_le _ _
    _ ≤ 3 := by
      have hn := norm_add_le (num (z,0)) (num (z,1))
      have ho : ‖(1 : Hubbard.Ward.Spectral.Op (Fock L))‖ ≤ 1 := norm_one_op_le
      linarith

abbrev DensityLabel (L : ℕ) := (Cell L × Bool × Spin) ⊕ Cell L

def densitySupp : DensityLabel L → Finset (Cell L)
  | .inl ⟨i,b,s⟩ => {i, i + step b}
  | .inr i => {i}

def densityTerm (t U μ : ℝ) : DensityLabel L → Hubbard.Ward.Spectral.Op (Fock L)
  | .inl ⟨i,b,s⟩ => (-t) • hopTerm i (i + step b) s
  | .inr i => (U / 2) • (siteCharge i * siteCharge i) - μ • siteCharge i

def densityLocalHam (t U μ : ℝ) : LocalHam (densityLocalAlgebra L) where
  Λ := DensityLabel L
  supp := densitySupp
  h := densityTerm t U μ
  herm := by
    intro a
    rcases a with ⟨i,b,s⟩ | i
    · exact isHermitian_rsmul (hopTerm_isHermitian i (i+step b) s) (-t)
    · have hq := siteCharge_isHermitian i
      have hq2 : (siteCharge i * siteCharge i).IsHermitian := by
        change (siteCharge i * siteCharge i)ᴴ = _
        rw [Matrix.conjTranspose_mul, hq.eq]
      exact (isHermitian_rsmul hq2 (U/2)).sub (isHermitian_rsmul hq μ)
  local_mem := by
    intro a
    rcases a with ⟨i,b,s⟩ | i
    · change (-t) • hopTerm i (i+step b) s ∈
        (densityLocalAlgebra L).alg {i,i+step b}
      rw [← Complex.coe_smul]
      exact Subalgebra.smul_mem _ (densityHop_mem (by simp) (by simp) s) _
    · change (U/2) • (siteCharge i * siteCharge i) - μ • siteCharge i ∈
        (densityLocalAlgebra L).alg {i}
      have hq := densityCharge_mem (S := ({i} : Finset (Cell L))) (z := i) (by simp)
      rw [← Complex.coe_smul, ← Complex.coe_smul]
      exact Subalgebra.sub_mem _ (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ hq hq) _)
        (Subalgebra.smul_mem _ hq _)

theorem densityLocalHam_full (t U μ : ℝ) :
    (densityLocalHam (L := L) t U μ).HFull = hubbardH0 L t U - μ • totalCharge L := by
  change (∑ a : DensityLabel L, densityTerm t U μ a) = _
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, densityTerm, hubbardH0, totalCharge,
    Finset.sum_sub_distrib, Finset.smul_sum, add_sub_assoc]

theorem densityTerm_norm_hop (t U μ : ℝ) (i : Cell L) (b : Bool) (s : Spin) :
    2 * ‖densityTerm t U μ (.inl ⟨i,b,s⟩)‖ ≤ 4 * |t| := by
  simp only [densityTerm, norm_smul, Real.norm_eq_abs, abs_neg]
  nlinarith [norm_hopTerm_le_two i (i+step b) s, abs_nonneg t]

theorem densityTerm_norm_site (t U μ : ℝ) (i : Cell L) :
    2 * ‖densityTerm t U μ (.inr i)‖ ≤ 9 * |U| + 6 * |μ| := by
  have hq := densityCharge_norm_le i
  have hq0 := norm_nonneg (siteCharge i)
  have hq2 : ‖siteCharge i * siteCharge i‖ ≤ 9 :=
    (norm_mul_le _ _).trans (by nlinarith)
  calc 2 * ‖densityTerm t U μ (.inr i)‖ ≤
        2 * (‖(U/2) • (siteCharge i * siteCharge i)‖ + ‖μ • siteCharge i‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ ≤ 9 * |U| + 6 * |μ| := by
      simp only [norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_pos (by norm_num : (0:ℝ)<2)]
      nlinarith [abs_nonneg U, abs_nonneg μ,
        mul_nonneg (abs_nonneg U) (sub_nonneg.mpr hq2),
        mul_nonneg (abs_nonneg μ) (sub_nonneg.mpr hq)]

/-- Each direction/spin has at most two bonds whose support contains a vertex. -/
theorem densityIncidence_card (x : Cell L) (b : Bool) :
    (Finset.univ.filter fun i : Cell L => x ∈ ({i,i+step b} : Finset (Cell L))).card ≤ 2 := by
  have hsub : (Finset.univ.filter fun i : Cell L => x ∈ ({i,i+step b} : Finset (Cell L))) ⊆
      ({x, x - step b} : Finset (Cell L)) := by
    intro i hi
    have hm := (Finset.mem_filter.mp hi).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases hm with h | h
    · exact Or.inl h.symm
    · exact Or.inr (eq_sub_of_add_eq h.symm)
  calc _ ≤ ({x,x-step b} : Finset (Cell L)).card := Finset.card_le_card hsub
    _ ≤ 2 := by
      exact (Finset.card_insert_le _ _).trans (by simp)

/-- Uniform local Hamiltonian strength (nearest-neighbor model at chemical potential μ). -/
theorem densityHopRow_bound (t U μ : ℝ) (x : Cell L) (b : Bool) (s : Spin) :
    (∑ i : Cell L, if x ∈ ({i, i+step b} : Finset (Cell L)) then
      2 * ‖densityTerm t U μ (.inl ⟨i,b,s⟩)‖ else 0) ≤ 8 * |t| := by
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Cell L => x ∈ ({i,i+step b} : Finset (Cell L))),
          4 * |t| := Finset.sum_le_sum fun i _ => densityTerm_norm_hop t U μ i b s
    _ = ((Finset.univ.filter (fun i : Cell L => x ∈ ({i,i+step b} : Finset (Cell L)))).card:ℝ)
          * (4 * |t|) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 8 * |t| := by
      have h : ((Finset.univ.filter (fun i : Cell L => x ∈ ({i,i+step b} : Finset (Cell L)))).card:ℝ) ≤ 2 := by
        exact_mod_cast densityIncidence_card x b
      calc _ ≤ 2 * (4 * |t|) := mul_le_mul_of_nonneg_right h (by positivity)
        _ = _ := by ring

theorem densityLocalHam_uniform (t U μ : ℝ) :
    (densityLocalHam (L := L) t U μ).UniformBound (torusGraph L) 1 2
      (32*|t| + 9*|U| + 6*|μ|) := by
  constructor
  · positivity
  · norm_num
  · intro a
    rcases a with ⟨i,b,s⟩ | i
    · change (torusGraph L).diam {i,i+step b} ≤ 1
      apply (torusGraph L).diam_le_iff.mpr
      intro x hx y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      have hdist := torusBond_dist L (i,b)
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · simp [(torusGraph L).dist_self]
      · exact hdist
      · rw [(torusGraph L).dist_symm]; exact hdist
      · simp [(torusGraph L).dist_self]
    · change (torusGraph L).diam {i} ≤ 1
      apply (torusGraph L).diam_le_iff.mpr
      intro x hx y hy
      simp only [Finset.mem_singleton] at hx hy
      subst x; subst y
      simp [(torusGraph L).dist_self]
  · intro a
    rcases a with ⟨i,b,s⟩ | i
    · change ({i,i+step b} : Finset (Cell L)).card ≤ 2
      exact (Finset.card_insert_le _ _).trans (by simp)
    · change ({i} : Finset (Cell L)).card ≤ 2
      simp
  · intro x
    change (∑ a ∈ Finset.univ.filter (fun a : DensityLabel L => x ∈ densitySupp a),
      2 * ‖densityTerm t U μ a‖) ≤ _
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    simp only [Fintype.sum_prod_type, densitySupp]
    have hh : (∑ i : Cell L, ∑ b : Bool, ∑ s : Spin,
        if x ∈ ({i,i+step b} : Finset (Cell L)) then 2*‖densityTerm t U μ (.inl ⟨i,b,s⟩)‖ else 0)
        ≤ 32 * |t| := by
      rw [Finset.sum_comm]
      have he : (∑ b : Bool, ∑ i : Cell L, ∑ s : Spin,
          if x ∈ ({i,i+step b} : Finset (Cell L)) then 2*‖densityTerm t U μ (.inl ⟨i,b,s⟩)‖ else 0) =
          ∑ b : Bool, ∑ s : Spin, ∑ i : Cell L,
          if x ∈ ({i,i+step b} : Finset (Cell L)) then 2*‖densityTerm t U μ (.inl ⟨i,b,s⟩)‖ else 0 := by
        apply Finset.sum_congr rfl; intro b _; exact Finset.sum_comm
      rw [he]
      calc _ ≤ ∑ b : Bool, ∑ s : Spin, 8*|t| :=
          Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun s _ => densityHopRow_bound t U μ x b s
        _ = 32 * |t| := by simp [Finset.sum_const, nsmul_eq_mul, Spin]; ring
    have hs : (∑ i : Cell L, if x ∈ ({i} : Finset (Cell L)) then
          2*‖densityTerm t U μ (.inr i)‖ else 0) ≤ 9*|U|+6*|μ| := by
      simp only [Finset.mem_singleton]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
      exact densityTerm_norm_site t U μ x
    simp only [Fintype.sum_prod_type] at hh hs
    exact (add_le_add hh hs).trans (le_of_eq (by ring))

/-- Actual annihilation/creation modes (false/true). -/
def densityOdd (dag : Bool) (a : Mode L) : Hubbard.Ward.Spectral.Op (Fock L) :=
  if dag then cre a else ann a

theorem densityOdd_norm_le (dag : Bool) (a : Mode L) : ‖densityOdd dag a‖ ≤ 1 := by
  cases dag
  · exact norm_ann_le_one a
  · exact norm_cre_le_one a

theorem densityOdd_commute_local (dag : Bool) (x : Mode L) {S : Finset (Cell L)} (hx : x.1 ∉ S)
    {A : Hubbard.Ward.Spectral.Op (Fock L)} (hA : A ∈ (densityLocalAlgebra L).alg S)
    (hh : A.IsHermitian) : Commute (densityOdd dag x) A := by
  cases dag
  · exact ann_commute_local x hx hA
  · exact (cre_commute_local_herm x hx hA hh).symm

theorem densityOdd_acmt (da db : Bool) (a b : Mode L) (hab : a ≠ b) :
    Acmt (densityOdd da a) (densityOdd db b) = 0 := by
  cases da <;> cases db
  · exact (densityCAR (L := L)).aa a b
  · exact car_ne hab
  · simpa [Acmt, densityOdd, cre, hab] using (densityCAR (L := L)).dag_a a b
  · exact (densityCAR (L := L)).dag_dag a b

/-- Physical graded propagation for arbitrary choices of creation and annihilation,
at zero diagonal hopping, with arbitrary chemical potential. -/
theorem density_gradedLR (t U μ τ : ℝ) (da db : Bool) (a b : Mode L) (hab : a.1 ≠ b.1) (η : ℝ) (hη : 0 ≤ η) :
    ‖Acmt (heis (hubbardH0 L t U - μ • totalCharge L) τ (densityOdd da a)) (densityOdd db b)‖ ≤
      2 * ‖densityOdd da a‖ * ‖densityOdd db b‖ * (Real.exp (LocalHam.lrVel 1 2
        (32*|t|+9*|U|+6*|μ|) η * |τ|) - 1) *
        Real.exp (-η * ((torusGraph L).dist a.1 b.1 : ℝ)) := by
  let M := densityLocalHam (L := L) t U μ
  have hA : ∀ α : M.Λ, Disjoint ({a.1} : Finset (Cell L)) (M.supp α) →
      Commute (densityOdd da a) (M.h α) := by
    intro α hd
    exact densityOdd_commute_local da a (fun h => Finset.disjoint_left.mp hd (by simp) h)
      (M.local_mem α) (M.herm α)
  have hB : ∀ α : M.Λ, Disjoint (M.supp α) ({b.1} : Finset (Cell L)) →
      Commute (M.h α) (densityOdd db b) := by
    intro α hd
    exact (densityOdd_commute_local db b (fun h => Finset.disjoint_left.mp hd h (by simp))
      (M.local_mem α) (M.herm α)).symm
  have hAB : Acmt (densityOdd da a) (densityOdd db b) = 0 :=
    densityOdd_acmt da db a b (fun h => hab (congrArg Prod.fst h))
  have h := LocalHam.lieb_robinson_anticommutator (densityLocalHam_uniform (L := L) t U μ)
    hη Finset.univ (X := {a.1}) (Y := {b.1}) (by simp) (by simp [hab]) hA hB hAB τ
  have hd : (torusGraph L).distSet {a.1} {b.1} = (torusGraph L).dist a.1 b.1 := by
    simp [MetricGraph.distSet]
  rw [hd, Finset.card_singleton] at h
  change ‖Acmt (heis ((densityLocalHam (L := L) t U μ).HFull) τ (densityOdd da a)) (densityOdd db b)‖ ≤ _ at h
  rw [densityLocalHam_full] at h
  simpa using h

end Hubbard.Density

#print axioms Hubbard.Density.densityCAR
#print axioms Hubbard.Density.ann_commute_local
#print axioms Hubbard.Density.cre_commute_local_herm
#print axioms Hubbard.Density.densityLocalHam
#print axioms Hubbard.Density.densityLocalHam_full
#print axioms Hubbard.Density.densityTerm_norm_hop
#print axioms Hubbard.Density.densityTerm_norm_site
#print axioms Hubbard.Density.densityIncidence_card

#print axioms Hubbard.Density.densityLocalHam_uniform
#print axioms Hubbard.Density.density_gradedLR
