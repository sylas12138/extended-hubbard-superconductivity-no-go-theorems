module

public import NoGo.LocalityQuasi

@[expose] public section

/-! Complexification of bounded real Taylor coefficients. No complex neighborhood
bound of the original physical source is required. Coefficients include any
factorial normalization needed in the Taylor polynomial. -/
noncomputable section
namespace Hubbard.Ward.Locality
open Matrix Finset
open scoped ContDiff Matrix.Norms.L2Operator BigOperators

variable {V E ι : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype ι] [DecidableEq ι] {G : MetricGraph V} {LA : LocalAlgebra V ι} {p : ℕ}

/-- Degree 1 through 4 Taylor coefficient arrays, with ordered tuples. -/
abbrev Taylor4Coeffs (E : Type) (p : ℕ) (ι : Type) :=
  (e : E) → (n : Fin 4) → (Fin (n.val + 1) → Fin p) → Op ι

def taylor4Δ (C : Taylor4Coeffs E p ι) (e : E) (z : Fin p → ℂ) : Op ι :=
  ∑ n : Fin 4, ∑ a : Fin (n.val+1) → Fin p,
    (∏ k, z (a k)) • C e n a

theorem taylor4Δ_zero (C : Taylor4Coeffs E p ι) (e : E) :
    taylor4Δ C e 0 = 0 := by
  unfold taylor4Δ
  apply Finset.sum_eq_zero
  intro n _
  apply Finset.sum_eq_zero
  intro a _
  simp

theorem taylor4Δ_holo (C : Taylor4Coeffs E p ι) (e : E) :
    ContDiff ℂ ∞ (taylor4Δ C e) := by
  unfold taylor4Δ
  apply ContDiff.sum
  intro n _
  apply ContDiff.sum
  intro a _
  have hp : ContDiff ℂ ∞ (fun x : Fin p → ℂ => ∏ k, x (a k)) :=
    contDiff_prod (fun k _ => contDiff_apply ℂ (fun _ : Fin p => ℂ) (a k))
  have hc : ContDiff ℂ ∞ (fun _ : Fin p → ℂ => C e n a) := contDiff_const
  exact hp.smul hc

theorem taylor4Δ_local (C : Taylor4Coeffs E p ι) (S : Finset V) (e : E)
    (hC : ∀ n a, C e n a ∈ LA.alg S) (z : Fin p → ℂ) :
    taylor4Δ C e z ∈ LA.alg S := by
  unfold taylor4Δ
  exact (LA.alg S).sum_mem fun n _ =>
    (LA.alg S).sum_mem fun a _ => (LA.alg S).smul_mem (hC n a) _

private theorem herm_sum {A : Type} (s : Finset A) (f : A → Op ι)
    (hf : ∀ a ∈ s, (f a).IsHermitian) : (∑ a ∈ s, f a).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

theorem taylor4Δ_herm (C : Taylor4Coeffs E p ι) (e : E)
    (hC : ∀ n a, (C e n a).IsHermitian) (x : Fin p → ℝ) :
    (taylor4Δ C e (ofRealVec x)).IsHermitian := by
  unfold taylor4Δ
  apply herm_sum
  intro n _
  apply herm_sum
  intro a _
  apply (hC n a).smul
  simp only [ofRealVec, IsSelfAdjoint, star_prod, Complex.star_def, Complex.conj_ofReal]

def taylor4L (p : ℕ) (B : ℝ) : ℝ :=
  1 + (∑ n : Fin 4, (p : ℝ) ^ (n.val+1)) * B

theorem taylor4L_pos (p : ℕ) {B : ℝ} (hB : 0 ≤ B) : 0 < taylor4L p B := by
  unfold taylor4L
  positivity

theorem taylor4Δ_bound (C : Taylor4Coeffs E p ι) (e : E)
    {B : ℝ} (hB : 0 ≤ B) (hC : ∀ n a, ‖C e n a‖ ≤ B)
    (z : Fin p → ℂ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hz : ∀ j, ‖z j‖ ≤ r) :
    ‖taylor4Δ C e z‖ ≤ taylor4L p B * r := by
  unfold taylor4Δ
  calc
    _ ≤ ∑ n : Fin 4, ‖∑ a : Fin (n.val+1) → Fin p, (∏ k, z (a k)) • C e n a‖ := norm_sum_le _ _
    _ ≤ ∑ n : Fin 4, ((p : ℝ)^(n.val+1)) * (B*r) := by
      apply Finset.sum_le_sum
      intro n _
      refine (norm_sum_le _ _).trans ?_
      have hterm (a : Fin (n.val+1) → Fin p) :
          ‖(∏ k, z (a k)) • C e n a‖ ≤ B * r := by
        rw [norm_smul, norm_prod]
        have hprod : (∏ k, ‖z (a k)‖) ≤ r := calc
          _ ≤ ∏ _k : Fin (n.val+1), r := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => hz (a k))
          _ = r ^ (n.val+1) := by simp
          _ ≤ r := by
            rw [pow_succ]
            exact mul_le_of_le_one_left hr (pow_le_one₀ hr hr1)
        calc
          _ ≤ r * B := mul_le_mul hprod (hC n a) (norm_nonneg _) hr
          _ = _ := mul_comm _ _
      calc
        _ ≤ ∑ _a : Fin (n.val+1) → Fin p, B*r := Finset.sum_le_sum fun a _ => hterm a
        _ = _ := by simp [Fintype.card_fun]
    _ = ((∑ n : Fin 4, (p : ℝ)^(n.val+1))*B) * r := by
      rw [Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n _
      ring
    _ ≤ taylor4L p B * r := by
      unfold taylor4L
      exact mul_le_mul_of_nonneg_right (by linarith) hr

/-- Actual local gauge family of the degree-four holomorphic replacement. -/
def taylor4Family (base : LocalHam LA) (supp : E → Finset V) (anchor : E → V)
    (ham : ∀ e, anchor e ∈ supp e) (C : Taylor4Coeffs E p ι)
    (hloc : ∀ e n a, C e n a ∈ LA.alg (supp e))
    (hherm : ∀ e n a, (C e n a).IsHermitian) :
    LocalGaugeFamily G LA E p where
  base := base
  edgeSupp := supp
  anchor := anchor
  anchor_mem := ham
  Δ := taylor4Δ C
  Δ_zero := taylor4Δ_zero C
  Δ_holo := taylor4Δ_holo C
  Δ_local := fun e z => taylor4Δ_local C (supp e) e (hloc e) z
  Δ_herm := fun e x => taylor4Δ_herm C e (hherm e) x

theorem taylor4Family_uniform (base : LocalHam LA) (supp : E → Finset V) (anchor : E → V)
    (ham : ∀ e, anchor e ∈ supp e) (C : Taylor4Coeffs E p ι)
    (hloc : ∀ e n a, C e n a ∈ LA.alg (supp e))
    (hherm : ∀ e n a, (C e n a).IsHermitian)
    {R K d deg : ℕ} {J Cvol B : ℝ}
    (hbase : base.UniformBound G R K J)
    (hgrowth : G.PolyGrowth Cvol d) (hdiam : ∀ e, G.diam (supp e) ≤ R)
    (hcard : ∀ e, (supp e).card ≤ K)
    (hdeg : ∀ v, (Finset.univ.filter fun e : E => anchor e = v).card ≤ deg)
    (hB : 0 ≤ B) (hbound : ∀ e n a, ‖C e n a‖ ≤ B) :
    (taylor4Family (G := G) base supp anchor ham C hloc hherm).UniformBound
      R K d deg J Cvol (taylor4L p B) := by
  exact ⟨hbase,hgrowth,hdiam,hcard,hdeg,taylor4L_pos p hB,
    fun e z r hr hr1 hz => taylor4Δ_bound C e hB (hbound e) z hr hr1 hz⟩

#print axioms taylor4Δ_bound
#print axioms taylor4Family
#print axioms taylor4Family_uniform
end Hubbard.Ward.Locality

