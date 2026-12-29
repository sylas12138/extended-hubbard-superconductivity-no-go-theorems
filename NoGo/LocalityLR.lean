module

public import NoGo.LocalityDynamics
public import NoGo.LocalityGraph

@[expose] public section

/-!
# Uniform real-time Lieb–Robinson bound and restricted-ball truncation

We prove the genuinely volume-independent real-time Lieb–Robinson commutator
bound for any finite-dimensional local Hamiltonian whose interaction terms live
in a monotone family of subalgebras with disjoint commutativity (e.g. even CAR
operators). From it we immediately derive the exponential restricted-ball
truncation bound for real-time Heisenberg evolution.
-/

noncomputable section
namespace Hubbard.Ward.Locality

open Matrix MeasureTheory Finset
open scoped Matrix.Norms.L2Operator

/-- A monotone family of complex subalgebras indexed by site subsets such that
operators on disjoint subsets commute (the abstract even-CAR locality axiom). -/
structure LocalAlgebra (V ι : Type) [Fintype ι] [DecidableEq ι] where
  alg : Finset V → Subalgebra ℂ (Op ι)
  mono : ∀ {S T : Finset V}, S ⊆ T → alg S ≤ alg T
  disjoint_comm : ∀ {S T : Finset V}, Disjoint S T →
    ∀ A ∈ alg S, ∀ B ∈ alg T, Commute A B

/-- A finite-volume local Hermitian Hamiltonian decomposed into locally supported terms. -/
structure LocalHam {V ι : Type} [Fintype ι] [DecidableEq ι]
    (LA : LocalAlgebra V ι) where
  Λ : Type
  [finΛ : Fintype Λ]
  [decΛ : DecidableEq Λ]
  supp : Λ → Finset V
  h : Λ → Op ι
  herm : ∀ α, (h α).IsHermitian
  local_mem : ∀ α, h α ∈ LA.alg (supp α)

attribute [instance] LocalHam.finΛ LocalHam.decΛ

namespace LocalHam

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
variable {G : MetricGraph V} {LA : LocalAlgebra V ι}

/-- Volume-independent local bounds on range, support size, and per-site strength. -/
structure UniformBound (G : MetricGraph V) (L : LocalHam LA)
    (R K : ℕ) (J : ℝ) : Prop where
  posJ : 0 ≤ J
  posK : 1 ≤ K
  diam_le : ∀ α, G.diam (L.supp α) ≤ R
  card_le : ∀ α, (L.supp α).card ≤ K
  site_strength : ∀ x : V,
    (∑ α ∈ Finset.univ.filter (fun α => x ∈ L.supp α), 2 * ‖L.h α‖) ≤ J

def HSub (L : LocalHam LA) (Γ : Finset L.Λ) : Op ι :=
  ∑ α ∈ Γ, L.h α

def HFull (L : LocalHam LA) : Op ι :=
  L.HSub Finset.univ

def regionSet (L : LocalHam LA) (U : Finset V) : Finset L.Λ :=
  Finset.univ.filter fun α => L.supp α ⊆ U

def HRegion (L : LocalHam LA) (U : Finset V) : Op ι :=
  L.HSub (L.regionSet U)

theorem HSub_herm (L : LocalHam LA) (Γ : Finset L.Λ) :
    (L.HSub Γ).IsHermitian := by
  classical
  unfold HSub
  induction Γ using Finset.induction_on with
  | empty => simp [Matrix.IsHermitian]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (L.herm a).add ih

theorem HFull_herm (L : LocalHam LA) : L.HFull.IsHermitian :=
  L.HSub_herm Finset.univ

theorem HRegion_herm (L : LocalHam LA) (U : Finset V) : (L.HRegion U).IsHermitian :=
  L.HSub_herm _

theorem HRegion_mem (L : LocalHam LA) (U : Finset V) : L.HRegion U ∈ LA.alg U := by
  unfold HRegion HSub regionSet
  exact (LA.alg U).sum_mem fun α hα =>
    LA.mono (Finset.mem_filter.mp hα).2 (L.local_mem α)

theorem heis_HRegion_mem (L : LocalHam LA) {U : Finset V} {A : Op ι}
    (hA : A ∈ LA.alg U) (t : ℝ) : heis (L.HRegion U) t A ∈ LA.alg U :=
  heis_mem_subalgebra (LA.alg U) (L.HRegion_mem U) hA t

theorem HSub_commute (L : LocalHam LA) {Γ : Finset L.Λ} {Y : Finset V} {B : Op ι}
    (hB : B ∈ LA.alg Y) (hdisj : ∀ α ∈ Γ, Disjoint (L.supp α) Y) :
    Commute (L.HSub Γ) B := by
  unfold HSub
  exact Commute.sum_left Γ (fun α => L.h α) B fun α hα =>
    LA.disjoint_comm (hdisj α hα) _ (L.local_mem α) _ hB

def neg_localHam (L : LocalHam LA) : LocalHam LA where
  Λ := L.Λ
  finΛ := L.finΛ
  decΛ := L.decΛ
  supp := L.supp
  h := fun α => -L.h α
  herm := fun α => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, (L.herm α).eq]
  local_mem := fun α => (LA.alg (L.supp α)).neg_mem (L.local_mem α)

theorem neg_uniformBound {L : LocalHam LA} {R K : ℕ} {J : ℝ}
    (hb : L.UniformBound G R K J) : L.neg_localHam.UniformBound G R K J := by
  refine ⟨hb.posJ, hb.posK, hb.diam_le, hb.card_le, fun x => ?_⟩
  have hEq : (∑ α ∈ Finset.univ.filter (fun α : L.neg_localHam.Λ => x ∈ L.neg_localHam.supp α),
      2 * ‖L.neg_localHam.h α‖) =
      ∑ α ∈ Finset.univ.filter (fun α : L.Λ => x ∈ L.supp α), 2 * ‖L.h α‖ := by
    refine Finset.sum_congr rfl fun α _ => ?_
    simp [neg_localHam, norm_neg]
  rw [hEq]
  exact hb.site_strength x

theorem neg_HSub (L : LocalHam LA) (Γ : Finset L.Λ) :
    L.neg_localHam.HSub Γ = -(L.HSub Γ) := by
  simp [neg_localHam, HSub, Finset.sum_neg_distrib]

theorem neg_HFull (L : LocalHam LA) : L.neg_localHam.HFull = -L.HFull :=
  L.neg_HSub Finset.univ

theorem neg_HRegion (L : LocalHam LA) (U : Finset V) :
    L.neg_localHam.HRegion U = -(L.HRegion U) :=
  L.neg_HSub (L.regionSet U)

/-- Explicit Lieb–Robinson velocity `v_μ = K * J * exp(μ * R)`. -/
def lrVel (R K : ℕ) (J μ : ℝ) : ℝ :=
  (K : ℝ) * J * Real.exp (μ * (R : ℝ))

theorem lrVel_nonneg {R K : ℕ} {J μ : ℝ} (hJ : 0 ≤ J) : 0 ≤ lrVel R K J μ := by
  unfold lrVel
  positivity

theorem touch_strength_le {L : LocalHam LA} {R K : ℕ} {J : ℝ}
    (hb : L.UniformBound G R K J) (Γ : Finset L.Λ) (Y : Finset V) :
    (∑ α ∈ Γ.filter (fun α => ¬ Disjoint (L.supp α) Y), 2 * ‖L.h α‖) ≤
      (Y.card : ℝ) * J := by
  have h1 : (∑ α ∈ Γ.filter (fun α => ¬ Disjoint (L.supp α) Y), 2 * ‖L.h α‖) ≤
      ∑ y ∈ Y, ∑ α ∈ Finset.univ.filter (fun α => y ∈ L.supp α), 2 * ‖L.h α‖ := by
    have hswap : (∑ y ∈ Y, ∑ α ∈ Finset.univ.filter (fun α => y ∈ L.supp α), 2 * ‖L.h α‖) =
        ∑ α ∈ Finset.univ, ((Y.filter fun y => y ∈ L.supp α).card : ℝ) * (2 * ‖L.h α‖) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap]
    have hstep1 : (∑ α ∈ Γ.filter (fun α => ¬ Disjoint (L.supp α) Y), 2 * ‖L.h α‖) ≤
        ∑ α ∈ Γ.filter (fun α => ¬ Disjoint (L.supp α) Y),
          ((Y.filter fun y => y ∈ L.supp α).card : ℝ) * (2 * ‖L.h α‖) := by
      refine Finset.sum_le_sum fun α hα => ?_
      have hnd : ¬ Disjoint (L.supp α) Y := (Finset.mem_filter.mp hα).2
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨y, hyα, hyY⟩ := hnd
      have hcard : (1 : ℝ) ≤ ((Y.filter fun y => y ∈ L.supp α).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyY, hyα⟩⟩
      simpa using mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 2 * ‖L.h α‖)
    refine hstep1.trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun α _ _ => by positivity
  refine h1.trans ?_
  calc (∑ y ∈ Y, ∑ α ∈ Finset.univ.filter (fun α => y ∈ L.supp α), 2 * ‖L.h α‖)
      ≤ ∑ _y ∈ Y, J := Finset.sum_le_sum fun y _ => hb.site_strength y
    _ = (Y.card : ℝ) * J := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Auxiliary continuous max over a `Finset` with floor `0`. -/
private def finMax {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ :=
  s.fold max 0 f

private theorem finMax_nonneg {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ finMax s f := by
  classical
  unfold finMax
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_max_of_le_right ih

private theorem le_finMax {α : Type*} {s : Finset α} {f : α → ℝ} {a : α} (ha : a ∈ s) :
    f a ≤ finMax s f := by
  classical
  unfold finMax
  induction s using Finset.induction_on with
  | empty => cases ha
  | @insert b s hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | hmem
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hmem)

private theorem finMax_le {α : Type*} {s : Finset α} {f : α → ℝ} {M : ℝ}
    (h0 : 0 ≤ M) (hf : ∀ a ∈ s, f a ≤ M) : finMax s f ≤ M := by
  classical
  unfold finMax
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact max_le (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem continuous_finMax {α : Type*} (s : Finset α) {f : α → ℝ → ℝ}
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun t => finMax s (fun a => f a t)) := by
  classical
  unfold finMax
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun t => (insert a s).fold max 0 fun b => f b t) =
        fun t => max (f a t) (s.fold max 0 fun b => f b t) := by
      funext t
      exact Finset.fold_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).max
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem continuous_sum_finset {α : Type*} (s : Finset α) {f : α → ℝ → ℝ}
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun r => ∑ a ∈ s, f a r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun r => ∑ b ∈ insert a s, f b r) = fun r => f a r + ∑ b ∈ s, f b r := by
      funext r; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem intervalIntegral_sum_cont {α : Type*} (s : Finset α) {f : α → ℝ → ℝ}
    (hf : ∀ a ∈ s, Continuous (f a)) (a b : ℝ) :
    (∫ r in a..b, ∑ x ∈ s, f x r) = ∑ x ∈ s, ∫ r in a..b, f x r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have heq : (fun r => ∑ y ∈ insert x s, f y r) = fun r => f x r + ∑ y ∈ s, f y r := by
      funext r; exact Finset.sum_insert hx
    rw [heq, Finset.sum_insert hx, intervalIntegral.integral_add
      ((hf x (Finset.mem_insert_self x s)).intervalIntegrable a b)
      ((continuous_sum_finset s fun y hy => hf y (Finset.mem_insert_of_mem hy)).intervalIntegrable a b),
      ih fun y hy => hf y (Finset.mem_insert_of_mem hy)]

/-- Core Lieb–Robinson bound against every interaction term `h β`, uniform in volume. -/
theorem lieb_robinson_interaction {L : LocalHam LA} {R K : ℕ} {J μ : ℝ}
    (hb : L.UniformBound G R K J) (hμ : 0 ≤ μ)
    (Γ : Finset L.Λ) {X : Finset V} (hX : X.Nonempty)
    {A : Op ι} (hA : A ∈ LA.alg X) {t : ℝ} (ht : 0 ≤ t) :
    ∀ β ∈ Γ, ‖Cmt (heis (L.HSub Γ) t A) (L.h β)‖ ≤
      2 * ‖A‖ * ‖L.h β‖ * Real.exp (lrVel R K J μ * t - μ * (G.distSet X (L.supp β) : ℝ)) := by
  let H := L.HSub Γ
  let u : L.Λ → ℝ → ℝ := fun β s => ‖Cmt (heis H s A) (L.h β)‖
  let w : L.Λ → ℝ → ℝ := fun β s =>
    if L.h β = 0 then 0 else
      Real.exp (μ * (G.distSet X (L.supp β) : ℝ)) * u β s / (2 * ‖L.h β‖)
  let W : ℝ → ℝ := fun s => finMax Γ fun β => w β s
  have hu_eq : ∀ β s,
      u β s = 2 * ‖L.h β‖ * Real.exp (-μ * (G.distSet X (L.supp β) : ℝ)) * w β s := by
    intro β s
    by_cases h0 : L.h β = 0
    · simp [u, w, h0, Cmt]
    · have hnorm : (2 * ‖L.h β‖ : ℝ) ≠ 0 :=
        mul_ne_zero two_ne_zero (norm_ne_zero_iff.mpr h0)
      simp only [w, h0, ite_false]
      have he : Real.exp (-μ * (G.distSet X (L.supp β) : ℝ)) *
          Real.exp (μ * (G.distSet X (L.supp β) : ℝ)) = 1 := by
        rw [← Real.exp_add]
        simp
      calc u β s = 1 * u β s := (one_mul _).symm
        _ = (Real.exp (-μ * (G.distSet X (L.supp β) : ℝ)) *
              Real.exp (μ * (G.distSet X (L.supp β) : ℝ))) * u β s := by rw [he]
        _ = 2 * ‖L.h β‖ * Real.exp (-μ * (G.distSet X (L.supp β) : ℝ)) *
              (Real.exp (μ * (G.distSet X (L.supp β) : ℝ)) * u β s / (2 * ‖L.h β‖)) := by
            field_simp [hnorm]
  have hw_cont : ∀ β ∈ Γ, Continuous (w β) := by
    intro β _
    by_cases h0 : L.h β = 0
    · simp [w, h0]; exact continuous_const
    · simp only [w, h0, ite_false]
      have hu_c : Continuous (u β) :=
        (((heis_continuous H A).mul continuous_const).sub
          (continuous_const.mul (heis_continuous H A))).norm
      exact (continuous_const.mul hu_c).div_const _
  have hW_cont : Continuous W := continuous_finMax Γ hw_cont
  have hW_step : ∀ s : ℝ, 0 ≤ s → W s ≤ ‖A‖ + lrVel R K J μ * ∫ r in (0 : ℝ)..s, W r := by
    intro s hs
    refine finMax_le (add_nonneg (norm_nonneg A) (mul_nonneg (lrVel_nonneg hb.posJ)
      (intervalIntegral.integral_nonneg hs fun r _ => finMax_nonneg Γ _))) fun β hβ => ?_
    by_cases h0 : L.h β = 0
    · simp only [w, h0, ite_true]
      exact add_nonneg (norm_nonneg A) (mul_nonneg (lrVel_nonneg hb.posJ)
        (intervalIntegral.integral_nonneg hs fun r _ => finMax_nonneg Γ _))
    · have hnorm_pos : 0 < 2 * ‖L.h β‖ := mul_pos two_pos (norm_pos_iff.mpr h0)
      let Γ₁ := Γ.filter fun α => ¬ Disjoint (L.supp α) (L.supp β)
      let Γ₂ := Γ.filter fun α => Disjoint (L.supp α) (L.supp β)
      have hsplit : H = L.HSub Γ₁ + L.HSub Γ₂ := by
        unfold H HSub Γ₁ Γ₂
        rw [← Finset.sum_filter_add_sum_filter_not Γ (fun α => ¬ Disjoint (L.supp α) (L.supp β))]
        simp only [not_not]
      have hcomm : Commute (L.HSub Γ₂) (L.h β) :=
        L.HSub_commute (L.local_mem β) fun α hα => (Finset.mem_filter.mp hα).2
      have hns := cmt_heis_norm_le (H₁ := L.HSub Γ₁) (L.HSub_herm Γ₂) hcomm hs (A := A)
      rw [← hsplit] at hns
      have h0_bound : Real.exp (μ * (G.distSet X (L.supp β) : ℝ)) * ‖Cmt A (L.h β)‖ ≤
          ‖A‖ * (2 * ‖L.h β‖) := by
        by_cases hd : Disjoint X (L.supp β)
        · rw [cmt_commute (LA.disjoint_comm hd A hA (L.h β) (L.local_mem β)), norm_zero, mul_zero]
          positivity
        · rw [G.distSet_eq_zero_of_not_disjoint hd, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
          calc ‖Cmt A (L.h β)‖ ≤ 2 * ‖A‖ * ‖L.h β‖ := norm_cmt_le A (L.h β)
            _ = ‖A‖ * (2 * ‖L.h β‖) := by ring
      have hint_bound : (∫ r in (0 : ℝ)..s, ‖Cmt (Cmt (L.HSub Γ₁) (heis H r A)) (L.h β)‖) ≤
          2 * ‖L.h β‖ * ∑ α ∈ Γ₁, ∫ r in (0 : ℝ)..s, u α r := by
        have hpt : ∀ r ∈ Set.Icc 0 s,
            ‖Cmt (Cmt (L.HSub Γ₁) (heis H r A)) (L.h β)‖ ≤
              ∑ α ∈ Γ₁, 2 * ‖L.h β‖ * u α r := by
          intro r _
          have hcmt_sum : Cmt (L.HSub Γ₁) (heis H r A) =
              ∑ α ∈ Γ₁, Cmt (L.h α) (heis H r A) := by
            simp only [HSub, Cmt, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
          calc ‖Cmt (Cmt (L.HSub Γ₁) (heis H r A)) (L.h β)‖
              ≤ 2 * ‖Cmt (L.HSub Γ₁) (heis H r A)‖ * ‖L.h β‖ := norm_cmt_le _ _
            _ = 2 * ‖L.h β‖ * ‖∑ α ∈ Γ₁, Cmt (L.h α) (heis H r A)‖ := by rw [hcmt_sum]; ring
            _ ≤ 2 * ‖L.h β‖ * ∑ α ∈ Γ₁, ‖Cmt (L.h α) (heis H r A)‖ :=
                mul_le_mul_of_nonneg_left (norm_sum_le _ _) hnorm_pos.le
            _ = ∑ α ∈ Γ₁, 2 * ‖L.h β‖ * u α r := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun α _ => ?_
                have hrev : Cmt (L.h α) (heis H r A) = -Cmt (heis H r A) (L.h α) := by
                  simp [Cmt]
                rw [hrev, norm_neg]
        have hcontL : Continuous (fun r => ‖Cmt (Cmt (L.HSub Γ₁) (heis H r A)) (L.h β)‖) := by
          have hY := heis_continuous H A
          have h1 : Continuous (fun r => Cmt (L.HSub Γ₁) (heis H r A)) :=
            (continuous_const.mul hY).sub (hY.mul continuous_const)
          exact ((h1.mul continuous_const).sub (continuous_const.mul h1)).norm
        have hcontR : ∀ α ∈ Γ₁, Continuous (fun r => 2 * ‖L.h β‖ * u α r) := fun α _ => by
          have hu_c : Continuous (u α) :=
            (((heis_continuous H A).mul continuous_const).sub
              (continuous_const.mul (heis_continuous H A))).norm
          exact continuous_const.mul hu_c
        calc (∫ r in (0 : ℝ)..s, ‖Cmt (Cmt (L.HSub Γ₁) (heis H r A)) (L.h β)‖)
            ≤ ∫ r in (0 : ℝ)..s, ∑ α ∈ Γ₁, 2 * ‖L.h β‖ * u α r :=
              intervalIntegral.integral_mono_on hs (hcontL.intervalIntegrable 0 s)
                ((continuous_sum_finset Γ₁ hcontR).intervalIntegrable 0 s) hpt
          _ = ∑ α ∈ Γ₁, ∫ r in (0 : ℝ)..s, 2 * ‖L.h β‖ * u α r :=
              intervalIntegral_sum_cont Γ₁ hcontR 0 s
          _ = 2 * ‖L.h β‖ * ∑ α ∈ Γ₁, ∫ r in (0 : ℝ)..s, u α r := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun α _ => intervalIntegral.integral_const_mul _ _
      have hsum_bound : Real.exp (μ * (G.distSet X (L.supp β) : ℝ)) *
          (∑ α ∈ Γ₁, ∫ r in (0 : ℝ)..s, u α r) ≤
          lrVel R K J μ * ∫ r in (0 : ℝ)..s, W r := by
        rw [Finset.mul_sum]
        have hterm : ∀ α ∈ Γ₁,
            Real.exp (μ * (G.distSet X (L.supp β) : ℝ)) * (∫ r in (0 : ℝ)..s, u α r) ≤
              (2 * ‖L.h α‖ * Real.exp (μ * (R : ℝ))) * ∫ r in (0 : ℝ)..s, W r := by
          intro α hα
          have hαΓ : α ∈ Γ := (Finset.mem_filter.mp hα).1
          have hnd : ¬ Disjoint (L.supp α) (L.supp β) := (Finset.mem_filter.mp hα).2
          have hdist : G.distSet X (L.supp β) ≤ G.distSet X (L.supp α) + R :=
            (G.distSet_triangle_of_not_disjoint hX hnd).trans
              (Nat.add_le_add_left (hb.diam_le α) _)
          have hexp_le : Real.exp (μ * (G.distSet X (L.supp β) : ℝ)) *
              Real.exp (-μ * (G.distSet X (L.supp α) : ℝ)) ≤ Real.exp (μ * (R : ℝ)) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hd' : (G.distSet X (L.supp β) : ℝ) ≤ (G.distSet X (L.supp α) : ℝ) + (R : ℝ) := by
              exact_mod_cast hdist
            nlinarith
          have hu_le : ∫ r in (0 : ℝ)..s, u α r ≤
              (2 * ‖L.h α‖ * Real.exp (-μ * (G.distSet X (L.supp α) : ℝ))) *
                ∫ r in (0 : ℝ)..s, W r := by
            rw [← intervalIntegral.integral_const_mul]
            have hu_c : Continuous (u α) :=
              (((heis_continuous H A).mul continuous_const).sub
                (continuous_const.mul (heis_continuous H A))).norm
            refine intervalIntegral.integral_mono_on hs (hu_c.intervalIntegrable 0 s)
              ((continuous_const.mul hW_cont).intervalIntegrable 0 s) fun r _ => ?_
            rw [hu_eq α r]
            exact mul_le_mul_of_nonneg_left (le_finMax (f := fun β => w β r) hαΓ) (by positivity)
          calc Real.exp (μ * (G.distSet X (L.supp β) : ℝ)) * (∫ r in (0 : ℝ)..s, u α r)
              ≤ Real.exp (μ * (G.distSet X (L.supp β) : ℝ)) *
                  ((2 * ‖L.h α‖ * Real.exp (-μ * (G.distSet X (L.supp α) : ℝ))) *
                    ∫ r in (0 : ℝ)..s, W r) :=
                mul_le_mul_of_nonneg_left hu_le (Real.exp_pos _).le
            _ = 2 * ‖L.h α‖ * (Real.exp (μ * (G.distSet X (L.supp β) : ℝ)) *
                  Real.exp (-μ * (G.distSet X (L.supp α) : ℝ))) *
                  ∫ r in (0 : ℝ)..s, W r := by ring
            _ ≤ (2 * ‖L.h α‖ * Real.exp (μ * (R : ℝ))) * ∫ r in (0 : ℝ)..s, W r := by
                have hI : 0 ≤ ∫ r in (0 : ℝ)..s, W r :=
                  intervalIntegral.integral_nonneg hs fun r _ => finMax_nonneg Γ _
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hI
        calc (∑ α ∈ Γ₁, Real.exp (μ * (G.distSet X (L.supp β) : ℝ)) * ∫ r in (0 : ℝ)..s, u α r)
            ≤ ∑ α ∈ Γ₁, (2 * ‖L.h α‖ * Real.exp (μ * (R : ℝ))) * ∫ r in (0 : ℝ)..s, W r :=
              Finset.sum_le_sum hterm
          _ = ((∑ α ∈ Γ₁, 2 * ‖L.h α‖) * Real.exp (μ * (R : ℝ))) * ∫ r in (0 : ℝ)..s, W r := by
              rw [← Finset.sum_mul, ← Finset.sum_mul]
          _ ≤ lrVel R K J μ * ∫ r in (0 : ℝ)..s, W r := by
              have hstr : (∑ α ∈ Γ₁, 2 * ‖L.h α‖) ≤ (K : ℝ) * J :=
                (touch_strength_le hb Γ (L.supp β)).trans
                  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hb.card_le β)) hb.posJ)
              have hI : 0 ≤ ∫ r in (0 : ℝ)..s, W r :=
                intervalIntegral.integral_nonneg hs fun r _ => finMax_nonneg Γ _
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hstr (Real.exp_pos _).le) hI
      simp only [w, h0, ite_false]
      rw [div_le_iff₀ hnorm_pos]
      have hu_mul := mul_le_mul_of_nonneg_left (hns.trans (add_le_add le_rfl hint_bound))
        (Real.exp_pos (μ * (G.distSet X (L.supp β) : ℝ))).le
      rw [mul_add] at hu_mul
      have hmid : Real.exp (μ * (G.distSet X (L.supp β) : ℝ)) *
          (2 * ‖L.h β‖ * ∑ α ∈ Γ₁, ∫ r in (0 : ℝ)..s, u α r) ≤
          (lrVel R K J μ * ∫ r in (0 : ℝ)..s, W r) * (2 * ‖L.h β‖) := by
        rw [mul_left_comm, mul_comm (2 * ‖L.h β‖)]
        exact mul_le_mul_of_nonneg_right hsum_bound hnorm_pos.le
      linarith
  have hW_gron := gronwall hW_cont (lrVel_nonneg hb.posJ) hW_step t ht
  intro β hβ
  rw [show ‖Cmt (heis (L.HSub Γ) t A) (L.h β)‖ = u β t from rfl, hu_eq β t]
  have hw_le : w β t ≤ ‖A‖ * Real.exp (lrVel R K J μ * t) := (le_finMax hβ).trans hW_gron
  calc 2 * ‖L.h β‖ * Real.exp (-μ * (G.distSet X (L.supp β) : ℝ)) * w β t
      ≤ 2 * ‖L.h β‖ * Real.exp (-μ * (G.distSet X (L.supp β) : ℝ)) *
          (‖A‖ * Real.exp (lrVel R K J μ * t)) :=
        mul_le_mul_of_nonneg_left hw_le (by positivity)
    _ = 2 * ‖A‖ * ‖L.h β‖ *
          (Real.exp (lrVel R K J μ * t) * Real.exp (-μ * (G.distSet X (L.supp β) : ℝ))) := by
        ring
    _ = 2 * ‖A‖ * ‖L.h β‖ *
          Real.exp (lrVel R K J μ * t - μ * (G.distSet X (L.supp β) : ℝ)) := by
        rw [← Real.exp_add]
        congr 2
        ring

private theorem vel_mul_integral_exp (v t : ℝ) :
    v * ∫ s in (0 : ℝ)..t, Real.exp (v * s) = Real.exp (v * t) - 1 := by
  have hd : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt (fun x : ℝ => Real.exp (v * x)) (v * Real.exp (v * s)) s := fun s _ => by
    have h1 : HasDerivAt (fun x : ℝ => v * x) v s := by
      simpa using (hasDerivAt_id s).const_mul v
    simpa [mul_comm, Function.comp_def] using (Real.hasDerivAt_exp (v * s)).comp s h1
  have hc : Continuous (fun x : ℝ => v * Real.exp (v * x)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 t),
    mul_zero, Real.exp_zero]

/-- General volume-independent real-time Lieb–Robinson commutator bound for disjoint supports
(valid for all `t : ℝ` and any sub-Hamiltonian `L.HSub Γ`). -/
theorem lieb_robinson_disjoint_nonneg {L : LocalHam LA} {R K : ℕ} {J μ : ℝ}
    (hb : L.UniformBound G R K J) (hμ : 0 ≤ μ)
    (Γ : Finset L.Λ) {X Y : Finset V} (hX : X.Nonempty) (hdisj : Disjoint X Y)
    {A B : Op ι} (hA : A ∈ LA.alg X) (hB : B ∈ LA.alg Y) {t : ℝ} (ht : 0 ≤ t) :
    ‖Cmt (heis (L.HSub Γ) t A) B‖ ≤
      2 * ‖A‖ * ‖B‖ * (Y.card : ℝ) * (Real.exp (lrVel R K J μ * t) - 1) *
        Real.exp (-μ * (G.distSet X Y : ℝ)) := by
  let H := L.HSub Γ
  let Γ₁ := Γ.filter fun α => ¬ Disjoint (L.supp α) Y
  let Γ₂ := Γ.filter fun α => Disjoint (L.supp α) Y
  have hsplit : H = L.HSub Γ₁ + L.HSub Γ₂ := by
    unfold H HSub Γ₁ Γ₂
    rw [← Finset.sum_filter_add_sum_filter_not Γ (fun α => ¬ Disjoint (L.supp α) Y)]
    simp only [not_not]
  have hcomm : Commute (L.HSub Γ₂) B :=
    L.HSub_commute hB fun α hα => (Finset.mem_filter.mp hα).2
  have hns := cmt_heis_norm_le (H₁ := L.HSub Γ₁) (L.HSub_herm Γ₂) hcomm ht (A := A)
  rw [← hsplit, cmt_commute (LA.disjoint_comm hdisj A hA B hB), norm_zero, zero_add] at hns
  have hpt : ∀ s ∈ Set.Icc 0 t,
      ‖Cmt (Cmt (L.HSub Γ₁) (heis H s A)) B‖ ≤
        (2 * ‖A‖ * ‖B‖ * (Y.card : ℝ) * Real.exp (-μ * (G.distSet X Y : ℝ))) *
          (lrVel R K J μ * Real.exp (lrVel R K J μ * s)) := by
    intro s hs
    have hcmt_sum : Cmt (L.HSub Γ₁) (heis H s A) = ∑ α ∈ Γ₁, Cmt (L.h α) (heis H s A) := by
      simp only [HSub, Cmt, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
    have h1 : ‖Cmt (Cmt (L.HSub Γ₁) (heis H s A)) B‖ ≤
        2 * ‖B‖ * ∑ α ∈ Γ₁, ‖Cmt (heis H s A) (L.h α)‖ := by
      calc ‖Cmt (Cmt (L.HSub Γ₁) (heis H s A)) B‖
          ≤ 2 * ‖Cmt (L.HSub Γ₁) (heis H s A)‖ * ‖B‖ := norm_cmt_le _ _
        _ = 2 * ‖B‖ * ‖∑ α ∈ Γ₁, Cmt (L.h α) (heis H s A)‖ := by rw [hcmt_sum]; ring
        _ ≤ 2 * ‖B‖ * ∑ α ∈ Γ₁, ‖Cmt (L.h α) (heis H s A)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = 2 * ‖B‖ * ∑ α ∈ Γ₁, ‖Cmt (heis H s A) (L.h α)‖ := by
            congr 1
            refine Finset.sum_congr rfl fun α _ => ?_
            have hrev : Cmt (L.h α) (heis H s A) = -Cmt (heis H s A) (L.h α) := by simp [Cmt]
            rw [hrev, norm_neg]
    have h2 : (∑ α ∈ Γ₁, ‖Cmt (heis H s A) (L.h α)‖) ≤
        ∑ α ∈ Γ₁, 2 * ‖A‖ * ‖L.h α‖ * Real.exp (μ * (R : ℝ)) *
          Real.exp (lrVel R K J μ * s) * Real.exp (-μ * (G.distSet X Y : ℝ)) := by
      refine Finset.sum_le_sum fun α hα => ?_
      have hαΓ : α ∈ Γ := (Finset.mem_filter.mp hα).1
      have hnd : ¬ Disjoint (L.supp α) Y := (Finset.mem_filter.mp hα).2
      have hlr := lieb_robinson_interaction hb hμ Γ hX hA hs.1 α hαΓ
      have hdist : G.distSet X Y ≤ G.distSet X (L.supp α) + R :=
        (G.distSet_triangle_of_not_disjoint hX hnd).trans
          (Nat.add_le_add_left (hb.diam_le α) _)
      have hexp : Real.exp (lrVel R K J μ * s - μ * (G.distSet X (L.supp α) : ℝ)) ≤
          Real.exp (μ * (R : ℝ)) * Real.exp (lrVel R K J μ * s) *
            Real.exp (-μ * (G.distSet X Y : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hd' : (G.distSet X Y : ℝ) ≤ (G.distSet X (L.supp α) : ℝ) + (R : ℝ) := by
          exact_mod_cast hdist
        nlinarith
      calc ‖Cmt (heis H s A) (L.h α)‖
          ≤ 2 * ‖A‖ * ‖L.h α‖ *
              Real.exp (lrVel R K J μ * s - μ * (G.distSet X (L.supp α) : ℝ)) := hlr
        _ ≤ 2 * ‖A‖ * ‖L.h α‖ *
              (Real.exp (μ * (R : ℝ)) * Real.exp (lrVel R K J μ * s) *
                Real.exp (-μ * (G.distSet X Y : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = 2 * ‖A‖ * ‖L.h α‖ * Real.exp (μ * (R : ℝ)) *
              Real.exp (lrVel R K J μ * s) * Real.exp (-μ * (G.distSet X Y : ℝ)) := by ring
    have hsum_str : (∑ α ∈ Γ₁, 2 * ‖L.h α‖) * Real.exp (μ * (R : ℝ)) ≤
        (Y.card : ℝ) * lrVel R K J μ := by
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hb.posK
      have hJexp : 0 ≤ J * Real.exp (μ * (R : ℝ)) := mul_nonneg hb.posJ (Real.exp_pos _).le
      calc (∑ α ∈ Γ₁, 2 * ‖L.h α‖) * Real.exp (μ * (R : ℝ))
          ≤ ((Y.card : ℝ) * J) * Real.exp (μ * (R : ℝ)) :=
            mul_le_mul_of_nonneg_right (touch_strength_le hb Γ Y) (Real.exp_pos _).le
        _ = (Y.card : ℝ) * (J * Real.exp (μ * (R : ℝ))) := mul_assoc _ _ _
        _ ≤ (Y.card : ℝ) * ((K : ℝ) * (J * Real.exp (μ * (R : ℝ)))) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hJexp hK1) (Nat.cast_nonneg _)
        _ = (Y.card : ℝ) * lrVel R K J μ := by unfold lrVel; ring
    have hfac : (∑ α ∈ Γ₁, 2 * ‖A‖ * ‖L.h α‖ * Real.exp (μ * (R : ℝ)) *
          Real.exp (lrVel R K J μ * s) * Real.exp (-μ * (G.distSet X Y : ℝ))) =
        ‖A‖ * ((∑ α ∈ Γ₁, 2 * ‖L.h α‖) * Real.exp (μ * (R : ℝ))) *
          Real.exp (lrVel R K J μ * s) * Real.exp (-μ * (G.distSet X Y : ℝ)) := by
      have hA_pull : (∑ α ∈ Γ₁, 2 * ‖A‖ * ‖L.h α‖) = ‖A‖ * ∑ α ∈ Γ₁, 2 * ‖L.h α‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => by ring
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, hA_pull]
      ring
    calc ‖Cmt (Cmt (L.HSub Γ₁) (heis H s A)) B‖
        ≤ 2 * ‖B‖ * (‖A‖ * ((∑ α ∈ Γ₁, 2 * ‖L.h α‖) * Real.exp (μ * (R : ℝ))) *
            Real.exp (lrVel R K J μ * s) * Real.exp (-μ * (G.distSet X Y : ℝ))) := by
          rw [← hfac]; exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ ≤ 2 * ‖B‖ * (‖A‖ * ((Y.card : ℝ) * lrVel R K J μ) *
            Real.exp (lrVel R K J μ * s) * Real.exp (-μ * (G.distSet X Y : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hsum_str (norm_nonneg A)
      _ = (2 * ‖A‖ * ‖B‖ * (Y.card : ℝ) * Real.exp (-μ * (G.distSet X Y : ℝ))) *
            (lrVel R K J μ * Real.exp (lrVel R K J μ * s)) := by ring
  have hcontL : Continuous (fun s => ‖Cmt (Cmt (L.HSub Γ₁) (heis H s A)) B‖) := by
    have hY := heis_continuous H A
    have h1 : Continuous (fun s => Cmt (L.HSub Γ₁) (heis H s A)) :=
      (continuous_const.mul hY).sub (hY.mul continuous_const)
    exact ((h1.mul continuous_const).sub (continuous_const.mul h1)).norm
  have hcontR : Continuous (fun s =>
      (2 * ‖A‖ * ‖B‖ * (Y.card : ℝ) * Real.exp (-μ * (G.distSet X Y : ℝ))) *
        (lrVel R K J μ * Real.exp (lrVel R K J μ * s))) :=
    continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)))
  calc ‖Cmt (heis H t A) B‖
      ≤ ∫ s in (0 : ℝ)..t, ‖Cmt (Cmt (L.HSub Γ₁) (heis H s A)) B‖ := hns
    _ ≤ ∫ s in (0 : ℝ)..t,
          (2 * ‖A‖ * ‖B‖ * (Y.card : ℝ) * Real.exp (-μ * (G.distSet X Y : ℝ))) *
            (lrVel R K J μ * Real.exp (lrVel R K J μ * s)) :=
        intervalIntegral.integral_mono_on ht (hcontL.intervalIntegrable 0 t)
          (hcontR.intervalIntegrable 0 t) hpt
    _ = (2 * ‖A‖ * ‖B‖ * (Y.card : ℝ) * Real.exp (-μ * (G.distSet X Y : ℝ))) *
          (lrVel R K J μ * ∫ s in (0 : ℝ)..t, Real.exp (lrVel R K J μ * s)) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ = 2 * ‖A‖ * ‖B‖ * (Y.card : ℝ) * (Real.exp (lrVel R K J μ * t) - 1) *
          Real.exp (-μ * (G.distSet X Y : ℝ)) := by
        rw [vel_mul_integral_exp]
        ring

/-- Two-sided real-time Lieb–Robinson commutator bound for all `t : ℝ`. -/
theorem lieb_robinson_disjoint {L : LocalHam LA} {R K : ℕ} {J μ : ℝ}
    (hb : L.UniformBound G R K J) (hμ : 0 ≤ μ)
    (Γ : Finset L.Λ) {X Y : Finset V} (hX : X.Nonempty) (hdisj : Disjoint X Y)
    {A B : Op ι} (hA : A ∈ LA.alg X) (hB : B ∈ LA.alg Y) (t : ℝ) :
    ‖Cmt (heis (L.HSub Γ) t A) B‖ ≤
      2 * ‖A‖ * ‖B‖ * (Y.card : ℝ) * (Real.exp (lrVel R K J μ * |t|) - 1) *
        Real.exp (-μ * (G.distSet X Y : ℝ)) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact lieb_robinson_disjoint_nonneg hb hμ Γ hX hdisj hA hB ht
  · rw [abs_of_nonpos ht]
    have hneg : heis (L.HSub Γ) t A = heis (L.neg_localHam.HSub Γ) (-t) A := by
      rw [neg_HSub, heis_neg_ham, neg_neg]
    rw [hneg]
    exact lieb_robinson_disjoint_nonneg (neg_uniformBound hb) hμ Γ hX hdisj hA hB
      (neg_nonneg.mpr ht)

/-- Raw restricted-region truncation bound: if `ballSet X r ⊆ U`, then approximating
`heis HFull t A` by `heis (HRegion U) t A` incurs error at most
`(K * J * exp(μ * R) * U.card + 2 * exp(μ * R)) * ‖A‖ * exp((v + 1) * |t| - μ * r)`. -/
theorem region_truncation_raw {L : LocalHam LA} {R K : ℕ} {J μ : ℝ}
    (hb : L.UniformBound G R K J) (hμ : 0 ≤ μ)
    {X U : Finset V} (hX : X.Nonempty) {r : ℕ} (hU : G.ballSet X r ⊆ U)
    {A : Op ι} (hA : A ∈ LA.alg X) (t : ℝ) :
    ‖heis L.HFull t A - heis (L.HRegion U) t A‖ ≤
      ((K : ℝ) * J * (U.card : ℝ) + 2) * Real.exp (μ * (R : ℝ)) *
        ‖A‖ * Real.exp ((lrVel R K J μ + 1) * |t| - μ * (r : ℝ)) := by
  have htriv : ‖heis L.HFull t A - heis (L.HRegion U) t A‖ ≤ 2 * ‖A‖ := by
    calc ‖heis L.HFull t A - heis (L.HRegion U) t A‖
        ≤ ‖heis L.HFull t A‖ + ‖heis (L.HRegion U) t A‖ := norm_sub_le _ _
      _ = ‖A‖ + ‖A‖ := by rw [heis_norm L.HFull_herm, heis_norm (L.HRegion_herm U)]
      _ = 2 * ‖A‖ := by ring
  by_cases hr : r < R
  · have h1 : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast hr.le
    have hexp1 : 1 ≤ Real.exp (μ * (R : ℝ)) * Real.exp (-μ * (r : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have hexp2 : 1 ≤ Real.exp ((lrVel R K J μ + 1) * |t|) :=
      Real.one_le_exp (mul_nonneg (by linarith [lrVel_nonneg (R := R) (K := K) (μ := μ) hb.posJ])
        (abs_nonneg t))
    have hcoeff : 2 ≤ (K : ℝ) * J * (U.card : ℝ) + 2 := by
      have : 0 ≤ (K : ℝ) * J * (U.card : ℝ) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hb.posJ) (Nat.cast_nonneg _)
      linarith
    have hcoeff_nn : 0 ≤ (K : ℝ) * J * (U.card : ℝ) + 2 := by linarith
    calc ‖heis L.HFull t A - heis (L.HRegion U) t A‖
        ≤ 2 * ‖A‖ := htriv
      _ = 2 * 1 * ‖A‖ * 1 := by ring
      _ ≤ ((K : ℝ) * J * (U.card : ℝ) + 2) *
            (Real.exp (μ * (R : ℝ)) * Real.exp (-μ * (r : ℝ))) *
            ‖A‖ * Real.exp ((lrVel R K J μ + 1) * |t|) := by
          refine mul_le_mul ?_ hexp2 zero_le_one (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg A)
          exact mul_le_mul hcoeff hexp1 zero_le_one hcoeff_nn
      _ = ((K : ℝ) * J * (U.card : ℝ) + 2) * Real.exp (μ * (R : ℝ)) *
            ‖A‖ * Real.exp ((lrVel R K J μ + 1) * |t| - μ * (r : ℝ)) := by
          rw [sub_eq_add_neg, Real.exp_add]
          ring
  · have hRle : R ≤ r := Nat.le_of_not_lt hr
    suffices hnonneg : ∀ (L' : LocalHam LA) (hb' : L'.UniformBound G R K J)
        (hA' : A ∈ LA.alg X) (s : ℝ) (hs : 0 ≤ s),
        ‖heis L'.HFull s A - heis (L'.HRegion U) s A‖ ≤
          ((K : ℝ) * J * (U.card : ℝ) + 2) * Real.exp (μ * (R : ℝ)) *
            ‖A‖ * Real.exp ((lrVel R K J μ + 1) * s - μ * (r : ℝ)) by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]
        exact hnonneg L hb hA t ht
      · rw [abs_of_nonpos ht]
        have h1 : heis L.HFull t A = heis L.neg_localHam.HFull (-t) A := by
          rw [neg_HFull, heis_neg_ham, neg_neg]
        have h2 : heis (L.HRegion U) t A = heis (L.neg_localHam.HRegion U) (-t) A := by
          rw [neg_HRegion, heis_neg_ham, neg_neg]
        rw [h1, h2]
        exact hnonneg L.neg_localHam (neg_uniformBound hb) hA (-t) (neg_nonneg.mpr ht)
    intro L' hb' hA' s hs
    have hduh := heis_diff_norm_le L'.HFull_herm (H' := L'.HRegion U) A hs
    let bdryU := Finset.univ.filter fun α : L'.Λ => ¬ (L'.supp α ⊆ U) ∧ ¬ Disjoint (L'.supp α) U
    have hdiff_eq : L'.HFull - L'.HRegion U =
        ∑ α ∈ Finset.univ.filter (fun α : L'.Λ => ¬ (L'.supp α ⊆ U)), L'.h α := by
      unfold HFull HRegion HSub regionSet
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun α : L'.Λ => L'.supp α ⊆ U)]
      abel
    have hpt : ∀ u ∈ Set.Icc 0 s,
        ‖Cmt (L'.HFull - L'.HRegion U) (heis (L'.HRegion U) u A)‖ ≤
          (K : ℝ) * J * (U.card : ℝ) * Real.exp (μ * (R : ℝ)) *
            ‖A‖ * Real.exp (lrVel R K J μ * u - μ * (r : ℝ)) := by
      intro u hu
      have hY_mem : heis (L'.HRegion U) u A ∈ LA.alg U :=
        L'.heis_HRegion_mem (LA.mono ((G.subset_ballSet X r).trans hU) hA') u
      have hcmt_sum : ∀ (Γ : Finset L'.Λ) (Y : Op ι),
          Cmt (∑ α ∈ Γ, L'.h α) Y = ∑ α ∈ Γ, Cmt (L'.h α) Y := fun Γ Y => by
        simp only [Cmt, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
      have hcmt_eq : Cmt (L'.HFull - L'.HRegion U) (heis (L'.HRegion U) u A) =
          ∑ α ∈ bdryU, Cmt (L'.h α) (heis (L'.HRegion U) u A) := by
        rw [hdiff_eq, hcmt_sum]
        symm
        have hsub_bdry : bdryU ⊆ Finset.univ.filter (fun α : L'.Λ => ¬ (L'.supp α ⊆ U)) :=
          fun α hα => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hα).2.1⟩
        refine Finset.sum_subset hsub_bdry fun α hα hnot => ?_
        have hnsub : ¬ (L'.supp α ⊆ U) := (Finset.mem_filter.mp hα).2
        have hdisjU : Disjoint (L'.supp α) U := by
          by_contra hnd
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnsub, hnd⟩)
        exact sub_eq_zero.mpr (LA.disjoint_comm hdisjU _ (L'.local_mem α) _ hY_mem).eq
      rw [hcmt_eq]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ α ∈ bdryU,
          ‖Cmt (L'.h α) (heis (L'.HRegion U) u A)‖ ≤
            2 * ‖L'.h α‖ * (K : ℝ) * Real.exp (μ * (R : ℝ)) *
              ‖A‖ * Real.exp (lrVel R K J μ * u - μ * (r : ℝ)) := by
        intro α hα
        have hnsub : ¬ (L'.supp α ⊆ U) := (Finset.mem_filter.mp hα).2.1
        have hndU : ¬ Disjoint (L'.supp α) U := (Finset.mem_filter.mp hα).2.2
        have hneα : (L'.supp α).Nonempty := by
          rw [Finset.not_disjoint_iff] at hndU
          obtain ⟨z, hz, _⟩ := hndU
          exact ⟨z, hz⟩
        have hnb : ¬ (L'.supp α ⊆ G.ballSet X r) := fun hsub => hnsub (hsub.trans hU)
        have hdist1 : r + 1 ≤ G.distSet X (L'.supp α) + R :=
          (G.distSet_not_subset_ballSet hX hneα hnb).trans
            (Nat.add_le_add_left (hb'.diam_le α) _)
        have hdisjX : Disjoint X (L'.supp α) := by
          by_contra hndX
          have hz := G.distSet_eq_zero_of_not_disjoint hndX
          omega
        have hrev : Cmt (L'.h α) (heis (L'.HRegion U) u A) =
            -Cmt (heis (L'.HRegion U) u A) (L'.h α) := by simp [Cmt]
        rw [hrev, norm_neg]
        have hlr := lieb_robinson_disjoint_nonneg hb' hμ (L'.regionSet U) hX hdisjX hA'
          (L'.local_mem α) hu.1
        have hexp_sub : Real.exp (lrVel R K J μ * u) - 1 ≤ Real.exp (lrVel R K J μ * u) := by
          linarith
        have hcard_le : ((L'.supp α).card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hb'.card_le α
        have hexp_d : Real.exp (-μ * (G.distSet X (L'.supp α) : ℝ)) ≤
            Real.exp (μ * (R : ℝ)) * Real.exp (-μ * (r : ℝ)) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hd' : (r : ℝ) ≤ (G.distSet X (L'.supp α) : ℝ) + (R : ℝ) := by
            have : r ≤ G.distSet X (L'.supp α) + R := by omega
            exact_mod_cast this
          nlinarith
        calc ‖Cmt (heis (L'.HRegion U) u A) (L'.h α)‖
            ≤ 2 * ‖A‖ * ‖L'.h α‖ * ((L'.supp α).card : ℝ) *
                (Real.exp (lrVel R K J μ * u) - 1) *
                Real.exp (-μ * (G.distSet X (L'.supp α) : ℝ)) := hlr
          _ ≤ 2 * ‖A‖ * ‖L'.h α‖ * (K : ℝ) * Real.exp (lrVel R K J μ * u) *
                (Real.exp (μ * (R : ℝ)) * Real.exp (-μ * (r : ℝ))) := by
              have hne1 : 0 ≤ Real.exp (lrVel R K J μ * u) - 1 := by
                have := Real.one_le_exp (mul_nonneg (lrVel_nonneg (R := R) (K := K) (μ := μ) hb'.posJ) hu.1)
                linarith
              refine mul_le_mul ?_ hexp_d (Real.exp_pos _).le (by positivity)
              refine mul_le_mul ?_ hexp_sub hne1 (by positivity)
              exact mul_le_mul_of_nonneg_left hcard_le (by positivity)
          _ = 2 * ‖L'.h α‖ * (K : ℝ) * Real.exp (μ * (R : ℝ)) *
                ‖A‖ * Real.exp (lrVel R K J μ * u - μ * (r : ℝ)) := by
              rw [sub_eq_add_neg, Real.exp_add]
              ring
      calc (∑ α ∈ bdryU, ‖Cmt (L'.h α) (heis (L'.HRegion U) u A)‖)
          ≤ ∑ α ∈ bdryU, 2 * ‖L'.h α‖ * (K : ℝ) * Real.exp (μ * (R : ℝ)) *
              ‖A‖ * Real.exp (lrVel R K J μ * u - μ * (r : ℝ)) := Finset.sum_le_sum hterm
        _ = (∑ α ∈ bdryU, 2 * ‖L'.h α‖) * ((K : ℝ) * Real.exp (μ * (R : ℝ)) *
              ‖A‖ * Real.exp (lrVel R K J μ * u - μ * (r : ℝ))) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => by ring
        _ ≤ ((U.card : ℝ) * J) * ((K : ℝ) * Real.exp (μ * (R : ℝ)) *
              ‖A‖ * Real.exp (lrVel R K J μ * u - μ * (r : ℝ))) := by
            have hsub : bdryU ⊆ Finset.univ.filter (fun α : L'.Λ => ¬ Disjoint (L'.supp α) U) :=
              fun α hα => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hα).2.2⟩
            have hsum_le : (∑ α ∈ bdryU, 2 * ‖L'.h α‖) ≤ (U.card : ℝ) * J :=
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
                (touch_strength_le hb' Finset.univ U)
            exact mul_le_mul_of_nonneg_right hsum_le (by positivity)
        _ = (K : ℝ) * J * (U.card : ℝ) * Real.exp (μ * (R : ℝ)) *
              ‖A‖ * Real.exp (lrVel R K J μ * u - μ * (r : ℝ)) := by ring
    have hcontL : Continuous (fun u => ‖Cmt (L'.HFull - L'.HRegion U) (heis (L'.HRegion U) u A)‖) := by
      have hY := heis_continuous (L'.HRegion U) A
      exact ((continuous_const.mul hY).sub (hY.mul continuous_const)).norm
    have hcontR : Continuous (fun u =>
        (K : ℝ) * J * (U.card : ℝ) * Real.exp (μ * (R : ℝ)) *
          ‖A‖ * Real.exp (lrVel R K J μ * u - μ * (r : ℝ))) :=
      continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).sub continuous_const))
    have hint : (∫ u in (0 : ℝ)..s, Real.exp (lrVel R K J μ * u)) ≤
        Real.exp ((lrVel R K J μ + 1) * s) := by
      have hmono : ∀ u ∈ Set.Icc 0 s,
          Real.exp (lrVel R K J μ * u) ≤ Real.exp (lrVel R K J μ * s) := by
        intro u hu
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 (lrVel_nonneg hb'.posJ))
      calc (∫ u in (0 : ℝ)..s, Real.exp (lrVel R K J μ * u))
          ≤ ∫ _u in (0 : ℝ)..s, Real.exp (lrVel R K J μ * s) :=
            intervalIntegral.integral_mono_on hs
              ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 s)
              (continuous_const.intervalIntegrable 0 s) hmono
        _ = s * Real.exp (lrVel R K J μ * s) := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        _ ≤ Real.exp s * Real.exp (lrVel R K J μ * s) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp s]) (Real.exp_pos _).le
        _ = Real.exp ((lrVel R K J μ + 1) * s) := by
            rw [← Real.exp_add]; congr 1; ring
    have hcoeff_le : (K : ℝ) * J * (U.card : ℝ) ≤ (K : ℝ) * J * (U.card : ℝ) + 2 := by linarith
    have hKJU_nn : 0 ≤ (K : ℝ) * J * (U.card : ℝ) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hb'.posJ) (Nat.cast_nonneg _)
    calc ‖heis L'.HFull s A - heis (L'.HRegion U) s A‖
        ≤ ∫ u in (0 : ℝ)..s, ‖Cmt (L'.HFull - L'.HRegion U) (heis (L'.HRegion U) u A)‖ := hduh
      _ ≤ ∫ u in (0 : ℝ)..s, (K : ℝ) * J * (U.card : ℝ) * Real.exp (μ * (R : ℝ)) *
            ‖A‖ * Real.exp (lrVel R K J μ * u - μ * (r : ℝ)) :=
          intervalIntegral.integral_mono_on hs (hcontL.intervalIntegrable 0 s)
            (hcontR.intervalIntegrable 0 s) hpt
      _ = ((K : ℝ) * J * (U.card : ℝ) * Real.exp (μ * (R : ℝ)) * ‖A‖ * Real.exp (-μ * (r : ℝ))) *
            ∫ u in (0 : ℝ)..s, Real.exp (lrVel R K J μ * u) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun u _ => ?_
          rw [sub_eq_add_neg, Real.exp_add]
          ring
      _ ≤ ((K : ℝ) * J * (U.card : ℝ) * Real.exp (μ * (R : ℝ)) * ‖A‖ * Real.exp (-μ * (r : ℝ))) *
            Real.exp ((lrVel R K J μ + 1) * s) :=
          mul_le_mul_of_nonneg_left hint
            (mul_nonneg (mul_nonneg (mul_nonneg hKJU_nn (Real.exp_pos _).le) (norm_nonneg A))
              (Real.exp_pos _).le)
      _ ≤ (((K : ℝ) * J * (U.card : ℝ) + 2) * Real.exp (μ * (R : ℝ)) * ‖A‖ *
            Real.exp (-μ * (r : ℝ))) * Real.exp ((lrVel R K J μ + 1) * s) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg A)
          exact mul_le_mul_of_nonneg_right hcoeff_le (Real.exp_pos _).le
      _ = ((K : ℝ) * J * (U.card : ℝ) + 2) * Real.exp (μ * (R : ℝ)) *
            ‖A‖ * Real.exp ((lrVel R K J μ + 1) * s - μ * (r : ℝ)) := by
          rw [sub_eq_add_neg, Real.exp_add]
          ring

/-- Volume-independent constant for polynomial-growth restricted-ball truncation. -/
def truncConst (R K d : ℕ) (J C_vol μ : ℝ) (S_card : ℕ) : ℝ :=
  ((K : ℝ) * J * (S_card : ℝ) * C_vol * MetricGraph.polyExpConst d μ + 2) *
    Real.exp (μ * (R : ℝ))

theorem truncConst_nonneg {R K d S_card : ℕ} {J C_vol μ : ℝ}
    (hJ : 0 ≤ J) (hC : 0 ≤ C_vol) (hμ : 0 < μ) :
    0 ≤ truncConst R K d J C_vol μ S_card := by
  unfold truncConst
  have := MetricGraph.polyExpConst_pos d hμ
  positivity

/-- Volume-independent exponential restricted-ball truncation bound on polynomial-growth graphs.
Works for any region `U = G.ballSet S r` containing `X` (`X ⊆ S`), with constants depending
only on `(R, K, d, J, C_vol, μ, S.card)`. -/
theorem ball_truncation {L : LocalHam LA} {R K d : ℕ} {J C_vol μ : ℝ}
    (hb : L.UniformBound G R K J) (hpg : G.PolyGrowth C_vol d) (hμ : 0 < μ)
    {X S : Finset V} (hX : X.Nonempty) (hXS : X ⊆ S) (r : ℕ)
    {A : Op ι} (hA : A ∈ LA.alg X) (t : ℝ) :
    ‖heis L.HFull t A - heis (L.HRegion (G.ballSet S r)) t A‖ ≤
      truncConst R K d J C_vol μ S.card * ‖A‖ *
        Real.exp ((lrVel R K J μ + 1) * |t| - (μ / 2) * (r : ℝ)) := by
  have hraw := region_truncation_raw hb hμ.le hX (G.ballSet_mono hXS r) hA t
  have hUcard : ((G.ballSet S r).card : ℝ) ≤ (S.card : ℝ) * C_vol * ((r : ℝ) + 1) ^ d := by
    calc ((G.ballSet S r).card : ℝ)
        ≤ ((∑ x ∈ S, (G.ball x r).card : ℕ) : ℝ) :=
          Nat.cast_le.mpr (G.card_ballSet_le S r)
      _ = ∑ x ∈ S, ((G.ball x r).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _x ∈ S, C_vol * ((r : ℝ) + 1) ^ d :=
          Finset.sum_le_sum fun x _ => hpg.ball_card x r
      _ = (S.card : ℝ) * C_vol * ((r : ℝ) + 1) ^ d := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hpoly := MetricGraph.poly_mul_exp_le d hμ r
  have hexp_half : Real.exp (-μ * (r : ℝ)) ≤ Real.exp (-(μ / 2) * (r : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) r])
  have hmain : ((K : ℝ) * J * ((G.ballSet S r).card : ℝ) + 2) * Real.exp (-μ * (r : ℝ)) ≤
      ((K : ℝ) * J * (S.card : ℝ) * C_vol * MetricGraph.polyExpConst d μ + 2) *
        Real.exp (-(μ / 2) * (r : ℝ)) := by
    have h1 : (K : ℝ) * J * ((G.ballSet S r).card : ℝ) * Real.exp (-μ * (r : ℝ)) ≤
        (K : ℝ) * J * (S.card : ℝ) * C_vol * MetricGraph.polyExpConst d μ *
          Real.exp (-(μ / 2) * (r : ℝ)) := by
      have hKJ : 0 ≤ (K : ℝ) * J := mul_nonneg (Nat.cast_nonneg _) hb.posJ
      calc (K : ℝ) * J * ((G.ballSet S r).card : ℝ) * Real.exp (-μ * (r : ℝ))
          ≤ (K : ℝ) * J * ((S.card : ℝ) * C_vol * ((r : ℝ) + 1) ^ d) * Real.exp (-μ * (r : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hUcard hKJ) (Real.exp_pos _).le
        _ = (K : ℝ) * J * (S.card : ℝ) * C_vol * (((r : ℝ) + 1) ^ d * Real.exp (-μ * (r : ℝ))) := by
            ring
        _ ≤ (K : ℝ) * J * (S.card : ℝ) * C_vol *
              (MetricGraph.polyExpConst d μ * Real.exp (-(μ / 2) * (r : ℝ))) :=
            mul_le_mul_of_nonneg_left hpoly (mul_nonneg (mul_nonneg hKJ (Nat.cast_nonneg _)) hpg.posC)
        _ = (K : ℝ) * J * (S.card : ℝ) * C_vol * MetricGraph.polyExpConst d μ *
              Real.exp (-(μ / 2) * (r : ℝ)) := by ring
    have h2 : 2 * Real.exp (-μ * (r : ℝ)) ≤ 2 * Real.exp (-(μ / 2) * (r : ℝ)) :=
      mul_le_mul_of_nonneg_left hexp_half (by norm_num)
    linarith
  refine hraw.trans ?_
  calc ((K : ℝ) * J * ((G.ballSet S r).card : ℝ) + 2) * Real.exp (μ * (R : ℝ)) *
        ‖A‖ * Real.exp ((lrVel R K J μ + 1) * |t| - μ * (r : ℝ))
      = (((K : ℝ) * J * ((G.ballSet S r).card : ℝ) + 2) * Real.exp (-μ * (r : ℝ))) *
          (Real.exp (μ * (R : ℝ)) * ‖A‖ * Real.exp ((lrVel R K J μ + 1) * |t|)) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ (((K : ℝ) * J * (S.card : ℝ) * C_vol * MetricGraph.polyExpConst d μ + 2) *
          Real.exp (-(μ / 2) * (r : ℝ))) *
          (Real.exp (μ * (R : ℝ)) * ‖A‖ * Real.exp ((lrVel R K J μ + 1) * |t|)) :=
        mul_le_mul_of_nonneg_right hmain (by positivity)
    _ = truncConst R K d J C_vol μ S.card * ‖A‖ *
          Real.exp ((lrVel R K J μ + 1) * |t| - (μ / 2) * (r : ℝ)) := by
        unfold truncConst
        rw [sub_eq_add_neg, Real.exp_add]
        ring

end LocalHam

#print axioms LocalHam.lieb_robinson_interaction
#print axioms LocalHam.lieb_robinson_disjoint
#print axioms LocalHam.ball_truncation

end Hubbard.Ward.Locality
