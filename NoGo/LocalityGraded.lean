module

public import NoGo.LocalityLR

@[expose] public section

noncomputable section
namespace Hubbard.Ward.Locality
open NormedSpace Matrix MeasureTheory Finset
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Anticommutator of fermionic operators. -/
def Acmt (A B : Op ι) : Op ι := A * B + B * A

theorem norm_acmt_le (A B : Op ι) : ‖Acmt A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  have h1 := norm_mul_le A B
  have h2 := norm_mul_le B A
  calc ‖Acmt A B‖ = ‖A * B + B * A‖ := rfl
    _ ≤ ‖A * B‖ + ‖B * A‖ := norm_add_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ := add_le_add h1 h2
    _ = 2 * ‖A‖ * ‖B‖ := by ring

private theorem acmt_smul_left (c : ℂ) (X B : Op ι) : Acmt (c • X) B = c • Acmt X B := by
  rw [Acmt, Acmt, Matrix.smul_mul, Matrix.mul_smul, smul_add]

private theorem acmt_jacobi_of_commute (H₁ H₂ Y B : Op ι) (hcomm : Commute H₂ B) :
    Acmt (Complex.I • Cmt (H₁ + H₂) Y) B - Complex.I • Cmt H₂ (Acmt Y B) =
      Complex.I • Acmt (Cmt H₁ Y) B := by
  have hcomm_eq : H₂ * B = B * H₂ := hcomm.eq
  have hB1 : H₂ * (B * Y) = B * (H₂ * Y) := by
    rw [← Matrix.mul_assoc, hcomm_eq, Matrix.mul_assoc]
  have hB2 : Y * (H₂ * B) = Y * (B * H₂) := by rw [hcomm_eq]
  have hbase : Acmt (Cmt (H₁ + H₂) Y) B - Cmt H₂ (Acmt Y B) = Acmt (Cmt H₁ Y) B := by
    simp only [Acmt, Cmt, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc] at hB1 hB2 ⊢
    rw [hB1, hB2]
    abel
  rw [acmt_smul_left, ← smul_sub, hbase]

private theorem graded_continuous_cmt_left (X : Op ι) {f : ℝ → Op ι} (hf : Continuous f) :
    Continuous (fun s => Cmt X (f s)) := by
  change Continuous (fun s => X * f s - f s * X)
  exact (continuous_const.mul hf).sub (hf.mul continuous_const)

private theorem continuous_acmt_right {f : ℝ → Op ι} (hf : Continuous f) (Y : Op ι) :
    Continuous (fun s => Acmt (f s) Y) := by
  change Continuous (fun s => f s * Y + Y * f s)
  exact (hf.mul continuous_const).add (continuous_const.mul hf)

private theorem graded_continuous_heis_neg_comp (K : Op ι) {f : ℝ → Op ι} (hf : Continuous f) :
    Continuous (fun s => heis K (-s) (f s)) := by
  let X := Complex.I • K
  have hE1 : Continuous (fun s : ℝ => exp ((-s) • X)) := by
    simpa [neg_smul] using continuous_exp_neg_smul X
  have hE2 : Continuous (fun s : ℝ => exp (-((-s) • X))) := by
    simpa [neg_smul, neg_neg] using continuous_exp_smul X
  exact (hE1.mul hf).mul hE2

private theorem acmt_heis_hasDerivAt (H₁ H₂ A B : Op ι) (hcomm : Commute H₂ B) (s : ℝ) :
    HasDerivAt (fun u : ℝ => heis H₂ (-u) (Acmt (heis (H₁ + H₂) u A) B))
      (heis H₂ (-s) (Complex.I • Acmt (Cmt H₁ (heis (H₁ + H₂) s A)) B)) s := by
  have ha := hasDerivAt_heis (H₁ + H₂) A s
  have h3 : HasDerivAt (fun u : ℝ => Acmt (heis (H₁ + H₂) u A) B)
      (Acmt (Complex.I • Cmt (H₁ + H₂) (heis (H₁ + H₂) s A)) B) s :=
    (ha.mul_const B).add (ha.const_mul B)
  refine (hasDerivAt_heis_neg_comp H₂ h3).congr_deriv ?_
  congr 1
  exact acmt_jacobi_of_commute H₁ H₂ (heis (H₁ + H₂) s A) B hcomm

/-- Nachtergaele–Sims anticommutator integral bound: splitting `H = H₁ + H₂` where
`H₂` commutes with `B` removes `H₂` completely from the differential inequality. -/
theorem acmt_heis_norm_le {H₁ H₂ : Op ι} (hH₂ : H₂.IsHermitian) {A B : Op ι}
    (hcomm : Commute H₂ B) {t : ℝ} (ht : 0 ≤ t) :
    ‖Acmt (heis (H₁ + H₂) t A) B‖ ≤
      ‖Acmt A B‖ + ∫ s in (0 : ℝ)..t, ‖Acmt (Cmt H₁ (heis (H₁ + H₂) s A)) B‖ := by
  let F : ℝ → Op ι := fun s => heis H₂ (-s) (Acmt (heis (H₁ + H₂) s A) B)
  have hcont : Continuous (fun s => heis H₂ (-s) (Complex.I • Acmt (Cmt H₁ (heis (H₁ + H₂) s A)) B)) :=
    graded_continuous_heis_neg_comp H₂
      ((continuous_acmt_right (graded_continuous_cmt_left H₁ (heis_continuous (H₁ + H₂) A)) B).const_smul Complex.I)
  have hbound := norm_le_norm_zero_add_integral_deriv ht
    (fun s _ => acmt_heis_hasDerivAt H₁ H₂ A B hcomm s) hcont.continuousOn
  have hFt : ‖F t‖ = ‖Acmt (heis (H₁ + H₂) t A) B‖ := heis_norm hH₂ (-t) _
  have hF0 : F 0 = Acmt A B := by simp [F, heis_zero]
  change ‖F t‖ ≤ ‖F 0‖ + _ at hbound
  rw [hFt, hF0] at hbound
  refine hbound.trans (add_le_add le_rfl (le_of_eq ?_))
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [heis_norm hH₂ (-s), norm_smul, Complex.norm_I, one_mul]


namespace LocalHam
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : MetricGraph V} {LA : LocalAlgebra V ι}

/-- Auxiliary continuous max over a `Finset` with floor `0`. -/
private def graded_finMax {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ :=
  s.fold max 0 f

private theorem graded_finMax_nonneg {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ graded_finMax s f := by
  classical
  unfold graded_finMax
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_max_of_le_right ih

private theorem graded_le_finMax {α : Type*} {s : Finset α} {f : α → ℝ} {a : α} (ha : a ∈ s) :
    f a ≤ graded_finMax s f := by
  classical
  unfold graded_finMax
  induction s using Finset.induction_on with
  | empty => cases ha
  | @insert b s hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | hmem
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hmem)

private theorem graded_finMax_le {α : Type*} {s : Finset α} {f : α → ℝ} {M : ℝ}
    (h0 : 0 ≤ M) (hf : ∀ a ∈ s, f a ≤ M) : graded_finMax s f ≤ M := by
  classical
  unfold graded_finMax
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact max_le (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem graded_continuous_finMax {α : Type*} (s : Finset α) {f : α → ℝ → ℝ}
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun t => graded_finMax s (fun a => f a t)) := by
  classical
  unfold graded_finMax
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

private theorem graded_continuous_sum_finset {α : Type*} (s : Finset α) {f : α → ℝ → ℝ}
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun r => ∑ a ∈ s, f a r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun r => ∑ b ∈ insert a s, f b r) = fun r => f a r + ∑ b ∈ s, f b r := by
      funext r; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem graded_intervalIntegral_sum_cont {α : Type*} (s : Finset α) {f : α → ℝ → ℝ}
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
      ((graded_continuous_sum_finset s fun y hy => hf y (Finset.mem_insert_of_mem hy)).intervalIntegrable a b),
      ih fun y hy => hf y (Finset.mem_insert_of_mem hy)]

/-- Core Lieb–Robinson bound against every interaction term `h β`, uniform in volume. -/
theorem lieb_robinson_interaction_of_commutes {L : LocalHam LA} {R K : ℕ} {J μ : ℝ}
    (hb : L.UniformBound G R K J) (hμ : 0 ≤ μ)
    (Γ : Finset L.Λ) {X : Finset V} (hX : X.Nonempty)
    {A : Op ι} (hA : ∀ β, Disjoint X (L.supp β) → Commute A (L.h β)) {t : ℝ} (ht : 0 ≤ t) :
    ∀ β ∈ Γ, ‖Cmt (heis (L.HSub Γ) t A) (L.h β)‖ ≤
      2 * ‖A‖ * ‖L.h β‖ * Real.exp (lrVel R K J μ * t - μ * (G.distSet X (L.supp β) : ℝ)) := by
  let H := L.HSub Γ
  let u : L.Λ → ℝ → ℝ := fun β s => ‖Cmt (heis H s A) (L.h β)‖
  let w : L.Λ → ℝ → ℝ := fun β s =>
    if L.h β = 0 then 0 else
      Real.exp (μ * (G.distSet X (L.supp β) : ℝ)) * u β s / (2 * ‖L.h β‖)
  let W : ℝ → ℝ := fun s => graded_finMax Γ fun β => w β s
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
  have hW_cont : Continuous W := graded_continuous_finMax Γ hw_cont
  have hW_step : ∀ s : ℝ, 0 ≤ s → W s ≤ ‖A‖ + lrVel R K J μ * ∫ r in (0 : ℝ)..s, W r := by
    intro s hs
    refine graded_finMax_le (add_nonneg (norm_nonneg A) (mul_nonneg (lrVel_nonneg hb.posJ)
      (intervalIntegral.integral_nonneg hs fun r _ => graded_finMax_nonneg Γ _))) fun β hβ => ?_
    by_cases h0 : L.h β = 0
    · simp only [w, h0, ite_true]
      exact add_nonneg (norm_nonneg A) (mul_nonneg (lrVel_nonneg hb.posJ)
        (intervalIntegral.integral_nonneg hs fun r _ => graded_finMax_nonneg Γ _))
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
        · rw [cmt_commute (hA β hd), norm_zero, mul_zero]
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
                ((graded_continuous_sum_finset Γ₁ hcontR).intervalIntegrable 0 s) hpt
          _ = ∑ α ∈ Γ₁, ∫ r in (0 : ℝ)..s, 2 * ‖L.h β‖ * u α r :=
              graded_intervalIntegral_sum_cont Γ₁ hcontR 0 s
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
            exact mul_le_mul_of_nonneg_left (graded_le_finMax (f := fun β => w β r) hαΓ) (by positivity)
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
                  intervalIntegral.integral_nonneg hs fun r _ => graded_finMax_nonneg Γ _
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
                intervalIntegral.integral_nonneg hs fun r _ => graded_finMax_nonneg Γ _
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
  have hw_le : w β t ≤ ‖A‖ * Real.exp (lrVel R K J μ * t) := (graded_le_finMax hβ).trans hW_gron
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

private theorem graded_vel_mul_integral_exp (v t : ℝ) :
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

/-- General volume-independent real-time Lieb–Robinson anticommutator bound for disjoint supports
(valid for all `t : ℝ` and any sub-Hamiltonian `L.HSub Γ`). -/
theorem lieb_robinson_anticommutator_nonneg {L : LocalHam LA} {R K : ℕ} {J μ : ℝ}
    (hb : L.UniformBound G R K J) (hμ : 0 ≤ μ)
    (Γ : Finset L.Λ) {X Y : Finset V} (hX : X.Nonempty) (hdisj : Disjoint X Y)
    {A B : Op ι} (hA : ∀ β, Disjoint X (L.supp β) → Commute A (L.h β)) (hB : ∀ α, Disjoint (L.supp α) Y → Commute (L.h α) B) (hAB : Acmt A B = 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖Acmt (heis (L.HSub Γ) t A) B‖ ≤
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
    Commute.sum_left Γ₂ (fun α => L.h α) B fun α hα => hB α (Finset.mem_filter.mp hα).2
  have hns := acmt_heis_norm_le (H₁ := L.HSub Γ₁) (L.HSub_herm Γ₂) hcomm ht (A := A)
  rw [← hsplit, hAB, norm_zero, zero_add] at hns
  have hpt : ∀ s ∈ Set.Icc 0 t,
      ‖Acmt (Cmt (L.HSub Γ₁) (heis H s A)) B‖ ≤
        (2 * ‖A‖ * ‖B‖ * (Y.card : ℝ) * Real.exp (-μ * (G.distSet X Y : ℝ))) *
          (lrVel R K J μ * Real.exp (lrVel R K J μ * s)) := by
    intro s hs
    have hcmt_sum : Cmt (L.HSub Γ₁) (heis H s A) = ∑ α ∈ Γ₁, Cmt (L.h α) (heis H s A) := by
      simp only [HSub, Cmt, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
    have h1 : ‖Acmt (Cmt (L.HSub Γ₁) (heis H s A)) B‖ ≤
        2 * ‖B‖ * ∑ α ∈ Γ₁, ‖Cmt (heis H s A) (L.h α)‖ := by
      calc ‖Acmt (Cmt (L.HSub Γ₁) (heis H s A)) B‖
          ≤ 2 * ‖Cmt (L.HSub Γ₁) (heis H s A)‖ * ‖B‖ := norm_acmt_le _ _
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
      have hlr := lieb_robinson_interaction_of_commutes hb hμ Γ hX hA hs.1 α hαΓ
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
    calc ‖Acmt (Cmt (L.HSub Γ₁) (heis H s A)) B‖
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
  have hcontL : Continuous (fun s => ‖Acmt (Cmt (L.HSub Γ₁) (heis H s A)) B‖) := by
    have hY := heis_continuous H A
    have h1 : Continuous (fun s => Cmt (L.HSub Γ₁) (heis H s A)) :=
      (continuous_const.mul hY).sub (hY.mul continuous_const)
    exact ((h1.mul continuous_const).add (continuous_const.mul h1)).norm
  have hcontR : Continuous (fun s =>
      (2 * ‖A‖ * ‖B‖ * (Y.card : ℝ) * Real.exp (-μ * (G.distSet X Y : ℝ))) *
        (lrVel R K J μ * Real.exp (lrVel R K J μ * s))) :=
    continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)))
  calc ‖Acmt (heis H t A) B‖
      ≤ ∫ s in (0 : ℝ)..t, ‖Acmt (Cmt (L.HSub Γ₁) (heis H s A)) B‖ := hns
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
        rw [graded_vel_mul_integral_exp]
        ring

/-- Two-sided real-time Lieb–Robinson anticommutator bound for all `t : ℝ`. -/
theorem lieb_robinson_anticommutator {L : LocalHam LA} {R K : ℕ} {J μ : ℝ}
    (hb : L.UniformBound G R K J) (hμ : 0 ≤ μ)
    (Γ : Finset L.Λ) {X Y : Finset V} (hX : X.Nonempty) (hdisj : Disjoint X Y)
    {A B : Op ι} (hA : ∀ β, Disjoint X (L.supp β) → Commute A (L.h β)) (hB : ∀ α, Disjoint (L.supp α) Y → Commute (L.h α) B) (hAB : Acmt A B = 0) (t : ℝ) :
    ‖Acmt (heis (L.HSub Γ) t A) B‖ ≤
      2 * ‖A‖ * ‖B‖ * (Y.card : ℝ) * (Real.exp (lrVel R K J μ * |t|) - 1) *
        Real.exp (-μ * (G.distSet X Y : ℝ)) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact lieb_robinson_anticommutator_nonneg hb hμ Γ hX hdisj hA hB hAB ht
  · rw [abs_of_nonpos ht]
    have hneg : heis (L.HSub Γ) t A = heis (L.neg_localHam.HSub Γ) (-t) A := by
      rw [neg_HSub, heis_neg_ham, neg_neg]
    rw [hneg]
    exact lieb_robinson_anticommutator_nonneg (neg_uniformBound hb) hμ Γ hX hdisj (fun β hd => (hA β hd).neg_right) (fun α hd => (hB α hd).neg_left) hAB
      (neg_nonneg.mpr ht)


end LocalHam
end Hubbard.Ward.Locality

#print axioms Hubbard.Ward.Locality.acmt_heis_norm_le
#print axioms Hubbard.Ward.Locality.LocalHam.lieb_robinson_interaction_of_commutes
#print axioms Hubbard.Ward.Locality.LocalHam.lieb_robinson_anticommutator
