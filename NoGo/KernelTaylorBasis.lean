module
public import NoGo.KernelJetCongr
public import Mathlib.Analysis.Analytic.CPolynomialDef
public import Mathlib.Analysis.Analytic.IteratedFDeriv

@[expose] public section
noncomputable section
namespace Hubbard.Ward.TraceJet
open scoped ContDiff
open Finset
section Assembly
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem JetEq.precompCLM {n : ℕ} {F G : Y → Z} {x : X} (l : X →L[ℝ] Y)
    (h : JetEq n F G (l x)) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    JetEq n (F ∘ l) (G ∘ l) x := by
  intro k hk
  rw [l.iteratedFDeriv_comp_right hF x (by simp),
      l.iteratedFDeriv_comp_right hG x (by simp), h k hk]

theorem JetEq.add {n : ℕ} {F G P Q : X → Y} {x : X}
    (h : JetEq n F G x) (hp : JetEq n P Q x)
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) :
    JetEq n (F+P) (G+Q) x := by
  intro k hk
  rw [iteratedFDeriv_add_apply (hF.contDiffAt.of_le (by simp))
    (hP.contDiffAt.of_le (by simp)),
    iteratedFDeriv_add_apply (hG.contDiffAt.of_le (by simp))
    (hQ.contDiffAt.of_le (by simp)), h k hk, hp k hk]

theorem JetEq.sum {n : ℕ} {ι : Type*} {F G : ι → X → Y} {x : X}
    (s : Finset ι) (h : ∀ i ∈ s, JetEq n (F i) (G i) x)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (F i)) (hg : ∀ i ∈ s, ContDiff ℝ ∞ (G i)) :
    JetEq n (fun y => ∑ i ∈ s, F i y) (fun y => ∑ i ∈ s, G i y) x := by
  intro k hk
  rw [iteratedFDeriv_fun_sum_apply (fun i hi => (hf i hi).contDiffAt.of_le (by simp)),
      iteratedFDeriv_fun_sum_apply (fun i hi => (hg i hi).contDiffAt.of_le (by simp))]
  exact Finset.sum_congr rfl (fun i hi => h i hi k hk)

end Assembly


section Truncation
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Taylor coefficients from the actual real source, not a complex bound. -/
def realTaylor (D : ℕ) (F : X → Y) : FormalMultilinearSeries ℝ X Y :=
  fun k => if k ≤ D then (↑k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k F 0 else 0

theorem realTaylor_finite (D : ℕ) (F : X → Y) :
    ∀ k, D+1 ≤ k → realTaylor D F k = 0 := by
  intro k hk
  simp [realTaylor, show ¬k ≤ D by omega]

theorem realTaylor_jet {D : ℕ} {F : X → Y}
    (hf : ContDiffAt ℝ ω F 0) : JetEq D (realTaylor D F).sum F 0 := by
  intro k hk
  ext v
  have hp := (realTaylor D F).hasFiniteFPowerSeriesOnBall_of_finite (realTaylor_finite D F)
  rw [hp.toHasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace]
  simp only [realTaylor, if_pos hk, ContinuousMultilinearMap.smul_apply]
  have he : ∀ σ : Equiv.Perm (Fin k),
      iteratedFDeriv ℝ k F 0 (fun i => v (σ i)) = iteratedFDeriv ℝ k F 0 v :=
    fun σ => hf.iteratedFDeriv_comp_perm v σ
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀, one_smul]
  exact_mod_cast Nat.factorial_ne_zero k
end Truncation

section Basis
variable {p : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace Y]

theorem realBasis_expansion {k : ℕ}
    (D : (Fin p → ℝ) [×k]→L[ℝ] Y) (z : Fin p → ℝ) :
    D (fun _ => z) = ∑ a : Fin k → Fin p, (∏ i, z (a i)) •
      D (fun i => Pi.single (a i) (1 : ℝ)) := by
  classical
  have hz : (∑ j : Fin p, z j • Pi.single j (1 : ℝ)) = z := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b hb hne
      simp [Ne.symm hne]
    · simp
  let g : Fin k → Fin p → (Fin p → ℝ) := fun _ j => z j • Pi.single j (1 : ℝ)
  calc
    D (fun _ => z) = D.toMultilinearMap (fun i => ∑ j : Fin p, g i j) := by
      change D.toMultilinearMap (fun _ : Fin k => z) =
        D.toMultilinearMap (fun i => ∑ j : Fin p, g i j)
      exact congrArg (fun v : Fin k → (Fin p → ℝ) => D.toMultilinearMap v)
        (funext fun _ => hz.symm)
    _ = ∑ a : Fin k → Fin p, D.toMultilinearMap (fun i => g i (a i)) :=
      D.toMultilinearMap.map_sum g
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      exact D.toMultilinearMap.map_smul_univ _ _

/-- Actual ordered-coordinate Taylor reconstruction. -/
theorem basisTaylor4_realJet {F : (Fin p → ℝ) → Y} (hF : ContDiffAt ℝ ω F 0) (h0 : F 0 = 0) :
    JetEq 4
      (fun z : Fin p → ℝ => ∑ n : Fin 4, ∑ a : Fin (n.val+1) → Fin p,
        (∏ i, z (a i)) •
          (((n.val+1).factorial : ℝ)⁻¹ •
            iteratedFDeriv ℝ (n.val+1) F 0 (fun i => Pi.single (a i) (1 : ℝ))))
      F 0 := by
  have he : (realTaylor 4 F).sum = fun z : Fin p → ℝ =>
      ∑ n : Fin 4, ∑ a : Fin (n.val+1) → Fin p,
        (∏ i, z (a i)) •
          (((n.val+1).factorial : ℝ)⁻¹ •
            iteratedFDeriv ℝ (n.val+1) F 0 (fun i => Pi.single (a i) (1 : ℝ))) := by
    funext z
    rw [(realTaylor 4 F).sum_of_finite (realTaylor_finite 4 F)]
    unfold FormalMultilinearSeries.partialSum
    rw [← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ]
    simp only [Fin.val_zero, realTaylor, Nat.zero_le, if_true, Nat.factorial_zero,
      Nat.cast_one, inv_one, one_smul, iteratedFDeriv_zero_apply, h0, zero_add]
    apply Finset.sum_congr rfl
    intro n hn
    have hn' : n.val + 1 ≤ 4 := by omega
    simp only [Fin.val_succ, if_pos hn']
    rw [realBasis_expansion] <;> rfl
  rw [← he]
  exact realTaylor_jet hF

variable [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]

/-- Complex coefficient polynomial, *restricted to real fields*, has the
same real four-jet. Thus complex growth of the true source is irrelevant. -/
theorem basisTaylor4_complexPoly_realJet {F : (Fin p → ℝ) → Y}
    (hF : ContDiffAt ℝ ω F 0) (h0 : F 0 = 0) :
    JetEq 4
      (fun z : Fin p → ℝ => ∑ n : Fin 4, ∑ a : Fin (n.val+1) → Fin p,
        (∏ i, (z (a i) : ℂ)) •
          (((n.val+1).factorial : ℂ)⁻¹ •
            iteratedFDeriv ℝ (n.val+1) F 0 (fun i => Pi.single (a i) (1 : ℝ))))
      F 0 := by
  convert basisTaylor4_realJet hF h0 using 1
  funext z
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Complex.ofReal_prod, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  have hsm (r : ℝ) (y : Y) : (r : ℂ) • y = r • y := algebraMap_smul ℂ r y
  simp only [hsm]

#print axioms basisTaylor4_complexPoly_realJet
end Basis
end Hubbard.Ward.TraceJet

