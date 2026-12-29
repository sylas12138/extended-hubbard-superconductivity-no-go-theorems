module

public import NoGo.LocalityDiff
public import NoGo.WardKernels
public import NoGo.WardRemainder

@[expose] public section

/-!
# Quasi-local operator algebra, commutator closure, and local gauge families

We define the exponential `QuasiLocal` predicate (diameter norm decay plus
quasi-local support approximation in `LA.alg`), prove its closure under
commutators `Cmt`, show how `QuasiLocal` bounds immediately imply all four
contact classes (`AllContact`, `ThreeContact`, `PairContact`, `CommContact`),
and set up `LocalGaugeFamily` together with its exact `Kernels` bridge to
`TraceJet.taps` and `Kernels.Conjugate`.
-/

noncomputable section
namespace Hubbard.Ward.Locality

open Finset Matrix NormedSpace
open scoped ContDiff Matrix.Norms.L2Operator

section QuasiLocal

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- An operator `A` is `(C, α)`-quasi-local around anchor set `I` if its norm decays
exponentially in `diam I` and it admits approximants in `LA.alg (ballSet I r)` with
exponentially small error in `r`. -/
structure QuasiLocal (G : MetricGraph V) (LA : LocalAlgebra V ι)
    (I : Finset V) (A : Op ι) (C α : ℝ) : Prop where
  nonnegC : 0 ≤ C
  nonnegα : 0 ≤ α
  norm_diam : ‖A‖ ≤ C * Real.exp (-α * (G.diam I : ℝ))
  approx : ∀ r : ℕ, ∃ B ∈ LA.alg (G.ballSet I r), ‖A - B‖ ≤ C * Real.exp (-α * (r : ℝ))

namespace QuasiLocal

variable {G : MetricGraph V} {LA : LocalAlgebra V ι}

theorem norm_le {I : Finset V} {A : Op ι} {C α : ℝ} (h : QuasiLocal G LA I A C α) :
    ‖A‖ ≤ C := by
  have hexp : Real.exp (-α * (G.diam I : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [h.nonnegα, Nat.cast_nonneg (α := ℝ) (G.diam I)])
  exact h.norm_diam.trans (by nlinarith [h.nonnegC])

theorem mono {I : Finset V} {A : Op ι} {C C' α α' : ℝ}
    (h : QuasiLocal G LA I A C α) (hC : C ≤ C') (hα0 : 0 ≤ α') (hα : α' ≤ α) :
    QuasiLocal G LA I A C' α' := by
  refine ⟨h.nonnegC.trans hC, hα0, ?_, ?_⟩
  · have hexp : Real.exp (-α * (G.diam I : ℝ)) ≤ Real.exp (-α' * (G.diam I : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (G.diam I)])
    exact h.norm_diam.trans (mul_le_mul hC hexp (Real.exp_pos _).le (h.nonnegC.trans hC))
  · intro r
    obtain ⟨B, hB, hdist⟩ := h.approx r
    have hexp : Real.exp (-α * (r : ℝ)) ≤ Real.exp (-α' * (r : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) r])
    exact ⟨B, hB, hdist.trans (mul_le_mul hC hexp (Real.exp_pos _).le (h.nonnegC.trans hC))⟩

/-- Closure of `QuasiLocal` under commutators: if `A` is quasi-local on `I` and `B`
on `J` at rate `α`, then `Cmt A B` is quasi-local on `I ∪ J` at rate `α / 3`. -/
theorem cmt {I J : Finset V} (hI : I.Nonempty) (hJ : J.Nonempty)
    {A B : Op ι} {C₁ C₂ α : ℝ}
    (hA : QuasiLocal G LA I A C₁ α) (hB : QuasiLocal G LA J B C₂ α) :
    QuasiLocal G LA (I ∪ J) (Cmt A B) (6 * C₁ * C₂ * Real.exp α) (α / 3) := by
  have hC1 := hA.nonnegC
  have hC2 := hB.nonnegC
  have hα := hA.nonnegα
  have hC' : 0 ≤ 6 * C₁ * C₂ * Real.exp α := by positivity
  have happrox_raw : ∀ r : ℕ, ∃ Ar ∈ LA.alg (G.ballSet I r), ∃ Br ∈ LA.alg (G.ballSet J r),
      ‖Cmt A B - Cmt Ar Br‖ ≤ 6 * C₁ * C₂ * Real.exp (-α * (r : ℝ)) := by
    intro r
    obtain ⟨Ar, hAr_mem, hAr_err⟩ := hA.approx r
    obtain ⟨Br, hBr_mem, hBr_err⟩ := hB.approx r
    have hAr_norm : ‖Ar‖ ≤ 2 * C₁ := by
      have hexp : Real.exp (-α * (r : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) r])
      have h1 : ‖A - Ar‖ ≤ C₁ := hAr_err.trans (by nlinarith)
      have htri : ‖Ar‖ ≤ ‖A‖ + ‖A - Ar‖ := by
        simpa [sub_sub_cancel] using norm_sub_le A (A - Ar)
      linarith [hA.norm_le]
    have hdecomp : Cmt A B - Cmt Ar Br = Cmt (A - Ar) B + Cmt Ar (B - Br) := by
      simp only [Cmt, Matrix.sub_mul, Matrix.mul_sub]
      abel
    have h1 : ‖Cmt (A - Ar) B‖ ≤ 2 * C₁ * C₂ * Real.exp (-α * (r : ℝ)) := by
      calc ‖Cmt (A - Ar) B‖
          ≤ 2 * ‖A - Ar‖ * ‖B‖ := norm_cmt_le _ _
        _ ≤ 2 * (C₁ * Real.exp (-α * (r : ℝ))) * C₂ := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hAr_err (by norm_num)) hB.norm_le
              (norm_nonneg B) (by positivity)
        _ = 2 * C₁ * C₂ * Real.exp (-α * (r : ℝ)) := by ring
    have h2 : ‖Cmt Ar (B - Br)‖ ≤ 4 * C₁ * C₂ * Real.exp (-α * (r : ℝ)) := by
      calc ‖Cmt Ar (B - Br)‖
          ≤ 2 * ‖Ar‖ * ‖B - Br‖ := norm_cmt_le _ _
        _ ≤ 2 * (2 * C₁) * (C₂ * Real.exp (-α * (r : ℝ))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hAr_norm (by norm_num)) hBr_err
              (norm_nonneg _) (by positivity)
        _ = 4 * C₁ * C₂ * Real.exp (-α * (r : ℝ)) := by ring
    refine ⟨Ar, hAr_mem, Br, hBr_mem, ?_⟩
    rw [hdecomp]
    exact (norm_add_le _ _).trans (by linarith)
  have hbound_int : ‖Cmt A B‖ ≤
      2 * C₁ * C₂ * Real.exp (-α * ((G.diam I : ℝ) + (G.diam J : ℝ))) := by
    calc ‖Cmt A B‖
        ≤ 2 * ‖A‖ * ‖B‖ := norm_cmt_le _ _
      _ ≤ 2 * (C₁ * Real.exp (-α * (G.diam I : ℝ))) * (C₂ * Real.exp (-α * (G.diam J : ℝ))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hA.norm_diam (by norm_num)) hB.norm_diam
            (norm_nonneg B) (by positivity)
      _ = 2 * C₁ * C₂ * (Real.exp (-α * (G.diam I : ℝ)) * Real.exp (-α * (G.diam J : ℝ))) := by ring
      _ = 2 * C₁ * C₂ * Real.exp (-α * ((G.diam I : ℝ) + (G.diam J : ℝ))) := by
          rw [← Real.exp_add]; congr 2; ring
  have hbound_sep : ‖Cmt A B‖ ≤
      6 * C₁ * C₂ * Real.exp α * Real.exp (-(α / 2) * (G.distSet I J : ℝ)) := by
    by_cases hd : G.distSet I J = 0
    · rw [hd, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
      have he1 : 1 ≤ Real.exp α := Real.one_le_exp hα
      calc ‖Cmt A B‖ ≤ 2 * ‖A‖ * ‖B‖ := norm_cmt_le _ _
        _ ≤ 2 * C₁ * C₂ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hA.norm_le (by norm_num)) hB.norm_le
              (norm_nonneg B) (by positivity)
        _ ≤ 6 * C₁ * C₂ * Real.exp α := by nlinarith [mul_nonneg hC1 hC2]
    · let r : ℕ := (G.distSet I J - 1) / 2
      have h2r : 2 * r < G.distSet I J := by omega
      have hdisj := G.disjoint_ballSet hI hJ h2r
      obtain ⟨Ar, hAr, Br, hBr, herr⟩ := happrox_raw r
      have hzero : Cmt Ar Br = 0 := cmt_commute (LA.disjoint_comm hdisj Ar hAr Br hBr)
      rw [hzero, sub_zero] at herr
      have hle_d : (G.distSet I J : ℝ) ≤ 2 * (r : ℝ) + 2 := by
        have : G.distSet I J ≤ 2 * r + 2 := by omega
        exact_mod_cast this
      have hexp : Real.exp (-α * (r : ℝ)) ≤ Real.exp α * Real.exp (-(α / 2) * (G.distSet I J : ℝ)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith
      calc ‖Cmt A B‖ ≤ 6 * C₁ * C₂ * Real.exp (-α * (r : ℝ)) := herr
        _ ≤ 6 * C₁ * C₂ * (Real.exp α * Real.exp (-(α / 2) * (G.distSet I J : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = 6 * C₁ * C₂ * Real.exp α * Real.exp (-(α / 2) * (G.distSet I J : ℝ)) := by ring
  refine ⟨hC', by linarith, ?_, ?_⟩
  · have hdiam_tri : (G.diam (I ∪ J) : ℝ) ≤ (G.diam I : ℝ) + (G.diam J : ℝ) + (G.distSet I J : ℝ) := by
      exact_mod_cast G.diam_union_le hI hJ
    by_cases hcase : (G.diam (I ∪ J) : ℝ) / 3 ≤ (G.diam I : ℝ) + (G.diam J : ℝ)
    · have hexp : Real.exp (-α * ((G.diam I : ℝ) + (G.diam J : ℝ))) ≤
          Real.exp (-(α / 3) * (G.diam (I ∪ J) : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have he1 : 1 ≤ Real.exp α := Real.one_le_exp hα
      have hc : 2 * C₁ * C₂ ≤ 6 * C₁ * C₂ * Real.exp α := by nlinarith [mul_nonneg hC1 hC2]
      exact hbound_int.trans (mul_le_mul hc hexp (Real.exp_pos _).le hC')
    · have hsep_ge : 2 * (G.diam (I ∪ J) : ℝ) / 3 ≤ (G.distSet I J : ℝ) := by linarith
      have hexp : Real.exp (-(α / 2) * (G.distSet I J : ℝ)) ≤
          Real.exp (-(α / 3) * (G.diam (I ∪ J) : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact hbound_sep.trans (mul_le_mul_of_nonneg_left hexp hC')
  · intro r
    obtain ⟨Ar, hAr, Br, hBr, herr⟩ := happrox_raw r
    have hAr' : Ar ∈ LA.alg (G.ballSet (I ∪ J) r) :=
      LA.mono (G.ballSet_mono Finset.subset_union_left r) hAr
    have hBr' : Br ∈ LA.alg (G.ballSet (I ∪ J) r) :=
      LA.mono (G.ballSet_mono Finset.subset_union_right r) hBr
    have hcmt_mem : Cmt Ar Br ∈ LA.alg (G.ballSet (I ∪ J) r) :=
      (LA.alg _).sub_mem ((LA.alg _).mul_mem hAr' hBr') ((LA.alg _).mul_mem hBr' hAr')
    have he1 : 1 ≤ Real.exp α := Real.one_le_exp hα
    have hexp : Real.exp (-α * (r : ℝ)) ≤ Real.exp (-(α / 3) * (r : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) r])
    refine ⟨Cmt Ar Br, hcmt_mem, herr.trans ?_⟩
    calc 6 * C₁ * C₂ * Real.exp (-α * (r : ℝ))
        ≤ (6 * C₁ * C₂ * Real.exp α) * Real.exp (-(α / 3) * (r : ℝ)) :=
          mul_le_mul (by nlinarith [mul_nonneg hC1 hC2]) hexp (Real.exp_pos _).le hC'

end QuasiLocal

section ContactsFromDiameter

variable {V E ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
variable {G : MetricGraph V}

/-- Standard exponential weight on edges from anchor distances. -/
def edgeWeight (G : MetricGraph V) (anchor : E → V) (C γ : ℝ) (e f : E) : ℝ :=
  C * Real.exp (-γ * (G.dist (anchor e) (anchor f) : ℝ))

theorem pairContact_of_diam {anchor : E → V} {edgeSupp : E → Finset V}
    (hanch : ∀ e, anchor e ∈ edgeSupp e)
    {P : E → E → Op ι} {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 ≤ γ)
    (hP : ∀ a b, ‖P a b‖ ≤ C * Real.exp (-γ * (G.diam (edgeSupp a ∪ edgeSupp b) : ℝ))) :
    Hubbard.Ward.PairContact (edgeWeight G anchor C γ) P := by
  intro a b
  refine (hP a b).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC)
  have hd : G.dist (anchor a) (anchor b) ≤ G.diam (edgeSupp a ∪ edgeSupp b) :=
    G.dist_le_diam (Finset.mem_union_left _ (hanch a)) (Finset.mem_union_right _ (hanch b))
  have hd' : (G.dist (anchor a) (anchor b) : ℝ) ≤ (G.diam (edgeSupp a ∪ edgeSupp b) : ℝ) := by
    exact_mod_cast hd
  nlinarith

theorem threeContact_of_diam {anchor : E → V} {edgeSupp : E → Finset V}
    (hanch : ∀ e, anchor e ∈ edgeSupp e)
    {P : E → E → E → Op ι} {C γ : ℝ} (hC1 : 1 ≤ C) (hγ : 0 ≤ γ)
    (hP : ∀ a b c, ‖P a b c‖ ≤
      C * Real.exp (-(2 * γ) * (G.diam (edgeSupp a ∪ edgeSupp b ∪ edgeSupp c) : ℝ))) :
    Hubbard.Ward.ThreeContact (edgeWeight G anchor C γ) P := by
  intro a b c
  have hC : 0 ≤ C := by linarith
  have hCsq : C ≤ C * C := by nlinarith
  have hd1 : (G.dist (anchor a) (anchor c) : ℝ) ≤
      (G.diam (edgeSupp a ∪ edgeSupp b ∪ edgeSupp c) : ℝ) := by
    exact_mod_cast G.dist_le_diam
      (Finset.mem_union_left _ (Finset.mem_union_left _ (hanch a)))
      (Finset.mem_union_right _ (hanch c))
  have hd2 : (G.dist (anchor b) (anchor c) : ℝ) ≤
      (G.diam (edgeSupp a ∪ edgeSupp b ∪ edgeSupp c) : ℝ) := by
    exact_mod_cast G.dist_le_diam
      (Finset.mem_union_left _ (Finset.mem_union_right _ (hanch b)))
      (Finset.mem_union_right _ (hanch c))
  have hexp : Real.exp (-(2 * γ) * (G.diam (edgeSupp a ∪ edgeSupp b ∪ edgeSupp c) : ℝ)) ≤
      Real.exp (-γ * (G.dist (anchor a) (anchor c) : ℝ)) *
        Real.exp (-γ * (G.dist (anchor b) (anchor c) : ℝ)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  refine (hP a b c).trans ?_
  calc C * Real.exp (-(2 * γ) * (G.diam (edgeSupp a ∪ edgeSupp b ∪ edgeSupp c) : ℝ))
      ≤ (C * C) * (Real.exp (-γ * (G.dist (anchor a) (anchor c) : ℝ)) *
          Real.exp (-γ * (G.dist (anchor b) (anchor c) : ℝ))) :=
        mul_le_mul hCsq hexp (Real.exp_pos _).le (by positivity)
    _ = edgeWeight G anchor C γ a c * edgeWeight G anchor C γ b c := by
        unfold edgeWeight; ring

theorem allContact_of_diam {anchor : E → V} {edgeSupp : E → Finset V}
    (hanch : ∀ e, anchor e ∈ edgeSupp e)
    {P : E → E → E → E → Op ι} {C γ : ℝ} (hC1 : 1 ≤ C) (hγ : 0 ≤ γ)
    (hP : ∀ a b c d, ‖P a b c d‖ ≤
      C * Real.exp (-(2 * γ) * (G.diam (edgeSupp a ∪ edgeSupp b ∪ edgeSupp c ∪ edgeSupp d) : ℝ))) :
    Hubbard.Ward.AllContact (edgeWeight G anchor C γ) P := by
  intro a b c d
  have hC : 0 ≤ C := by linarith
  have hCsq : C ≤ C * C := by nlinarith
  have hd1 : (G.dist (anchor a) (anchor c) : ℝ) ≤
      (G.diam (edgeSupp a ∪ edgeSupp b ∪ edgeSupp c ∪ edgeSupp d) : ℝ) := by
    exact_mod_cast G.dist_le_diam
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hanch a))))
      (Finset.mem_union_left _ (Finset.mem_union_right _ (hanch c)))
  have hd2 : (G.dist (anchor b) (anchor d) : ℝ) ≤
      (G.diam (edgeSupp a ∪ edgeSupp b ∪ edgeSupp c ∪ edgeSupp d) : ℝ) := by
    exact_mod_cast G.dist_le_diam
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hanch b))))
      (Finset.mem_union_right _ (hanch d))
  have hexp : Real.exp (-(2 * γ) * (G.diam (edgeSupp a ∪ edgeSupp b ∪ edgeSupp c ∪ edgeSupp d) : ℝ)) ≤
      Real.exp (-γ * (G.dist (anchor a) (anchor c) : ℝ)) *
        Real.exp (-γ * (G.dist (anchor b) (anchor d) : ℝ)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  refine (hP a b c d).trans ?_
  calc C * Real.exp (-(2 * γ) * (G.diam (edgeSupp a ∪ edgeSupp b ∪ edgeSupp c ∪ edgeSupp d) : ℝ))
      ≤ (C * C) * (Real.exp (-γ * (G.dist (anchor a) (anchor c) : ℝ)) *
          Real.exp (-γ * (G.dist (anchor b) (anchor d) : ℝ))) :=
        mul_le_mul hCsq hexp (Real.exp_pos _).le (by positivity)
    _ = edgeWeight G anchor C γ a c * edgeWeight G anchor C γ b d := by
        unfold edgeWeight; ring

theorem commContact_of_diam {anchor : E → V} {edgeSupp : E → Finset V}
    (hanch : ∀ e, anchor e ∈ edgeSupp e)
    {P : E → E → Op ι} {X : E → Op ι} {C γ : ℝ} (hC1 : 1 ≤ C) (hγ : 0 ≤ γ)
    (hPX : ∀ a b l, ‖Cmt (P a b) (X l)‖ ≤
      C * Real.exp (-(2 * γ) * (G.diam (edgeSupp a ∪ edgeSupp b ∪ edgeSupp l) : ℝ))) :
    Hubbard.Ward.CommContact (edgeWeight G anchor C γ) P X := by
  intro a b l
  have hC : 0 ≤ C := by linarith
  have hCsq : C ≤ C * C := by nlinarith
  have hd1 : (G.dist (anchor a) (anchor b) : ℝ) ≤
      (G.diam (edgeSupp a ∪ edgeSupp b ∪ edgeSupp l) : ℝ) := by
    exact_mod_cast G.dist_le_diam
      (Finset.mem_union_left _ (Finset.mem_union_left _ (hanch a)))
      (Finset.mem_union_left _ (Finset.mem_union_right _ (hanch b)))
  have hd2 : (G.dist (anchor a) (anchor l) : ℝ) ≤
      (G.diam (edgeSupp a ∪ edgeSupp b ∪ edgeSupp l) : ℝ) := by
    exact_mod_cast G.dist_le_diam
      (Finset.mem_union_left _ (Finset.mem_union_left _ (hanch a)))
      (Finset.mem_union_right _ (hanch l))
  have hexp : Real.exp (-(2 * γ) * (G.diam (edgeSupp a ∪ edgeSupp b ∪ edgeSupp l) : ℝ)) ≤
      Real.exp (-γ * (G.dist (anchor a) (anchor b) : ℝ)) *
        Real.exp (-γ * (G.dist (anchor a) (anchor l) : ℝ)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  refine (hPX a b l).trans ?_
  calc C * Real.exp (-(2 * γ) * (G.diam (edgeSupp a ∪ edgeSupp b ∪ edgeSupp l) : ℝ))
      ≤ (C * C) * (Real.exp (-γ * (G.dist (anchor a) (anchor b) : ℝ)) *
          Real.exp (-γ * (G.dist (anchor a) (anchor l) : ℝ))) :=
        mul_le_mul hCsq hexp (Real.exp_pos _).le (by positivity)
    _ = edgeWeight G anchor C γ a b * edgeWeight G anchor C γ a l := by
        unfold edgeWeight; ring

end ContactsFromDiameter

end QuasiLocal

section GaugeFamily

variable {V E ι : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable [Fintype ι] [DecidableEq ι]

/-- Real gauge field parameter space: `p` real coordinates per edge `e : E`. -/
abbrev Param (E : Type) (p : ℕ) := E → Fin p → ℝ

/-- Single-edge tangent direction in `Param E p`. -/
def edgeDir {p : ℕ} (e : E) (v : Fin p → ℝ) : Param E p :=
  Pi.single e v

/-- Real-linear field combination along fixed edge axis `v`. -/
def linField {p : ℕ} (v : Fin p → ℝ) (a : E → ℝ) : Param E p :=
  ∑ e : E, a e • edgeDir e v

/-- A finite-volume local gauged Hermitian matrix Hamiltonian family `H(x) = K₀ + ∑_e Δ_e(x_e)`,
where each edge perturbation `Δ_e` is locally supported on `edgeSupp e`, Hermitian on real
fields, and entire holomorphic in its complexified edge gauge parameters. -/
structure LocalGaugeFamily (G : MetricGraph V) (LA : LocalAlgebra V ι) (E : Type)
    [Fintype E] [DecidableEq E] (p : ℕ) where
  base : LocalHam LA
  edgeSupp : E → Finset V
  anchor : E → V
  anchor_mem : ∀ e, anchor e ∈ edgeSupp e
  Δ : E → (Fin p → ℂ) → Op ι
  Δ_zero : ∀ e, Δ e 0 = 0
  Δ_holo : ∀ e, ContDiff ℂ ∞ (Δ e)
  Δ_local : ∀ e z, Δ e z ∈ LA.alg (edgeSupp e)
  Δ_herm : ∀ e (x : Fin p → ℝ), (Δ e (ofRealVec x)).IsHermitian

namespace LocalGaugeFamily

variable {G : MetricGraph V} {LA : LocalAlgebra V ι} {p : ℕ}
variable (F : LocalGaugeFamily G LA E p)

/-- Volume-independent microscopic bounds for a local gauged Hamiltonian family. -/
structure UniformBound (R K d deg : ℕ) (J₀ C_vol L_loc : ℝ) : Prop where
  base_bound : F.base.UniformBound G R K J₀
  poly_growth : G.PolyGrowth C_vol d
  edge_diam : ∀ e, G.diam (F.edgeSupp e) ≤ R
  edge_card : ∀ e, (F.edgeSupp e).card ≤ K
  edge_deg : ∀ v, (Finset.univ.filter fun e : E => F.anchor e = v).card ≤ deg
  posL : 0 < L_loc
  Δ_bound : ∀ e (z : Fin p → ℂ) (r : ℝ), 0 ≤ r → r ≤ 1 →
    (∀ j, ‖z j‖ ≤ r) → ‖F.Δ e z‖ ≤ L_loc * r

/-- Full gauged Hamiltonian `H(x) = K₀ + ∑_e Δ_e(x_e)` on `Param E p`. -/
def H (x : Param E p) : Op ι :=
  F.base.HFull + ∑ e : E, F.Δ e (ofRealVec (x e))

/-- Region-truncated gauged Hamiltonian keeping only terms supported in `U`. -/
def HRegion (U : Finset V) (x : Param E p) : Op ι :=
  F.base.HRegion U +
    ∑ e ∈ Finset.univ.filter (fun e : E => F.edgeSupp e ⊆ U), F.Δ e (ofRealVec (x e))

theorem H_herm (x : Param E p) : (F.H x).IsHermitian := by
  unfold H
  refine F.base.HFull_herm.add ?_
  have hsum : ∀ s : Finset E, (∑ e ∈ s, F.Δ e (ofRealVec (x e))).IsHermitian := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Matrix.IsHermitian]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (F.Δ_herm a (x a)).add ih
  exact hsum Finset.univ

theorem HRegion_herm (U : Finset V) (x : Param E p) : (F.HRegion U x).IsHermitian := by
  unfold HRegion
  refine (F.base.HRegion_herm U).add ?_
  have hsum : ∀ s : Finset E, (∑ e ∈ s, F.Δ e (ofRealVec (x e))).IsHermitian := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Matrix.IsHermitian]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (F.Δ_herm a (x a)).add ih
  exact hsum _

theorem ofRealVec_contDiff : ContDiff ℝ ∞ (ofRealVec (n := p)) := by
  refine contDiff_pi.mpr fun j => ?_
  exact Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin p => ℝ) j)

theorem H_smooth : ContDiff ℝ ∞ F.H := by
  unfold H
  refine contDiff_const.add (ContDiff.sum fun e _ => ?_)
  exact ((F.Δ_holo e).restrict_scalars ℝ).comp
    (ofRealVec_contDiff.comp (contDiff_apply ℝ (fun _ : E => Fin p → ℝ) e))

theorem HRegion_smooth (U : Finset V) : ContDiff ℝ ∞ (F.HRegion U) := by
  unfold HRegion
  refine contDiff_const.add (ContDiff.sum fun e _ => ?_)
  exact ((F.Δ_holo e).restrict_scalars ℝ).comp
    (ofRealVec_contDiff.comp (contDiff_apply ℝ (fun _ : E => Fin p → ℝ) e))

theorem HRegion_mem (U : Finset V) (x : Param E p) : F.HRegion U x ∈ LA.alg U := by
  unfold HRegion
  refine (LA.alg U).add_mem (F.base.HRegion_mem U) ((LA.alg U).sum_mem fun e he => ?_)
  exact LA.mono (Finset.mem_filter.mp he).2 (F.Δ_local e _)

/-- QBP kernels extracted directly from `TraceJet.phi F.H` along four fixed axis vectors
`v₁, v₂, v₃, v₄` at the zero gauge field `0 : Param E p`. Note the argument order of
`k₁₃₄` and `k₂₃₄` matches `Hubbard.Ward.Kernels.eval`. -/
def kernels (v₁ v₂ v₃ v₄ : Fin p → ℝ) : Hubbard.Ward.Kernels E (Op ι) where
  x₁ a := Hubbard.Ward.TraceJet.phi F.H (edgeDir a v₁) 0
  x₂ b := Hubbard.Ward.TraceJet.phi F.H (edgeDir b v₂) 0
  x₃ c := Hubbard.Ward.TraceJet.phi F.H (edgeDir c v₃) 0
  x₄ d := Hubbard.Ward.TraceJet.phi F.H (edgeDir d v₄) 0
  k₁₂ a b := Hubbard.Ward.TraceJet.δ (edgeDir b v₂) (Hubbard.Ward.TraceJet.phi F.H (edgeDir a v₁)) 0
  k₁₃ a c := Hubbard.Ward.TraceJet.δ (edgeDir c v₃) (Hubbard.Ward.TraceJet.phi F.H (edgeDir a v₁)) 0
  k₁₄ a d := Hubbard.Ward.TraceJet.δ (edgeDir d v₄) (Hubbard.Ward.TraceJet.phi F.H (edgeDir a v₁)) 0
  k₂₃ b c := Hubbard.Ward.TraceJet.δ (edgeDir c v₃) (Hubbard.Ward.TraceJet.phi F.H (edgeDir b v₂)) 0
  k₂₄ b d := Hubbard.Ward.TraceJet.δ (edgeDir d v₄) (Hubbard.Ward.TraceJet.phi F.H (edgeDir b v₂)) 0
  k₃₄ c d := Hubbard.Ward.TraceJet.δ (edgeDir d v₄) (Hubbard.Ward.TraceJet.phi F.H (edgeDir c v₃)) 0
  k₁₂₃ a b c := Hubbard.Ward.TraceJet.δ (edgeDir c v₃)
    (Hubbard.Ward.TraceJet.δ (edgeDir b v₂) (Hubbard.Ward.TraceJet.phi F.H (edgeDir a v₁))) 0
  k₁₂₄ a b d := Hubbard.Ward.TraceJet.δ (edgeDir d v₄)
    (Hubbard.Ward.TraceJet.δ (edgeDir b v₂) (Hubbard.Ward.TraceJet.phi F.H (edgeDir a v₁))) 0
  k₁₃₄ c d a := Hubbard.Ward.TraceJet.δ (edgeDir d v₄)
    (Hubbard.Ward.TraceJet.δ (edgeDir c v₃) (Hubbard.Ward.TraceJet.phi F.H (edgeDir a v₁))) 0
  k₂₃₄ c d b := Hubbard.Ward.TraceJet.δ (edgeDir d v₄)
    (Hubbard.Ward.TraceJet.δ (edgeDir c v₃) (Hubbard.Ward.TraceJet.phi F.H (edgeDir b v₂))) 0
  k₁₂₃₄ a b c d := Hubbard.Ward.TraceJet.δ (edgeDir d v₄)
    (Hubbard.Ward.TraceJet.δ (edgeDir c v₃)
      (Hubbard.Ward.TraceJet.δ (edgeDir b v₂) (Hubbard.Ward.TraceJet.phi F.H (edgeDir a v₁)))) 0

omit [DecidableEq E] in
theorem delta_herm {f : Param E p → Op ι} (hf : ContDiff ℝ ∞ f)
    (hherm : ∀ x, (f x).IsHermitian) (u x : Param E p) :
    (Hubbard.Ward.TraceJet.δ u f x).IsHermitian := by
  let adjL : Op ι →L[ℝ] Op ι :=
    ({ toFun := fun M : Op ι => Mᴴ
       map_add' := fun _ _ => Matrix.conjTranspose_add _ _
       map_smul' := fun r M => by simp } : Op ι →ₗ[ℝ] Op ι).toContinuousLinearMap
  have hcomp : adjL ∘ f = f := funext fun y => (hherm y).eq
  have hd := adjL.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt
  rw [hcomp] at hd
  have huniq := hd.unique (hf.differentiable (by simp) x).hasFDerivAt
  have happ := congrArg (fun L : Param E p →L[ℝ] Op ι => L u) huniq
  exact happ

theorem phi_herm (u x : Param E p) :
    (Hubbard.Ward.TraceJet.phi F.H u x).IsHermitian := by
  rw [phi_eq_qbpInt F.H_smooth F.H_herm u x]
  exact qbpInt_isHermitian (F.H_herm x) (delta_herm F.H_smooth F.H_herm u x)

/-- Exact `Kernels.Conjugate` when axis 3 = axis 1 and axis 4 = axis 2. -/
theorem kernels_conjugate (v₁ v₂ : Fin p → ℝ) :
    (F.kernels v₁ v₂ v₁ v₂).Conjugate := by
  refine ⟨?_, ?_, ?_⟩
  · funext a
    simp only [kernels, Pi.star_apply, Matrix.star_eq_conjTranspose, (F.phi_herm _ 0).eq]
  · funext b
    simp only [kernels, Pi.star_apply, Matrix.star_eq_conjTranspose, (F.phi_herm _ 0).eq]
  · funext a b
    simp only [kernels, Pi.star_apply, Matrix.star_eq_conjTranspose]
    exact (delta_herm (Hubbard.Ward.TraceJet.smooth_phi F.H_smooth F.H_herm _)
      (F.phi_herm _) _ 0).eq.symm

-- Real-linearity of `TraceJet.δ` in the direction argument.
omit [DecidableEq E] in
theorem delta_sum_dir {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Param E p → Y} (_hf : ContDiff ℝ ∞ f)
    (a : E → ℝ) (dir : E → Param E p) (x : Param E p) :
    Hubbard.Ward.TraceJet.δ (∑ e : E, a e • dir e) f x =
      ∑ e : E, a e • Hubbard.Ward.TraceJet.δ (dir e) f x := by
  simp only [Hubbard.Ward.TraceJet.δ, map_sum, map_smul]

/-- Real-linearity of `TraceJet.phi F.H` in the direction argument. -/
theorem phi_sum_dir (a : E → ℝ) (dir : E → Param E p) (x : Param E p) :
    Hubbard.Ward.TraceJet.phi F.H (∑ e : E, a e • dir e) x =
      ∑ e : E, a e • Hubbard.Ward.TraceJet.phi F.H (dir e) x := by
  unfold Hubbard.Ward.TraceJet.phi
  rw [delta_sum_dir (Hubbard.Ward.TraceJet.smooth_rho F.H_smooth), ← Finset.sum_add_distrib, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← smul_add, map_smul]

-- Real-linearity of `TraceJet.δ u` in a finite sum of smooth functions.
omit [DecidableEq E] in
theorem delta_sum_fun {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (u : Param E p) (f : E → Param E p → Y) (hf : ∀ e, ContDiff ℝ ∞ (f e))
    (x : Param E p) :
    Hubbard.Ward.TraceJet.δ u (fun y => ∑ e : E, f e y) x =
      ∑ e : E, Hubbard.Ward.TraceJet.δ u (f e) x := by
  have hsum : HasFDerivAt (fun y => ∑ e : E, f e y)
      (∑ e : E, fderiv ℝ (f e) x) x :=
    HasFDerivAt.fun_sum fun e _ => (hf e).differentiable (by simp) x |>.hasFDerivAt
  rw [Hubbard.Ward.TraceJet.δ, hsum.fderiv]
  exact map_sum (ContinuousLinearMap.apply ℝ Y u) (fun e => fderiv ℝ (f e) x) Finset.univ

omit [DecidableEq E] in
theorem delta_smul_fun {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (u : Param E p) (c : ℝ) {f : Param E p → Y} (_hf : ContDiff ℝ ∞ f)
    (x : Param E p) :
    Hubbard.Ward.TraceJet.δ u (fun y => c • f y) x =
      c • Hubbard.Ward.TraceJet.δ u f x := by
  change Hubbard.Ward.TraceJet.δ u (c • f) x = c • Hubbard.Ward.TraceJet.δ u f x
  rw [Hubbard.Ward.TraceJet.delta_scale]
  rfl

/-- Exact bridge from `Kernels.eval` on real fields to `TraceJet.taps F.H`, accounting
explicitly for the argument ordering of `k₁₃₄` and `k₂₃₄`. -/
theorem eval_eq_taps (v₁ v₂ v₃ v₄ : Fin p → ℝ) (a b c d : E → ℝ) :
    (F.kernels v₁ v₂ v₃ v₄).eval (fun e => (a e : ℂ)) (fun e => (b e : ℂ))
        (fun e => (c e : ℂ)) (fun e => (d e : ℂ)) =
      Hubbard.Ward.TraceJet.taps F.H (linField v₁ a) (linField v₂ b)
        (linField v₃ c) (linField v₄ d) 0 := by
  have hsm : ∀ (r : ℝ) (M : Op ι), (r : ℂ) • M = r • M := fun r M => Complex.coe_smul r M
  have hsmul_cd : ∀ {g : Param E p → Op ι} (r : ℝ), ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ (fun y => r • g y) :=
    fun r hg => (LinearMap.lsmul ℝ (Op ι) r).toContinuousLinearMap.contDiff.comp hg
  have hsum_cd : ∀ (g : E → Param E p → Op ι), (∀ e, ContDiff ℝ ∞ (g e)) →
      ContDiff ℝ ∞ (fun y => ∑ e : E, g e y) := fun g hg => ContDiff.sum fun e _ => hg e
  have hφ : ∀ (v : Fin p → ℝ) (e : E),
      ContDiff ℝ ∞ (Hubbard.Ward.TraceJet.phi F.H (edgeDir e v)) :=
    fun v e => Hubbard.Ward.TraceJet.smooth_phi F.H_smooth F.H_herm _
  have hφ_lin : ∀ (v : Fin p → ℝ) (f : E → ℝ),
      Hubbard.Ward.TraceJet.phi F.H (linField v f) =
        fun x => ∑ e : E, f e • Hubbard.Ward.TraceJet.phi F.H (edgeDir e v) x :=
    fun v f => funext fun x => F.phi_sum_dir f (fun e => edgeDir e v) x
  have hW1 : ∀ (v : Fin p → ℝ) (f : E → ℝ) (x : Param E p),
      Hubbard.Ward.W (fun e => (f e : ℂ)) (fun e => Hubbard.Ward.TraceJet.phi F.H (edgeDir e v) x) =
        Hubbard.Ward.TraceJet.phi F.H (linField v f) x := by
    intro v f x
    simp only [Hubbard.Ward.W, hsm, hφ_lin]
  have hW2 : ∀ (v w : Fin p → ℝ) (f g : E → ℝ) (x : Param E p),
      Hubbard.Ward.W2 (fun e => (f e : ℂ)) (fun e => (g e : ℂ))
        (fun e₁ e₂ => Hubbard.Ward.TraceJet.δ (edgeDir e₂ w)
          (Hubbard.Ward.TraceJet.phi F.H (edgeDir e₁ v)) x) =
        Hubbard.Ward.TraceJet.δ (linField w g) (Hubbard.Ward.TraceJet.phi F.H (linField v f)) x := by
    intro v w f g x
    rw [hφ_lin v f, delta_sum_fun _ _ (fun e => hsmul_cd (f e) (hφ v e))]
    simp only [Hubbard.Ward.W2, Hubbard.Ward.W, hsm]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [delta_smul_fun _ _ (hφ v e₁), linField, delta_sum_dir (hφ v e₁)]
  have hW3 : ∀ (v w u : Fin p → ℝ) (f g k : E → ℝ) (x : Param E p),
      Hubbard.Ward.W3 (fun e => (f e : ℂ)) (fun e => (g e : ℂ)) (fun e => (k e : ℂ))
        (fun e₁ e₂ e₃ => Hubbard.Ward.TraceJet.δ (edgeDir e₃ u)
          (Hubbard.Ward.TraceJet.δ (edgeDir e₂ w)
            (Hubbard.Ward.TraceJet.phi F.H (edgeDir e₁ v))) x) =
        Hubbard.Ward.TraceJet.δ (linField u k)
          (Hubbard.Ward.TraceJet.δ (linField w g)
            (Hubbard.Ward.TraceJet.phi F.H (linField v f))) x := by
    intro v w u f g k x
    have heq2 : Hubbard.Ward.TraceJet.δ (linField w g) (Hubbard.Ward.TraceJet.phi F.H (linField v f)) =
        fun y => ∑ e₁ : E, f e₁ • ∑ e₂ : E, g e₂ •
          Hubbard.Ward.TraceJet.δ (edgeDir e₂ w) (Hubbard.Ward.TraceJet.phi F.H (edgeDir e₁ v)) y := by
      funext y
      rw [← hW2 v w f g y]
      simp only [Hubbard.Ward.W2, Hubbard.Ward.W, hsm]
    have hinner2 : ∀ e₁, ContDiff ℝ ∞ (fun y => ∑ e₂ : E, g e₂ •
        Hubbard.Ward.TraceJet.δ (edgeDir e₂ w) (Hubbard.Ward.TraceJet.phi F.H (edgeDir e₁ v)) y) :=
      fun e₁ => hsum_cd _ fun e₂ => hsmul_cd (g e₂) (Hubbard.Ward.TraceJet.smooth (hφ v e₁) _)
    rw [heq2, delta_sum_fun _ _ (fun e₁ => hsmul_cd (f e₁) (hinner2 e₁))]
    simp only [Hubbard.Ward.W3, Hubbard.Ward.W2, Hubbard.Ward.W, hsm]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [delta_smul_fun _ _ (hinner2 e₁),
      delta_sum_fun _ _ (fun e₂ => hsmul_cd (g e₂) (Hubbard.Ward.TraceJet.smooth (hφ v e₁) _))]
    congr 1
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    rw [delta_smul_fun _ _ (Hubbard.Ward.TraceJet.smooth (hφ v e₁) _), linField,
      delta_sum_dir (Hubbard.Ward.TraceJet.smooth (hφ v e₁) _)]
  have hW3_swap : ∀ (v w u : Fin p → ℝ) (f g k : E → ℝ) (x : Param E p),
      Hubbard.Ward.W3 (fun e => (g e : ℂ)) (fun e => (k e : ℂ)) (fun e => (f e : ℂ))
        (fun e₂ e₃ e₁ => Hubbard.Ward.TraceJet.δ (edgeDir e₃ u)
          (Hubbard.Ward.TraceJet.δ (edgeDir e₂ w)
            (Hubbard.Ward.TraceJet.phi F.H (edgeDir e₁ v))) x) =
        Hubbard.Ward.TraceJet.δ (linField u k)
          (Hubbard.Ward.TraceJet.δ (linField w g)
            (Hubbard.Ward.TraceJet.phi F.H (linField v f))) x := by
    intro v w u f g k x
    rw [← hW3 v w u f g k x]
    symm
    simp only [Hubbard.Ward.W3, Hubbard.Ward.W2, Hubbard.Ward.W, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₃ _ => Finset.sum_congr rfl fun e₁ _ => ?_
    simp only [smul_smul]
    congr 1; ring
  have hW4 : Hubbard.Ward.W4 (fun e => (a e : ℂ)) (fun e => (b e : ℂ))
        (fun e => (c e : ℂ)) (fun e => (d e : ℂ))
        (fun e₁ e₂ e₃ e₄ => Hubbard.Ward.TraceJet.δ (edgeDir e₄ v₄)
          (Hubbard.Ward.TraceJet.δ (edgeDir e₃ v₃)
            (Hubbard.Ward.TraceJet.δ (edgeDir e₂ v₂)
              (Hubbard.Ward.TraceJet.phi F.H (edgeDir e₁ v₁)))) 0) =
      Hubbard.Ward.TraceJet.δ (linField v₄ d)
        (Hubbard.Ward.TraceJet.δ (linField v₃ c)
          (Hubbard.Ward.TraceJet.δ (linField v₂ b)
            (Hubbard.Ward.TraceJet.phi F.H (linField v₁ a)))) 0 := by
    have heq3 : Hubbard.Ward.TraceJet.δ (linField v₃ c)
        (Hubbard.Ward.TraceJet.δ (linField v₂ b) (Hubbard.Ward.TraceJet.phi F.H (linField v₁ a))) =
        fun y => ∑ e₁ : E, a e₁ • ∑ e₂ : E, b e₂ • ∑ e₃ : E, c e₃ •
          Hubbard.Ward.TraceJet.δ (edgeDir e₃ v₃)
            (Hubbard.Ward.TraceJet.δ (edgeDir e₂ v₂)
              (Hubbard.Ward.TraceJet.phi F.H (edgeDir e₁ v₁))) y := by
      funext y
      rw [← hW3 v₁ v₂ v₃ a b c y]
      simp only [Hubbard.Ward.W3, Hubbard.Ward.W2, Hubbard.Ward.W, hsm]
    have hinner3 : ∀ e₁ e₂, ContDiff ℝ ∞ (fun y => ∑ e₃ : E, c e₃ •
        Hubbard.Ward.TraceJet.δ (edgeDir e₃ v₃)
          (Hubbard.Ward.TraceJet.δ (edgeDir e₂ v₂)
            (Hubbard.Ward.TraceJet.phi F.H (edgeDir e₁ v₁))) y) :=
      fun e₁ e₂ => hsum_cd _ fun e₃ => hsmul_cd (c e₃)
        (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth (hφ v₁ e₁) _) _)
    have hinner2 : ∀ e₁, ContDiff ℝ ∞ (fun y => ∑ e₂ : E, b e₂ • ∑ e₃ : E, c e₃ •
        Hubbard.Ward.TraceJet.δ (edgeDir e₃ v₃)
          (Hubbard.Ward.TraceJet.δ (edgeDir e₂ v₂)
            (Hubbard.Ward.TraceJet.phi F.H (edgeDir e₁ v₁))) y) :=
      fun e₁ => hsum_cd _ fun e₂ => hsmul_cd (b e₂) (hinner3 e₁ e₂)
    rw [heq3, delta_sum_fun _ _ (fun e₁ => hsmul_cd (a e₁) (hinner2 e₁))]
    simp only [Hubbard.Ward.W4, Hubbard.Ward.W3, Hubbard.Ward.W2, Hubbard.Ward.W, hsm]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [delta_smul_fun _ _ (hinner2 e₁),
      delta_sum_fun _ _ (fun e₂ => hsmul_cd (b e₂) (hinner3 e₁ e₂))]
    congr 1
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    rw [delta_smul_fun _ _ (hinner3 e₁ e₂),
      delta_sum_fun _ _ (fun e₃ => hsmul_cd (c e₃)
        (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth (hφ v₁ e₁) _) _))]
    congr 1
    refine Finset.sum_congr rfl fun e₃ _ => ?_
    rw [delta_smul_fun _ _ (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth (hφ v₁ e₁) _) _),
      linField, delta_sum_dir (Hubbard.Ward.TraceJet.smooth (Hubbard.Ward.TraceJet.smooth (hφ v₁ e₁) _) _)]
  simp only [Hubbard.Ward.Kernels.eval, Hubbard.Ward.TraceJet.taps,
    Hubbard.Ward.TraceJet.samples, kernels, hW1, hW2, hW3, hW3_swap, hW4]

end LocalGaugeFamily
end GaugeFamily

#print axioms QuasiLocal.cmt
#print axioms LocalGaugeFamily.kernels_conjugate
#print axioms LocalGaugeFamily.eval_eq_taps

end Hubbard.Ward.Locality
