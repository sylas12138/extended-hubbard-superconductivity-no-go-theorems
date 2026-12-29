module

public import NoGo.WeakJoinBound
public import Mathlib.Analysis.Analytic.IteratedFDeriv

@[expose] public section

/-!
# Uniform `ε`-independent `k ≤ 4` source-derivative bounds, exact local support,
# disjoint-anchor commutation, and augmented-torus Schur weights (§3 Eq. (6))

This module completes the microscopic §3 source-derivative side of PR #108:
1. Exact identification of iterated directional derivatives `derivsList vs f x`
   with `iteratedFDeriv ℝ vs.length f x` and a general noncommutative Leibniz rule
   for `fun x => g x * h x` plus the universal exponential bound
   `‖derivsList vs (fun x => exp (A x)) 0‖ ≤ (vs.map (fun v => ‖A v‖)).prod`.
2. Exact Eq. (6) of PR #108 §3: for EVERY order `1 ≤ k ≤ 4` and EVERY mixed
   `(ax, ay)` coordinate tuple `ls : List (Bool × Label L)`:
   - Exact local anchor vanishing whenever labels lie on different base cells,
     different edge directions, or mix a site label with a nearest-neighbor link;
   - Uniform `ε`- and `L`-independent operator norm bound
     `‖∂^k K_src(0)[ls]‖ ≤ 20 * β * J` and `‖∂^k K_diag(0)[ls]‖ ≤ 20 * β * J`
     whenever `0 ≤ γ ≤ 1`, `|t| ≤ J`, `|t'| ≤ J γ^4`, `|μ| ≤ J γ^4`;
   - Exact even-CAR commutation `Cmt (∂^{k₁} K_diag(0)[ls₁]) (∂^{k₂} K_diag(0)[ls₂]) = 0`
     whenever the anchor cell supports `anchorSupport` of their anchors are disjoint.
3. Self-contained volume-uniform 2D augmented-torus `Schur` bound for exponential
   weights on `Label L = Cell L × Option Dir` with constant
   `5 * C₀ * (2 / (1 - exp (-(c / 2))))^2`, independent of `L` and `γ`, yielding
   `microscopic_finite_charge_expWeight` and `microscopic_charge_eps_expWeight`.
-/

noncomputable section
namespace Hubbard.Ward.Weak

open Matrix Finset Filter Topology NormedSpace Spectral TraceJet Geometry Bridge Torus
open scoped ContDiff Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 500000

section IteratedDelta

/-- Iterated directional derivative along a list of directions `vs`, matching
`TraceJet.δ v₁ (δ v₂ ... f) x`. -/
def derivsList {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : List E → (E → F) → E → F
  | [], f, x => f x
  | v :: vs, f, x => δ v (derivsList vs f) x

theorem derivsList_nil {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) :
    derivsList [] f x = f x := rfl

theorem derivsList_cons {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (v : E) (vs : List E) (f : E → F) (x : E) :
    derivsList (v :: vs) f x = δ v (derivsList vs f) x := rfl

theorem derivsList_smooth {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ ∞ f) (vs : List E) :
    ContDiff ℝ ∞ (derivsList vs f) := by
  induction vs with
  | nil => exact hf
  | cons v vs ih =>
    change ContDiff ℝ ∞ (fun x => fderiv ℝ (derivsList vs f) x v)
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

theorem derivsList_eq_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ ∞ f) (vs : List E) (x : E) :
    derivsList vs f x = iteratedFDeriv ℝ vs.length f x (fun i => vs[i]) := by
  induction vs generalizing x with
  | nil =>
    simp [derivsList, iteratedFDeriv_zero_apply]
  | cons v vs ih =>
    have hfun : derivsList vs f = fun y => iteratedFDeriv ℝ vs.length f y (fun i => vs[i]) :=
      funext ih
    rw [derivsList_cons, hfun, δ]
    have hcd : ContDiff ℝ (1 : ℕ∞) (iteratedFDeriv ℝ vs.length f) :=
      hf.iteratedFDeriv_right (by simp)
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ vs.length f) x :=
      hcd.differentiable (by simp) x
    let evalCLM : ContinuousMultilinearMap ℝ (fun _ : Fin vs.length => E) F →L[ℝ] F :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin vs.length => E) F (fun i => vs[i])
    have hcomp : HasFDerivAt (fun y => evalCLM (iteratedFDeriv ℝ vs.length f y))
        (evalCLM.comp (fderiv ℝ (iteratedFDeriv ℝ vs.length f) x)) x :=
      evalCLM.hasFDerivAt.comp x hdiff.hasFDerivAt
    rw [show (fun y => iteratedFDeriv ℝ vs.length f y (fun i => vs[i])) =
        fun y => evalCLM (iteratedFDeriv ℝ vs.length f y) from rfl]
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, evalCLM, ContinuousMultilinearMap.apply_apply]
    have hstep := iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := f) (x := x)
      (n := vs.length) (fun i : Fin (v :: vs).length => (v :: vs)[i])
    have h0 : (v :: vs)[(0 : Fin (v :: vs).length)] = v := rfl
    have htail : Fin.tail (fun i : Fin (v :: vs).length => (v :: vs)[i]) =
        fun i : Fin vs.length => vs[i] := by
      funext i; rfl
    rw [h0, htail] at hstep
    exact hstep.symm

theorem derivsList_const_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : F) {vs : List E} (hne : vs ≠ []) (x : E) :
    derivsList vs (fun _ => c) x = 0 := by
  cases vs with
  | nil => exact absurd rfl hne
  | cons v vs =>
    clear hne
    induction vs generalizing v x with
    | nil =>
      simp [derivsList, δ]
    | cons w ws ih =>
      have hfun : derivsList (w :: ws) (fun _ => c) = fun _ => (0 : F) :=
        funext fun y => ih y w
      rw [derivsList_cons, hfun]
      simp [δ]

theorem derivsList_clm_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (φ : F →L[ℝ] G) {f : E → F} (hf : ContDiff ℝ ∞ f) (vs : List E) (x : E) :
    derivsList vs (fun y => φ (f y)) x = φ (derivsList vs f x) := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    have hfun : derivsList vs (fun y => φ (f y)) = fun y => φ (derivsList vs f y) := funext ih
    rw [derivsList_cons, derivsList_cons, hfun, δ, δ]
    have hdiff : DifferentiableAt ℝ (derivsList vs f) x :=
      (derivsList_smooth hf vs).differentiable (by simp) x
    have hcomp : HasFDerivAt (fun y => φ (derivsList vs f y))
        (φ.comp (fderiv ℝ (derivsList vs f) x)) x :=
      φ.hasFDerivAt.comp x hdiff.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]

theorem derivsList_add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (vs : List E) (x : E) :
    derivsList vs (fun y => f y + g y) x = derivsList vs f x + derivsList vs g x := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    have hfun : derivsList vs (fun y => f y + g y) =
        fun y => derivsList vs f y + derivsList vs g y := funext ih
    rw [derivsList_cons, derivsList_cons, derivsList_cons, hfun, δ, δ, δ]
    have hdf : DifferentiableAt ℝ (derivsList vs f) x :=
      (derivsList_smooth hf vs).differentiable (by simp) x
    have hdg : DifferentiableAt ℝ (derivsList vs g) x :=
      (derivsList_smooth hg vs).differentiable (by simp) x
    have hadd : HasFDerivAt (fun y => derivsList vs f y + derivsList vs g y)
        (fderiv ℝ (derivsList vs f) x + fderiv ℝ (derivsList vs g) x) x :=
      hdf.hasFDerivAt.add hdg.hasFDerivAt
    rw [hadd.fderiv]
    rfl

theorem derivsList_sum {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) {f : ι → E → F} (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (vs : List E) (x : E) :
    derivsList vs (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, derivsList vs (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    cases vs with
    | nil => rfl
    | cons v vs => exact derivsList_const_eq_zero 0 (List.cons_ne_nil v vs) x
  | insert a s ha ih =>
    simp only [sum_insert ha]
    have hfa : ContDiff ℝ ∞ (f a) := hf a (mem_insert_self a s)
    have hfs : ContDiff ℝ ∞ (fun y => ∑ i ∈ s, f i y) :=
      ContDiff.sum fun i hi => hf i (mem_insert_of_mem hi)
    rw [derivsList_add hfa hfs vs x, ih (fun i hi => hf i (mem_insert_of_mem hi))]

theorem derivsList_list_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (fs : List (E → F)) (hfs : ∀ f ∈ fs, ContDiff ℝ ∞ f) (v : E) (x : E) :
    δ v (fun y => (fs.map (fun f => f y)).sum) x = (fs.map (fun f => δ v f x)).sum := by
  induction fs with
  | nil =>
    simp [δ]
  | cons f fs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hf : ContDiff ℝ ∞ f := hfs f (List.mem_cons_self ..)
    have hrest : ∀ g ∈ fs, ContDiff ℝ ∞ g := fun g hg => hfs g (List.mem_cons_of_mem _ hg)
    have hsum : ContDiff ℝ ∞ (fun y => (fs.map (fun g => g y)).sum) := by
      clear ih hf hfs
      induction fs with
      | nil => simpa using (contDiff_const (c := (0 : F)))
      | cons g gs ihg =>
        simp only [List.map_cons, List.sum_cons]
        exact (hrest g (List.mem_cons_self ..)).add
          (ihg fun k hk => hrest k (List.mem_cons_of_mem _ hk))
    have hdf : DifferentiableAt ℝ f x := hf.differentiable (by simp) x
    have hds : DifferentiableAt ℝ (fun y => (fs.map (fun g => g y)).sum) x :=
      hsum.differentiable (by simp) x
    have hadd : HasFDerivAt (fun y => f y + (fs.map (fun g => g y)).sum)
        (fderiv ℝ f x + fderiv ℝ (fun y => (fs.map (fun g => g y)).sum) x) x :=
      hdf.hasFDerivAt.add hds.hasFDerivAt
    rw [δ, hadd.fderiv]
    change fderiv ℝ f x v + fderiv ℝ (fun y => (fs.map (fun g => g y)).sum) x v = _
    rw [← δ, ← δ, ih hrest]

/-- All ordered 2-partitions `(l₁, l₂)` of a list `vs` for the noncommutative Leibniz rule. -/
def listSplits {E : Type*} : List E → List (List E × List E)
  | [] => [([], [])]
  | v :: vs =>
    (listSplits vs).map (fun p => (v :: p.1, p.2)) ++
    (listSplits vs).map (fun p => (p.1, v :: p.2))

theorem derivsList_mul {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing B] [NormedAlgebra ℝ B]
    {g h : E → B} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (vs : List E) (x : E) :
    derivsList vs (fun y => g y * h y) x =
      ((listSplits vs).map fun p => derivsList p.1 g x * derivsList p.2 h x).sum := by
  induction vs generalizing x with
  | nil => simp [derivsList, listSplits]
  | cons v vs ih =>
    have hfun : derivsList vs (fun y => g y * h y) =
        fun y => ((listSplits vs).map fun p => derivsList p.1 g y * derivsList p.2 h y).sum :=
      funext ih
    rw [derivsList_cons, hfun]
    have hterm_smooth : ∀ p ∈ listSplits vs,
        ContDiff ℝ ∞ (fun y => derivsList p.1 g y * derivsList p.2 h y) :=
      fun p _ => (derivsList_smooth hg p.1).mul (derivsList_smooth hh p.2)
    have hmap : (fun y => ((listSplits vs).map fun p => derivsList p.1 g y * derivsList p.2 h y).sum) =
        fun y => (((listSplits vs).map fun p =>
          fun z => derivsList p.1 g z * derivsList p.2 h z).map (fun f => f y)).sum := by
      funext y; rw [List.map_map]; rfl
    rw [hmap, derivsList_list_sum]
    · rw [List.map_map]
      simp only [listSplits, List.map_append, List.sum_append, List.map_map]
      have hprod (p : List E × List E) :
          δ v (fun z => derivsList p.1 g z * derivsList p.2 h z) x =
            derivsList (v :: p.1) g x * derivsList p.2 h x +
            derivsList p.1 g x * derivsList (v :: p.2) h x := by
        have hdg := (derivsList_smooth hg p.1).differentiable (by simp) x
        have hdh := (derivsList_smooth hh p.2).differentiable (by simp) x
        let M : B →L[ℝ] B →L[ℝ] B := ContinuousLinearMap.mul ℝ B
        have hmul : HasFDerivAt (fun z => (M (derivsList p.1 g z)) (derivsList p.2 h z)) _ x :=
          (M.hasFDerivAt.comp x hdg.hasFDerivAt).clm_apply hdh.hasFDerivAt
        change fderiv ℝ (fun z => (M (derivsList p.1 g z)) (derivsList p.2 h z)) x v = _
        rw [hmul.fderiv]
        change (M (derivsList p.1 g x)) (fderiv ℝ (derivsList p.2 h) x v) +
            (M (fderiv ℝ (derivsList p.1 g) x v)) (derivsList p.2 h x) = _
        simp only [M, ContinuousLinearMap.mul_apply', derivsList_cons, δ]
        abel
      have hsplit_sum (l : List (List E × List E)) (f₁ f₂ : List E × List E → B) :
          (l.map (fun a => f₁ a + f₂ a)).sum = (l.map f₁).sum + (l.map f₂).sum := by
        induction l with
        | nil => simp
        | cons a l ihl => simp only [List.map_cons, List.sum_cons, ihl]; abel
      simpa only [Function.comp_def, hprod] using
        hsplit_sum (listSplits vs)
          (fun p => derivsList (v :: p.1) g x * derivsList p.2 h x)
          (fun p => derivsList p.1 g x * derivsList (v :: p.2) h x)
    · intro f hf
      rcases List.mem_map.mp hf with ⟨p, hp, rfl⟩
      exact hterm_smooth p hp

theorem listSplits_prod_sum {E : Type*} (a b : E → ℝ) (vs : List E) :
    ((listSplits vs).map fun p => (p.1.map a).prod * (p.2.map b).prod).sum =
      (vs.map fun v => a v + b v).prod := by
  induction vs with
  | nil => simp [listSplits]
  | cons v vs ih =>
    simp only [listSplits, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, List.map_cons, List.prod_cons]
    have h1 : ((listSplits vs).map fun p => a v * (p.1.map a).prod * (p.2.map b).prod).sum =
        a v * ((listSplits vs).map fun p => (p.1.map a).prod * (p.2.map b).prod).sum := by
      rw [← List.sum_map_mul_left]
      congr 1; apply List.map_congr_left; intro p _; ring
    have h2 : ((listSplits vs).map fun p => (p.1.map a).prod * (b v * (p.2.map b).prod)).sum =
        b v * ((listSplits vs).map fun p => (p.1.map a).prod * (p.2.map b).prod).sum := by
      rw [← List.sum_map_mul_left]
      congr 1; apply List.map_congr_left; intro p _; ring
    rw [h1, h2, ih]
    ring

theorem norm_list_sum_le {F : Type*} [SeminormedAddCommGroup F] (l : List F) :
    ‖l.sum‖ ≤ (l.map norm).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (norm_add_le a l.sum).trans (add_le_add le_rfl ih)

theorem norm_derivsList_mul_le {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing B] [NormedAlgebra ℝ B]
    {g h : E → B} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    {a b : E → ℝ} {x : E}
    (hga : ∀ l : List E, ‖derivsList l g x‖ ≤ (l.map a).prod)
    (hhb : ∀ l : List E, ‖derivsList l h x‖ ≤ (l.map b).prod)
    (vs : List E) :
    ‖derivsList vs (fun y => g y * h y) x‖ ≤ (vs.map fun v => a v + b v).prod := by
  rw [derivsList_mul hg hh vs x, ← listSplits_prod_sum a b vs]
  apply (norm_list_sum_le _).trans
  rw [List.map_map]
  have hle : ∀ (l : List (List E × List E)),
      (l.map fun p => ‖derivsList p.1 g x * derivsList p.2 h x‖).sum ≤
      (l.map fun p => (p.1.map a).prod * (p.2.map b).prod).sum := by
    intro l
    induction l with
    | nil => simp
    | cons p l ihl =>
      simp only [List.map_cons, List.sum_cons]
      have hp : ‖derivsList p.1 g x * derivsList p.2 h x‖ ≤
          (p.1.map a).prod * (p.2.map b).prod :=
        (norm_mul_le _ _).trans (mul_le_mul (hga p.1) (hhb p.2) (norm_nonneg _)
          ((norm_nonneg _).trans (hga p.1)))
      exact add_le_add hp ihl
  exact hle (listSplits vs)

private theorem norm_list_prod_M2_le (l : List M₂) : ‖l.prod‖ ≤ (l.map norm).prod := by
  induction l with
  | nil =>
    simp only [List.prod_nil, List.map_nil]
    have h := CStarRing.norm_star_mul_self (x := (1 : M₂))
    rw [star_one, one_mul] at h
    nlinarith [norm_nonneg (1 : M₂)]
  | cons a l ih =>
    simp only [List.prod_cons, List.map_cons]
    exact (norm_mul_le a l.prod).trans
      (mul_le_mul_of_nonneg_left ih (norm_nonneg a))

/-- Exact universal norm bound on `iteratedFDeriv ℝ n exp 0` in `M₂`:
`‖D^n exp(0)[w₁, ..., w_n]‖ ≤ ∏ i, ‖w_i‖`. -/
theorem norm_iteratedFDeriv_exp_zero (n : ℕ) (w : Fin n → M₂) :
    ‖iteratedFDeriv ℝ n (NormedSpace.exp (𝔸 := M₂)) 0 w‖ ≤ ∏ i : Fin n, ‖w i‖ := by
  have hps : HasFPowerSeriesAt (NormedSpace.exp (𝔸 := M₂)) (expSeries ℝ M₂) 0 :=
    NormedSpace.exp_hasFPowerSeriesAt_zero
  rcases hps with ⟨r, hr⟩
  rw [hr.iteratedFDeriv_eq_sum_of_completeSpace w]
  apply (norm_sum_le _ _).trans
  have hterm (σ : Equiv.Perm (Fin n)) :
      ‖expSeries ℝ M₂ n (fun i => w (σ i))‖ ≤ (n.factorial : ℝ)⁻¹ * ∏ i : Fin n, ‖w i‖ := by
    have hinv_nn : (0 : ℝ) ≤ (n.factorial : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n.factorial)
    simp only [expSeries, ContinuousMultilinearMap.smul_apply, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hinv_nn, ContinuousMultilinearMap.mkPiAlgebraFin_apply]
    refine mul_le_mul_of_nonneg_left ?_ hinv_nn
    have hprod : ‖(List.ofFn (fun i : Fin n => w (σ i))).prod‖ ≤
        ∏ i : Fin n, ‖w (σ i)‖ := by
      refine (norm_list_prod_M2_le _).trans_eq ?_
      rw [List.map_ofFn, List.prod_ofFn]
      rfl
    have hperm : ∏ i : Fin n, ‖w (σ i)‖ = ∏ i : Fin n, ‖w i‖ :=
      Fintype.prod_equiv σ _ _ fun _ => rfl
    exact hprod.trans_eq hperm
  calc
    ∑ σ : Equiv.Perm (Fin n), ‖expSeries ℝ M₂ n (fun i => w (σ i))‖
        ≤ ∑ _σ : Equiv.Perm (Fin n), (n.factorial : ℝ)⁻¹ * ∏ i : Fin n, ‖w i‖ :=
        sum_le_sum fun σ _ => hterm σ
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ((n.factorial : ℝ)⁻¹ * ∏ i : Fin n, ‖w i‖) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
    _ = ∏ i : Fin n, ‖w i‖ := by
        rw [Fintype.card_perm, Fintype.card_fin]
        have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp

/-- Universal norm bound on `derivsList vs (fun x => exp (A x)) 0` for any continuous
linear map `A : E →L[ℝ] M₂`. -/
theorem norm_derivsList_exp_clm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] M₂) (vs : List E) :
    ‖derivsList vs (fun x => NormedSpace.exp (A x)) 0‖ ≤ (vs.map fun v => ‖A v‖).prod := by
  have hexpSmooth : ContDiff ℝ ∞ (NormedSpace.exp (𝔸 := M₂)) := by
    rw [contDiff_iff_contDiffAt]
    intro M
    exact (exp_analytic M).contDiffAt
  have hcompSmooth : ContDiff ℝ ∞ (fun x => NormedSpace.exp (A x)) :=
    hexpSmooth.comp A.contDiff
  rw [derivsList_eq_iteratedFDeriv hcompSmooth vs 0]
  change ‖iteratedFDeriv ℝ vs.length ((NormedSpace.exp (𝔸 := M₂)) ∘ A) 0 (fun i => vs[i])‖ ≤ _
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right A hexpSmooth 0 (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
  refine (norm_iteratedFDeriv_exp_zero vs.length (fun i => A vs[i])).trans_eq ?_
  rw [← List.prod_ofFn]
  congr 1
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.ofFn_succ, List.map_cons]
    congr 1

/-- Universal norm bound on `derivsList vs (fun x => exp (A x) * exp (B x)) 0` for any
two continuous linear maps `A, B : E →L[ℝ] M₂`. -/
theorem norm_derivsList_exp_mul_exp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] M₂) (vs : List E) :
    ‖derivsList vs (fun x => NormedSpace.exp (A x) * NormedSpace.exp (B x)) 0‖ ≤
      (vs.map fun v => ‖A v‖ + ‖B v‖).prod := by
  have hexpSmooth : ContDiff ℝ ∞ (NormedSpace.exp (𝔸 := M₂)) := by
    rw [contDiff_iff_contDiffAt]
    intro M
    exact (exp_analytic M).contDiffAt
  exact norm_derivsList_mul_le (hexpSmooth.comp A.contDiff) (hexpSmooth.comp B.contDiff)
    (norm_derivsList_exp_clm_le A) (norm_derivsList_exp_clm_le B) vs

end IteratedDelta

#print axioms norm_iteratedFDeriv_exp_zero
#print axioms norm_derivsList_exp_clm_le
end Hubbard.Ward.Weak
