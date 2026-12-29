module

public import NoGo.WeakJoinLocalJets
public import NoGo.WeakPhysicalLocalAlgebra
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

section DisjointSupportCommutation

variable {L : ℕ} [NeZero L]

/-- Two even-CAR Nambu site bilinears supported on disjoint site pairs commute exactly. -/
theorem commute_siteBilin_of_disjoint {x₁ y₁ x₂ y₂ : Cell L}
    (h11 : x₁ ≠ x₂) (h12 : x₁ ≠ y₂) (h21 : y₁ ≠ x₂) (h22 : y₁ ≠ y₂) (M₁ M₂ : M₂) :
    Commute (siteBilin (L := L) x₁ y₁ M₁) (siteBilin (L := L) x₂ y₂ M₂) := by
  have hc := nambu_car (L := L)
  have hpair (r₁ s₁ r₂ s₂ : Fin 2) :
      Commute ((nambu (L := L) (x₁, r₁))ᴴ * nambu (L := L) (y₁, s₁))
        ((nambu (L := L) (x₂, r₂))ᴴ * nambu (L := L) (y₂, s₂)) := by
    let A := (nambu (L := L) (x₁, r₁))ᴴ
    let B := nambu (L := L) (y₁, s₁)
    let C := (nambu (L := L) (x₂, r₂))ᴴ
    let D := nambu (L := L) (y₂, s₂)
    have hAC : A * C = -(C * A) := by
      have h := hc.dag_dag (x₁, r₁) (x₂, r₂)
      exact eq_neg_of_add_eq_zero_left h
    have hAD : A * D = -(D * A) := by
      have h := hc.dag_a (x₁, r₁) (y₂, s₂)
      have hne : (x₁, r₁) ≠ (y₂, s₂) := fun heq => h12 (congrArg Prod.fst heq)
      simp only [hne, ite_false] at h
      exact eq_neg_of_add_eq_zero_left h
    have hBC : B * C = -(C * B) := by
      have h := hc.adag (y₁, s₁) (x₂, r₂)
      have hne : (y₁, s₁) ≠ (x₂, r₂) := fun heq => h21 (congrArg Prod.fst heq)
      simp only [hne, ite_false] at h
      exact eq_neg_of_add_eq_zero_left h
    have hBD : B * D = -(D * B) := by
      have h := hc.aa (y₁, s₁) (y₂, s₂)
      exact eq_neg_of_add_eq_zero_left h
    change A * B * (C * D) = C * D * (A * B)
    calc
      A * B * (C * D) = A * (B * C) * D := by simp only [Matrix.mul_assoc]
      _ = -(A * C * (B * D)) := by rw [hBC]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(C * (A * D) * B) := by
          rw [hAC, hBD]
          simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = C * D * (A * B) := by
          rw [hAD]
          simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  unfold siteBilin
  refine Commute.sum_left _ _ _ fun r₁ _ => Commute.sum_left _ _ _ fun s₁ _ =>
    Commute.sum_right _ _ _ fun r₂ _ => Commute.sum_right _ _ _ fun s₂ _ => ?_
  exact ((hpair r₁ s₁ r₂ s₂).smul_left _).smul_right _

theorem commute_edgeLift_edgeLift {x₁ y₁ x₂ y₂ : Cell L}
    (h11 : x₁ ≠ x₂) (h12 : x₁ ≠ y₂) (h21 : y₁ ≠ x₂) (h22 : y₁ ≠ y₂)
    (c₁ c₂ : ℂ) (P₁ P₂ M₁ M₂ : M₂) :
    Commute (edgeLiftCLM (L := L) x₁ y₁ c₁ P₁ M₁) (edgeLiftCLM (L := L) x₂ y₂ c₂ P₂ M₂) := by
  change Commute
    (siteBilin x₁ y₁ (c₁ • (P₁ * M₁)) + (siteBilin x₁ y₁ (c₁ • (P₁ * M₁)))ᴴ)
    (siteBilin x₂ y₂ (c₂ • (P₂ * M₂)) + (siteBilin x₂ y₂ (c₂ • (P₂ * M₂)))ᴴ)
  rw [siteBilin_conjTranspose, siteBilin_conjTranspose]
  exact (commute_siteBilin_of_disjoint h11 h12 h21 h22 _ _ |>.add_right
      (commute_siteBilin_of_disjoint h12 h11 h22 h21 _ _)).add_left
    ((commute_siteBilin_of_disjoint h21 h22 h11 h12 _ _).add_right
      (commute_siteBilin_of_disjoint h22 h21 h12 h11 _ _))

theorem commute_edgeLift_siteLift {x₁ y₁ z₂ : Cell L}
    (h1 : x₁ ≠ z₂) (h2 : y₁ ≠ z₂) (c₁ c₂ : ℂ) (P₁ P₂ M₁ M₂ : M₂) :
    Commute (edgeLiftCLM (L := L) x₁ y₁ c₁ P₁ M₁) (siteLiftCLM (L := L) z₂ c₂ P₂ M₂) := by
  change Commute
    (siteBilin x₁ y₁ (c₁ • (P₁ * M₁)) + (siteBilin x₁ y₁ (c₁ • (P₁ * M₁)))ᴴ)
    (siteBilin z₂ z₂ (c₂ • (P₂ * M₂)))
  rw [siteBilin_conjTranspose]
  exact (commute_siteBilin_of_disjoint h1 h1 h2 h2 _ _).add_left
    (commute_siteBilin_of_disjoint h2 h2 h1 h1 _ _)

theorem commute_siteLift_siteLift {z₁ z₂ : Cell L}
    (h : z₁ ≠ z₂) (c₁ c₂ : ℂ) (P₁ P₂ M₁ M₂ : M₂) :
    Commute (siteLiftCLM (L := L) z₁ c₁ P₁ M₁) (siteLiftCLM (L := L) z₂ c₂ P₂ M₂) :=
  commute_siteBilin_of_disjoint h h h h _ _

/-- Exact microscopic cell support of the source derivative anchored at label `l`:
`{z, z + disp d}` for an edge label `(z, some d)`, and `{z, z + disp (true, false), z + disp (true, true)}`
for a site label `(z, none)`. -/
def anchorSupport (l : Label L) : Finset (Cell L) :=
  match l.2 with
  | some d => {l.1, l.1 + disp d}
  | none => {l.1, l.1 + disp (true, false), l.1 + disp (true, true)}

private theorem derivsList_srcEdgeOp_in_range (t t' γ : ℝ) (e : Edge L) (vs : List (Src (Label L))) :
    ∃ (c : ℂ) (P M : M₂),
      derivsList vs (srcEdgeOp (L := L) t t' γ e) 0 = edgeLiftCLM e.1 (e.1 + disp e.2) c P M := by
  have hexpSmooth : ContDiff ℝ ∞ (NormedSpace.exp (𝔸 := M₂)) := by
    rw [contDiff_iff_contDiffAt]; intro M; exact (exp_analytic M).contDiffAt
  cases hd : e.2.1
  · refine ⟨(-t : ℂ), 1, derivsList vs (fun x => exp (linkGenCLM e x)) 0, ?_⟩
    have hf : ContDiff ℝ ∞ (fun x => exp (linkGenCLM e x)) :=
      hexpSmooth.comp (linkGenCLM e).contDiff
    have heq : srcEdgeOp (L := L) t t' γ e =
        fun x => edgeLiftCLM e.1 (e.1 + disp e.2) (-t : ℂ) 1 (exp (linkGenCLM e x)) := by
      funext x; rw [srcEdgeOp_nn_eq hd x]; simp [edgeLiftCLM]
    rw [heq, derivsList_clm_comp _ hf]
  · refine ⟨(-t' : ℂ), σz,
      derivsList vs (fun x => exp (twoSiteGenCLM γ e.1 x) * exp (linkGenCLM e x)) 0, ?_⟩
    have hf : ContDiff ℝ ∞ (fun x => exp (twoSiteGenCLM γ e.1 x) * exp (linkGenCLM e x)) :=
      (hexpSmooth.comp (twoSiteGenCLM γ e.1).contDiff).mul (hexpSmooth.comp (linkGenCLM e).contDiff)
    have heq : srcEdgeOp (L := L) t t' γ e =
        fun x => edgeLiftCLM e.1 (e.1 + disp e.2) (-t' : ℂ) σz
          (exp (twoSiteGenCLM γ e.1 x) * exp (linkGenCLM e x)) := by
      funext x; rw [srcEdgeOp_diag_eq hd x]; rfl
    rw [heq, derivsList_clm_comp _ hf]

private theorem derivsList_srcSiteOp_in_range (μ γ : ℝ) (z : Cell L) (vs : List (Src (Label L))) :
    ∃ (c : ℂ) (P M : M₂),
      derivsList vs (srcSiteOp (L := L) μ γ z) 0 = siteLiftCLM z c P M := by
  have hexpSmooth : ContDiff ℝ ∞ (NormedSpace.exp (𝔸 := M₂)) := by
    rw [contDiff_iff_contDiffAt]; intro M; exact (exp_analytic M).contDiffAt
  refine ⟨(-μ : ℂ), σz, derivsList vs (fun x => exp (twoSiteGenCLM γ z x)) 0, ?_⟩
  have hf : ContDiff ℝ ∞ (fun x => exp (twoSiteGenCLM γ z x)) :=
    hexpSmooth.comp (twoSiteGenCLM γ z).contDiff
  have heq : srcSiteOp (L := L) μ γ z =
      fun x => siteLiftCLM z (-μ : ℂ) σz (exp (twoSiteGenCLM γ z x)) := by
    funext x; exact srcSiteOp_eq μ γ z x
  rw [heq, derivsList_clm_comp _ hf]

theorem edgeLift_diag_mem (β t t' U_int μ : ℝ) {S : Finset (Cell L)}
    {x y : Cell L} (hx : x∈S) (hy : y∈S) (c : ℂ) (P M : M₂) :
    toDiag (L:=L) β t t' U_int μ (edgeLiftCLM x y c P M) ∈
      (nambuLocalAlgebra β t t' U_int μ).alg S := by
  change toDiag β t t' U_int μ
    (siteBilin x y (c • (P*M))+(siteBilin x y (c • (P*M)))ᴴ) ∈ _
  rw [siteBilin_conjTranspose,map_add]
  exact Subalgebra.add_mem _ (siteBilin_diag_mem _ _ _ _ _ hx hy _)
    (siteBilin_diag_mem _ _ _ _ _ hy hx _)

theorem siteLift_diag_mem (β t t' U_int μ : ℝ) {S : Finset (Cell L)}
    {x : Cell L} (hx : x∈S) (c : ℂ) (P M : M₂) :
    toDiag (L:=L) β t t' U_int μ (siteLiftCLM x c P M) ∈
      (nambuLocalAlgebra β t t' U_int μ).alg S :=
  siteBilin_diag_mem _ _ _ _ _ hx hx _

/-- The actual mixed directional jet belongs to the constructed local
subalgebra for EACH label's anchor support, not just pairwise commutation. -/
theorem derivsList_K_diag_mem_anchor (β t t' U_int μ : ℝ) {γ : ℝ} (hγ : 0≤γ)
    {ls : List (Bool × Label L)} {p : Bool × Label L} (hp : p∈ls) :
    derivsList (basisList ls) (K_diag (L:=L) β t t' U_int μ γ) 0 ∈
      (nambuLocalAlgebra β t t' U_int μ).alg (anchorSupport p.2) := by
  rw [derivsList_K_diag_eq_toDiag]
  rcases p with ⟨b,z, _|d⟩
  · rw [derivsList_K_src_of_site_head β t t' U_int μ hγ hp,
      toDiag_rsmul, map_add, map_add]
    have h1 : z∈anchorSupport (z,none) := by simp [anchorSupport]
    have h2 : z+disp (true,false)∈anchorSupport (z,none) := by simp [anchorSupport]
    have h3 : z+disp (true,true)∈anchorSupport (z,none) := by simp [anchorSupport]
    obtain ⟨c1,P1,M1,h11⟩ := derivsList_srcEdgeOp_in_range t t' γ (z,(true,false)) (basisList ls)
    obtain ⟨c2,P2,M2,h22⟩ := derivsList_srcEdgeOp_in_range t t' γ (z,(true,true)) (basisList ls)
    obtain ⟨c3,P3,M3,h33⟩ := derivsList_srcSiteOp_in_range μ γ z (basisList ls)
    rw [h11,h22,h33, ← Complex.coe_smul]
    exact Subalgebra.smul_mem _ (Subalgebra.add_mem _
      (Subalgebra.add_mem _ (edgeLift_diag_mem _ _ _ _ _ h1 h2 _ _ _)
        (edgeLift_diag_mem _ _ _ _ _ h1 h3 _ _ _))
      (siteLift_diag_mem _ _ _ _ _ h1 _ _ _)) _
  · rw [derivsList_K_src_of_edge_head β t t' U_int μ hγ hp,toDiag_rsmul]
    have h1 : z∈anchorSupport (z,some d) := by simp [anchorSupport]
    have h2 : z+disp d∈anchorSupport (z,some d) := by simp [anchorSupport]
    obtain ⟨c,P,M,h⟩ := derivsList_srcEdgeOp_in_range t t' γ (z,d) (basisList ls)
    rw [h, ← Complex.coe_smul]
    exact Subalgebra.smul_mem _ (edgeLift_diag_mem _ _ _ _ _ h1 h2 _ _ _) _

theorem commute_derivsList_K_diag_of_disjoint (β t t' U_int μ : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {ls₁ ls₂ : List (Bool × Label L)} {p₁ p₂ : Bool × Label L}
    (hp₁ : p₁ ∈ ls₁) (hp₂ : p₂ ∈ ls₂)
    (hdisj : Disjoint (anchorSupport p₁.2) (anchorSupport p₂.2)) :
    Cmt (derivsList (basisList ls₁) (K_diag (L := L) β t t' U_int μ γ) 0)
        (derivsList (basisList ls₂) (K_diag (L := L) β t t' U_int μ γ) 0) = 0 := by
  have hc := (nambuLocalAlgebra (L:=L) β t t' U_int μ).disjoint_comm hdisj _ 
    (derivsList_K_diag_mem_anchor β t t' U_int μ hγ hp₁) _
    (derivsList_K_diag_mem_anchor β t t' U_int μ hγ hp₂)
  exact sub_eq_zero.mpr hc.eq

theorem commute_derivsList_K_src_of_disjoint (β t t' U_int μ : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {ls₁ ls₂ : List (Bool × Label L)} {p₁ p₂ : Bool × Label L}
    (hp₁ : p₁ ∈ ls₁) (hp₂ : p₂ ∈ ls₂)
    (hdisj : Disjoint (anchorSupport p₁.2) (anchorSupport p₂.2)) :
    Cmt (derivsList (basisList ls₁) (K_src (L := L) β t t' U_int μ γ) 0)
        (derivsList (basisList ls₂) (K_src (L := L) β t t' U_int μ γ) 0) = 0 := by
  apply (toDiag (L:=L) β t t' U_int μ).injective
  have hc := commute_derivsList_K_diag_of_disjoint β t t' U_int μ hγ hp₁ hp₂ hdisj
  rw [derivsList_K_diag_eq_toDiag,derivsList_K_diag_eq_toDiag] at hc
  change (toDiag (L:=L) β t t' U_int μ) (Cmt _ _) = (toDiag (L:=L) β t t' U_int μ) 0
  rw [Cmt,map_sub,map_mul,map_mul,map_zero]
  exact hc

end DisjointSupportCommutation

#print axioms derivsList_K_diag_mem_anchor

section AugmentedTorusSchur

/-- Shortest wraparound distance on `ZMod L`. -/
def torusCircleDist (L : ℕ) (a b : ZMod L) : ℕ :=
  min (a - b).val (b - a).val

theorem torusCircleDist_symm (L : ℕ) (a b : ZMod L) :
    torusCircleDist L a b = torusCircleDist L b a :=
  min_comm _ _

theorem torusCircleDist_triangle (L : ℕ) [NeZero L] (a b c : ZMod L) :
    torusCircleDist L a c ≤ torusCircleDist L a b + torusCircleDist L b c := by
  have hval_add (x y : ZMod L) : (x + y).val ≤ x.val + y.val := by
    rw [ZMod.val_add]; exact Nat.mod_le _ _
  have hval_sub (x y : ZMod L) (h : y.val ≤ x.val) : (x - y).val ≤ x.val - y.val := by
    have hlt : x.val - y.val < L := lt_of_le_of_lt (Nat.sub_le _ _) x.val_lt
    have heq : x - y = ((x.val - y.val : ℕ) : ZMod L) := by
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [heq, ZMod.val_natCast_of_lt hlt]
  have hcross (x y : ZMod L) : min (x - y).val (y - x).val ≤ x.val + y.val := by
    rcases le_total y.val x.val with h | h
    · exact (min_le_left _ _).trans ((hval_sub x y h).trans (by omega))
    · exact (min_le_right _ _).trans ((hval_sub y x h).trans (by omega))
  unfold torusCircleDist
  rcases le_total (a - b).val (b - a).val with hab | hab <;>
  rcases le_total (b - c).val (c - b).val with hbc | hbc
  · rw [min_eq_left hab, min_eq_left hbc]
    have h1 : a - c = (a - b) + (b - c) := by abel
    exact (min_le_left _ _).trans (h1 ▸ hval_add (a - b) (b - c))
  · rw [min_eq_left hab, min_eq_right hbc]
    have h1 : a - c = (a - b) - (c - b) := by abel
    have h2 : c - a = (c - b) - (a - b) := by abel
    rw [h1, h2]; exact hcross (a - b) (c - b)
  · rw [min_eq_right hab, min_eq_left hbc]
    have h1 : a - c = (b - c) - (b - a) := by abel
    have h2 : c - a = (b - a) - (b - c) := by abel
    rw [h1, h2]; simpa [add_comm] using hcross (b - c) (b - a)
  · rw [min_eq_right hab, min_eq_right hbc]
    have h1 : c - a = (c - b) + (b - a) := by abel
    exact (min_le_right _ _).trans ((h1 ▸ hval_add (c - b) (b - a)).trans (by omega))

/-- Manhattan torus distance between augmented labels `Label L = Cell L × Option Dir`. -/
def labelDist (L : ℕ) (l₁ l₂ : Label L) : ℝ :=
  (torusCircleDist L l₁.1.1 l₂.1.1 : ℝ) + (torusCircleDist L l₁.1.2 l₂.1.2 : ℝ)

theorem labelDist_nonneg (L : ℕ) (l₁ l₂ : Label L) : 0 ≤ labelDist L l₁ l₂ := by
  unfold labelDist; positivity

theorem labelDist_symm (L : ℕ) (l₁ l₂ : Label L) : labelDist L l₁ l₂ = labelDist L l₂ l₁ := by
  simp only [labelDist, torusCircleDist_symm]

theorem labelDist_triangle (L : ℕ) [NeZero L] (l₁ l₂ l₃ : Label L) :
    labelDist L l₁ l₃ ≤ labelDist L l₁ l₂ + labelDist L l₂ l₃ := by
  unfold labelDist
  have h1 : (torusCircleDist L l₁.1.1 l₃.1.1 : ℝ) ≤
      (torusCircleDist L l₁.1.1 l₂.1.1 : ℝ) + (torusCircleDist L l₂.1.1 l₃.1.1 : ℝ) := by
    exact_mod_cast torusCircleDist_triangle L l₁.1.1 l₂.1.1 l₃.1.1
  have h2 : (torusCircleDist L l₁.1.2 l₃.1.2 : ℝ) ≤
      (torusCircleDist L l₁.1.2 l₂.1.2 : ℝ) + (torusCircleDist L l₂.1.2 l₃.1.2 : ℝ) := by
    exact_mod_cast torusCircleDist_triangle L l₁.1.2 l₂.1.2 l₃.1.2
  linarith

/-- Exponential contact weight on augmented labels `Label L`. -/
def labelExpWeight (L : ℕ) (C₀ c : ℝ) (l₁ l₂ : Label L) : ℝ :=
  C₀ * Real.exp (-(c / 2) * labelDist L l₁ l₂)

/-- Explicit volume- and `γ`-independent Schur constant for `labelExpWeight L C₀ c`
on the augmented torus (5 labels per cell: 1 site + 2 NN + 2 diagonal links). -/
def augTorusSchurConst (C₀ c : ℝ) : ℝ :=
  5 * C₀ * (2 / (1 - Real.exp (-(c / 2)))) ^ 2

private theorem geom_sum_le_inv' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ range N, r ^ k ≤ (1 - r)⁻¹ := by
  have h1 : 0 < 1 - r := sub_pos.mpr hr1
  rw [geom_sum_eq hr1.ne]
  have hnum : 0 ≤ r ^ N := pow_nonneg hr0 N
  have hdiv : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
    have : r - 1 = -(1 - r) := by ring
    rw [this, div_neg, neg_div', neg_sub]
  rw [hdiv, div_eq_mul_inv]
  have hle : 1 - r ^ N ≤ 1 := by linarith
  simpa using mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr h1.le)

private theorem sum_torusCircle_exp (L : ℕ) [NeZero L] {α : ℝ} (hα : 0 < α) (a : ZMod L) :
    ∑ b : ZMod L, Real.exp (-α * (torusCircleDist L a b : ℝ)) ≤ 2 / (1 - Real.exp (-α)) := by
  have hre : 0 < Real.exp (-α) := Real.exp_pos _
  have hlt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hshift :
      ∑ b : ZMod L, Real.exp (-α * (torusCircleDist L a b : ℝ)) =
        ∑ x : ZMod L, Real.exp (-α * ((min x.val (-x).val : ℕ) : ℝ)) := by
    refine Fintype.sum_equiv (Equiv.subLeft a) _ _ fun b => ?_
    simp only [Equiv.subLeft_apply, torusCircleDist, neg_sub]
  rw [hshift]
  have hle : ∀ x : ZMod L,
      Real.exp (-α * ((min x.val (-x).val : ℕ) : ℝ)) ≤
        Real.exp (-α * (x.val : ℝ)) + Real.exp (-α * ((-x).val : ℝ)) := by
    intro x
    rcases le_total x.val (-x).val with h | h
    · rw [min_eq_left h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [min_eq_right h]; exact le_add_of_nonneg_left (Real.exp_pos _).le
  calc
    ∑ x : ZMod L, Real.exp (-α * ((min x.val (-x).val : ℕ) : ℝ))
        ≤ ∑ x : ZMod L, (Real.exp (-α * (x.val : ℝ)) + Real.exp (-α * ((-x).val : ℝ))) :=
        sum_le_sum fun x _ => hle x
    _ = (∑ x : ZMod L, Real.exp (-α * (x.val : ℝ))) +
        (∑ x : ZMod L, Real.exp (-α * ((-x).val : ℝ))) := sum_add_distrib
    _ = 2 * ∑ x : ZMod L, Real.exp (-α * (x.val : ℝ)) := by
        have hneg : ∑ x : ZMod L, Real.exp (-α * ((-x).val : ℝ)) =
            ∑ x : ZMod L, Real.exp (-α * (x.val : ℝ)) :=
          Fintype.sum_equiv (Equiv.neg (ZMod L)) _ _ fun _ => rfl
        rw [hneg, two_mul]
    _ = 2 * ∑ k ∈ range L, (Real.exp (-α)) ^ k := by
        congr 1
        have hfin : ∑ x : ZMod L, Real.exp (-α * (x.val : ℝ)) =
            ∑ k ∈ range L, Real.exp (-α * (k : ℝ)) := by
          cases L with
          | zero => exact absurd rfl (NeZero.ne 0)
          | succ m =>
            change ∑ k : Fin (m + 1), Real.exp (-α * (k.val : ℝ)) = _
            exact Fin.sum_univ_eq_sum_range (fun k : ℕ => Real.exp (-α * (k : ℝ))) (m + 1)
        rw [hfin]
        refine sum_congr rfl fun k _ => ?_
        rw [← Real.exp_nat_mul, mul_comm]
    _ ≤ 2 * (1 - Real.exp (-α))⁻¹ :=
        mul_le_mul_of_nonneg_left (geom_sum_le_inv' hre.le hlt L) (by norm_num)
    _ = 2 / (1 - Real.exp (-α)) := by rw [div_eq_mul_inv]

/-- Volume-uniform 2D augmented-torus `Schur` bound for `labelExpWeight L C₀ c`. -/
theorem augTorus_expWeight_schur (L : ℕ) [NeZero L] {C₀ c : ℝ} (hC₀ : 0 ≤ C₀) (hc : 0 < c) :
    Schur (labelExpWeight L C₀ c) (augTorusSchurConst C₀ c) := by
  have hc2 : 0 < c / 2 := half_pos hc
  have h1m : 0 < 1 - Real.exp (-(c / 2)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hrow : ∀ l₁ : Label L,
      ∑ l₂ : Label L, labelExpWeight L C₀ c l₁ l₂ ≤ augTorusSchurConst C₀ c := by
    intro ⟨⟨x₁, y₁⟩, o₁⟩
    rw [Fintype.sum_prod_type]
    have hconst (z : Cell L) :
        ∑ o₂ : Option Dir, labelExpWeight L C₀ c ((x₁, y₁), o₁) (z, o₂) =
          5 * (C₀ * (Real.exp (-(c / 2) * (torusCircleDist L x₁ z.1 : ℝ)) *
            Real.exp (-(c / 2) * (torusCircleDist L y₁ z.2 : ℝ)))) := by
      simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool,
        labelExpWeight, labelDist, mul_add, Real.exp_add]
      ring
    simp_rw [hconst, ← mul_sum]
    rw [augTorusSchurConst]
    have hcell :
        ∑ z : Cell L, C₀ * (Real.exp (-(c / 2) * (torusCircleDist L x₁ z.1 : ℝ)) *
            Real.exp (-(c / 2) * (torusCircleDist L y₁ z.2 : ℝ))) ≤
          C₀ * (2 / (1 - Real.exp (-(c / 2)))) ^ 2 := by
      rw [← mul_sum, Fintype.sum_prod_type]
      simp_rw [← mul_sum, ← sum_mul]
      refine mul_le_mul_of_nonneg_left ?_ hC₀
      rw [sq]
      exact mul_le_mul (sum_torusCircle_exp L hc2 x₁) (sum_torusCircle_exp L hc2 y₁)
        (sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)
    simpa only [← Finset.mul_sum,mul_assoc] using (mul_le_mul_of_nonneg_left hcell (show 0 ≤ (5:ℝ) by norm_num))
  refine ⟨by unfold augTorusSchurConst; positivity,
    fun _ _ => by unfold labelExpWeight; positivity, hrow, ?_⟩
  intro l₂
  have hsym : ∀ l₁, labelExpWeight L C₀ c l₁ l₂ = labelExpWeight L C₀ c l₂ l₁ :=
    fun l₁ => by simp only [labelExpWeight, labelDist_symm]
  simp_rw [hsym]
  exact hrow l₂

/-- Finite-volume microscopic charge stiffness bound (Eq. (1)) specialized to exponential
augmented-torus weights `labelExpWeight L C₀ c` (discharging `Schur` automatically with
volume- and `γ`-independent constant `augTorusSchurConst C₀ c`). -/
theorem microscopic_finite_charge_expWeight {L n : ℕ} [NeZero L]
    (he : Even L) (hL : 2 ≤ L)
    {β t t' U_int μ γ J C₀ c a : ℝ}
    (hβ : 0 < β) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hcut : cut L n γ ≤ 1)
    (ht : |t| ≤ J) (ht' : |t'| ≤ J * γ ^ 4) (hμ : |μ| ≤ J * γ ^ 4)
    (hC₀ : 0 ≤ C₀) (hc : 0 < c)
    (ha : Curvature (free β (Z_phys (L := L) β t t' U_int μ (peierls L n))) a)
    (hloc : (weakKernels L β t t' U_int μ γ).Contacts (labelExpWeight L C₀ c)) :
    a ≤ weakChargeConst (augTorusSchurConst C₀ c) β J / (1 + Real.log (1 / cut L n γ)) :=
  microscopic_finite_charge he hL hβ hγ0 hγ1 hcut ht ht' hμ ha
    (augTorus_expWeight_schur L hC₀ hc) hloc

/-- `ε`-parameterized finite-volume microscopic charge stiffness bound (Eq. (1)) with
exponential augmented-torus weights `labelExpWeight L C₀ c`. -/
theorem microscopic_charge_eps_expWeight {L n : ℕ} [NeZero L]
    (he : Even L) (hL : 2 ≤ L)
    {β t t' U_int μ ε J C₀ c a : ℝ}
    (hβ : 0 < β) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hcut : cut L n (ε ^ (1 / 4 : ℝ)) ≤ 1)
    (ht : |t| ≤ J) (ht' : |t'| ≤ J * ε) (hμ : |μ| ≤ J * ε)
    (hC₀ : 0 ≤ C₀) (hc : 0 < c)
    (ha : Curvature (free β (Z_phys (L := L) β t t' U_int μ (peierls L n))) a)
    (hloc : (weakKernels L β t t' U_int μ (ε ^ (1 / 4 : ℝ))).Contacts (labelExpWeight L C₀ c)) :
    a ≤ weakChargeConst (augTorusSchurConst C₀ c) β J /
      (1 + Real.log (1 / cut L n (ε ^ (1 / 4 : ℝ)))) :=
  microscopic_charge_eps he hL hβ hε0 hε1 hcut ht ht' hμ ha
    (augTorus_expWeight_schur L hC₀ hc) hloc

end AugmentedTorusSchur

#print axioms norm_iteratedFDeriv_exp_zero
#print axioms norm_derivsList_exp_clm_le
#print axioms derivsList_K_src_eq_zero_of_ne_site
#print axioms derivsList_K_src_eq_zero_of_ne_dir
#print axioms derivsList_K_src_eq_zero_of_site_nn
#print axioms norm_derivsList_K_src_le
#print axioms norm_derivsList_K_diag_le
#print axioms norm_K_diag_d1_le
#print axioms norm_K_diag_d2_le
#print axioms norm_K_diag_d3_le
#print axioms norm_K_diag_d4_le
#print axioms commute_derivsList_K_src_of_disjoint
#print axioms commute_derivsList_K_diag_of_disjoint
#print axioms augTorus_expWeight_schur
#print axioms microscopic_finite_charge_expWeight
#print axioms microscopic_charge_eps_expWeight

end Hubbard.Ward.Weak
