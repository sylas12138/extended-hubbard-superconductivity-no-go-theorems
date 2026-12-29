module

public import NoGo.WeakJoinResponse
public import NoGo.WeakJoinBridge
public import NoGo.WeakAugment

@[expose] public section

/-!
# Rescaled auxiliary source family and uniform gradient currents (§3)

We construct the rescaled auxiliary source Hamiltonian `K_src` (and its
eigenbasis image `K_diag`) over `Src (Label L) = (Label L → ℝ) × (Label L → ℝ)`
with `F = γ⁻¹ Fhat`, and prove:
1. Smoothness (`ContDiff ℝ ∞`), Hermiticity, and exact `K_diag 0 = diag eig`.
2. Exact evenness `partition K_diag (-x) = partition K_diag x`.
3. Exact combined-gradient identities connecting `K_diag` to `W_link (planePath ...)`
   and proving constancy along pure `ax` and `ay` combined-gradient rays.
4. Exact `ε`-independent second-derivative contact bound (`36 * β * J`) and
   uniform thermal gradient-current control
   `(qbpKernels K_diag).Currents (Weak.fields L γ) (state eig) (Real.sqrt (72 * β * J))`.
-/

noncomputable section
namespace Hubbard.Ward.Weak

open Matrix Finset Filter Topology NormedSpace Spectral TraceJet Geometry Bridge Torus
open scoped ContDiff Matrix.Norms.L2Operator MatrixOrder ComplexOrder

section PauliPlane

theorem ax_sq : ax * ax = (-1 / 4 : ℂ) • (1 : M₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ax, Matrix.mul_apply, Fin.sum_univ_two, div_mul_div_comm] <;> ring

theorem ay_sq : ay * ay = (-1 / 4 : ℂ) • (1 : M₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ay, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem σz_conj_ax : σz * ax * σz = -ax := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [σz, ax, Matrix.mul_apply, Fin.sum_univ_two]

theorem σz_conj_ay : σz * ay * σz = -ay := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [σz, ay, Matrix.mul_apply, Fin.sum_univ_two]

theorem σz_conj_exp {F : M₂} (hF : σz * F * σz = -F) :
    σz * exp F * σz = exp (-F) := by
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  have hs : SemiconjBy σz F (-F) := by
    change σz * F = (-F) * σz
    rw [← hF, Matrix.mul_assoc, z_sq, Matrix.mul_one]
  have he := hs.exp_right.eq
  rw [he, Matrix.mul_assoc, z_sq, Matrix.mul_one]

/-- Key anticommutation identity for any `F` in the `(ax, ay)` plane:
`exp (-F) * σz * exp F = σz * exp (2 • F)`. -/
theorem exp_conj_σz {F : M₂} (hF : σz * F * σz = -F) :
    exp (-F) * σz * exp F = σz * exp ((2 : ℝ) • F) := by
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  have hs : SemiconjBy σz F (-F) := by
    change σz * F = (-F) * σz
    rw [← hF, Matrix.mul_assoc, z_sq, Matrix.mul_one]
  have he : exp (-F) * σz = σz * exp F := hs.exp_right.eq.symm
  rw [he, Matrix.mul_assoc, ← exp_add_of_commute (Commute.refl F), ← two_smul ℝ F]

theorem norm_V0_le {μ J : ℝ} (hμ : |μ| ≤ J) : ‖V0 μ‖ ≤ J := by
  unfold V0
  simp only [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  calc |μ| * ‖σz‖ ≤ |μ| * 1 := mul_le_mul_of_nonneg_left norm_σz_le_one (abs_nonneg _)
    _ = |μ| := mul_one _
    _ ≤ J := hμ

theorem duhamel_add_I_smul {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ι → ℝ) {A B : Op ι} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    duhamel k (A + Complex.I • B) = duhamel k A + duhamel k B := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, ← innerD_star, ← innerD_star, ← innerD_star]
  have hstar : (A + Complex.I • B)ᴴ = A + (-Complex.I) • B := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA.eq, hB.eq,
      Complex.star_def, Complex.conj_I]
  rw [hstar, hA.eq, hB.eq]
  have hr (X Y Z : Op ι) : innerD k X (Y + Z) = innerD k X Y + innerD k X Z := by
    rw [innerD_symm, innerD_add, innerD_symm, innerD_symm k Z]
  have hs (X Y : Op ι) (z : ℂ) : innerD k X (z • Y) = z * innerD k X Y := by
    rw [innerD_symm, innerD_scale, innerD_symm]
  rw [innerD_add, hr, hr, innerD_scale, innerD_scale, hs, hs, innerD_symm k B A]
  have hI : Complex.I * -Complex.I = 1 := by simp
  linear_combination (innerD k B B) * hI

end PauliPlane

section RescaledSource

variable {L : ℕ} [NeZero L]

/-- Link Lie-algebra generator `A_e = u_a(e) ax + u_b(e) ay`. -/
def linkGen (x : Src (Label L)) (e : Edge L) : M₂ :=
  x.1 (e.1, some e.2) • ax + x.2 (e.1, some e.2) • ay

/-- Rescaled site orientation generator `F_z = γ⁻¹ (u_a(z) ax + u_b(z) ay)`. -/
def siteGen (γ : ℝ) (x : Src (Label L)) (z : Cell L) : M₂ :=
  (γ⁻¹ * x.1 (z, none)) • ax + (γ⁻¹ * x.2 (z, none)) • ay

omit [NeZero L] in
theorem linkGen_zero (e : Edge L) : linkGen (L := L) 0 e = 0 := by
  simp [linkGen]

omit [NeZero L] in
theorem siteGen_zero (γ : ℝ) (z : Cell L) : siteGen (L := L) γ 0 z = 0 := by
  simp [siteGen]

omit [NeZero L] in
theorem linkGen_neg (x : Src (Label L)) (e : Edge L) :
    linkGen (-x) e = -linkGen x e := by
  simp only [linkGen, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, neg_smul, neg_add]

omit [NeZero L] in
theorem siteGen_neg (γ : ℝ) (x : Src (Label L)) (z : Cell L) :
    siteGen γ (-x) z = -siteGen γ x z := by
  simp only [siteGen, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, mul_neg, neg_smul, neg_add]

omit [NeZero L] in
theorem σz_conj_linkGen (x : Src (Label L)) (e : Edge L) :
    σz * linkGen x e * σz = -linkGen x e := by
  simp only [linkGen, Matrix.mul_add, Matrix.add_mul, smul_mul_assoc, mul_smul_comm,
    σz_conj_ax, σz_conj_ay, smul_neg, neg_add]

omit [NeZero L] in
theorem σz_conj_siteGen (γ : ℝ) (x : Src (Label L)) (z : Cell L) :
    σz * siteGen γ x z * σz = -siteGen γ x z := by
  simp only [siteGen, Matrix.mul_add, Matrix.add_mul, smul_mul_assoc, mul_smul_comm,
    σz_conj_ax, σz_conj_ay, smul_neg, neg_add]

omit [NeZero L] in
theorem siteGen_skew (γ : ℝ) (x : Src (Label L)) (z : Cell L) :
    (siteGen γ x z)ᴴ = -siteGen γ x z := by
  rw [← Matrix.star_eq_conjTranspose]
  simp only [siteGen, star_add, star_smul, star_trivial, axes_star.1, axes_star.2.1,
    smul_neg, neg_add]

/-- Rescaled auxiliary Boltzmann exponent `K_src(x) = -β H_aux(exp A(x), γ⁻¹ Fhat(x))`. -/
def K_src (β t t' U_int μ γ : ℝ) (x : Src (Label L)) : Op (FockL L) :=
  (-β) • H_aux (L := L) t t' U_int μ (fun e => exp (linkGen x e)) (siteGen γ x)

/-- Rescaled auxiliary exponent rotated into the `K₀` eigenbasis. -/
def K_diag (β t t' U_int μ γ : ℝ) (x : Src (Label L)) : Op (FockL L) :=
  toDiag (L := L) β t t' U_int μ (K_src (L := L) β t t' U_int μ γ x)

theorem K_diag_zero (β t t' U_int μ γ : ℝ) :
    K_diag (L := L) β t t' U_int μ γ 0 = Spectral.diag (eig (L := L) β t t' U_int μ) := by
  have h1 : K_src (L := L) β t t' U_int μ γ 0 = K0 (L := L) β t t' U_int μ := by
    unfold K_src K0
    congr 2
    · funext e; simp [linkGen_zero]
    · funext z; simp [siteGen_zero]
  rw [K_diag, h1, toDiag_K0]

theorem K_diag_herm (β t t' U_int μ γ : ℝ) (x : Src (Label L)) :
    (K_diag (L := L) β t t' U_int μ γ x).IsHermitian :=
  toDiag_herm β t t' U_int μ
    (isHermitian_rsmul (H_aux_herm t t' U_int μ _ (siteGen_skew γ x)) (-β))

theorem K_diag_smooth (β t t' U_int μ γ : ℝ) :
    ContDiff ℝ ∞ (K_diag (L := L) β t t' U_int μ γ) := by
  let toDiagCLM : Op (FockL L) →L[ℝ] Op (FockL L) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => toDiag (L := L) β t t' U_int μ ((-β) • X)
        map_add' := fun X Y => by rw [smul_add, map_add]
        map_smul' := fun r X => by
          simp only [RingHom.id_apply, smul_comm r (-β), toDiag_rsmul] }
  have hlinLink (e : Edge L) : ContDiff ℝ ∞ (fun x : Src (Label L) => linkGen x e) := by
    let φ : Src (Label L) →ₗ[ℝ] M₂ :=
      { toFun := fun x => linkGen x e
        map_add' := fun ⟨x1, x2⟩ ⟨y1, y2⟩ => by simp only [linkGen, Prod.mk_add_mk, Pi.add_apply, add_smul]; abel
        map_smul' := fun r ⟨x1, x2⟩ => by
          simp only [linkGen, Prod.smul_mk, Pi.smul_apply, smul_eq_mul, smul_smul, smul_add,
            RingHom.id_apply] }
    exact φ.toContinuousLinearMap.contDiff
  have hlinSite (z : Cell L) : ContDiff ℝ ∞ (fun x : Src (Label L) => siteGen γ x z) := by
    let φ : Src (Label L) →ₗ[ℝ] M₂ :=
      { toFun := fun x => siteGen γ x z
        map_add' := fun ⟨x1, x2⟩ ⟨y1, y2⟩ => by
          simp only [siteGen, Prod.mk_add_mk, Pi.add_apply, mul_add, add_smul]; abel
        map_smul' := fun r ⟨x1, x2⟩ => by
          simp only [siteGen, Prod.smul_mk, Pi.smul_apply, smul_eq_mul,
            smul_add, smul_smul, RingHom.id_apply]
          congr 2 <;> ring }
    exact φ.toContinuousLinearMap.contDiff
  have hexpSmooth {f : Src (Label L) → M₂} (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ (fun x => exp (f x)) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (exp_analytic (f x)).contDiffAt.comp x hf.contDiffAt
  have hbilinSmooth (x y : Cell L) : ContDiff ℝ ∞ (fun M : M₂ => siteBilin (L := L) x y M) := by
    let φ : M₂ →ₗ[ℝ] Op (FockL L) :=
      { toFun := siteBilin (L := L) x y
        map_add' := siteBilin_add x y
        map_smul' := fun r M => by simpa using siteBilin_rsmul x y r M }
    exact φ.toContinuousLinearMap.contDiff
  have hadjSmooth : ContDiff ℝ ∞ (fun A : Op (FockL L) => Aᴴ) := by
    let φ : Op (FockL L) →ₗ[ℝ] Op (FockL L) :=
      { toFun := fun A => Aᴴ
        map_add' := Matrix.conjTranspose_add
        map_smul' := fun r A => by simp [Matrix.conjTranspose_smul] }
    exact φ.toContinuousLinearMap.contDiff
  have hedge (e : Edge L) :
      ContDiff ℝ ∞ (fun x : Src (Label L) => auxHopEdge (L := L) t t' (fun e' => exp (linkGen x e')) (siteGen γ x) e) := by
    have hM : ContDiff ℝ ∞ (fun x : Src (Label L) =>
        exp (-siteGen γ x e.1) * L0 t t' e.2 * exp (siteGen γ x e.1) * exp (linkGen x e)) :=
      (((hexpSmooth (hlinSite e.1).neg).mul contDiff_const).mul
        (hexpSmooth (hlinSite e.1))).mul (hexpSmooth (hlinLink e))
    have hb := (hbilinSmooth e.1 (e.1 + disp e.2)).comp hM
    exact hb.add (hadjSmooth.comp hb)
  have hsite (z : Cell L) :
      ContDiff ℝ ∞ (fun x : Src (Label L) => auxSite (L := L) U_int μ (siteGen γ x) z) := by
    have hV : ContDiff ℝ ∞ (fun x : Src (Label L) =>
        exp (-siteGen γ x z) * V0 μ * exp (siteGen γ x z)) :=
      ((hexpSmooth (hlinSite z).neg).mul contDiff_const).mul (hexpSmooth (hlinSite z))
    exact contDiff_const.add ((hbilinSmooth z z).comp hV)
  have hH : ContDiff ℝ ∞ (fun x : Src (Label L) =>
      H_aux (L := L) t t' U_int μ (fun e => exp (linkGen x e)) (siteGen γ x)) :=
    (ContDiff.sum fun e _ => hedge e).add (ContDiff.sum fun z _ => hsite z)
  exact toDiagCLM.contDiff.comp hH

theorem partition_K_diag_eq (β t t' U_int μ γ : ℝ) (x : Src (Label L)) :
    partition (K_diag (L := L) β t t' U_int μ γ) x =
      Z_link (L := L) β t t' U_int μ
        (fun e => exp (siteGen γ x e.1) * exp (linkGen x e) * exp (-siteGen γ x (e.1 + disp e.2))) := by
  rw [partition, rho, Function.comp_apply, K_diag, trace_exp_toDiag, K_src]
  exact Z_aux_gauge β t t' U_int μ _ (siteGen_skew γ x)

/-- Exact evenness `partition K_diag (-x) = partition K_diag x` via `rot σz` invariance. -/
theorem partition_K_diag_even (β t t' U_int μ γ : ℝ) (x : Src (Label L)) :
    partition (K_diag (L := L) β t t' U_int μ γ) (-x) =
      partition (K_diag (L := L) β t t' U_int μ γ) x := by
  rw [partition_K_diag_eq, partition_K_diag_eq]
  have hrot :
      (fun e : Edge L => exp (siteGen γ (-x) e.1) * exp (linkGen (-x) e) *
        exp (-siteGen γ (-x) (e.1 + disp e.2))) =
      rot σz (fun e : Edge L => exp (siteGen γ x e.1) * exp (linkGen x e) *
        exp (-siteGen γ x (e.1 + disp e.2))) := by
    funext e
    simp only [rot, siteGen_neg, linkGen_neg, neg_neg]
    have h1 := σz_conj_exp (σz_conj_siteGen γ x e.1)
    have h2 := σz_conj_exp (σz_conj_linkGen x e)
    have h3 : exp (siteGen γ x (e.1 + disp e.2)) = σz * exp (-siteGen γ x (e.1 + disp e.2)) * σz := by
      have := σz_conj_exp (F := -siteGen γ x (e.1 + disp e.2))
        (by rw [Matrix.mul_neg, Matrix.neg_mul, σz_conj_siteGen, neg_neg])
      simpa only [neg_neg] using this.symm
    rw [← h1, ← h2, h3]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc σz σz, z_sq, Matrix.one_mul]
    rw [← Matrix.mul_assoc σz σz, z_sq, Matrix.one_mul]
  rw [hrot, Z_link_rot_z]

/-- Exact link-loop identity for combined gradients (for any `γ ≠ 0`). -/
theorem partition_K_diag_plane (β t t' U_int μ : ℝ) {γ : ℝ} (hγ : γ ≠ 0)
    {f g : Cell L → ℂ} (hf : RealField f) (hg : RealField g) (s : ℝ) :
    partition (K_diag (L := L) β t t' U_int μ γ)
      (s • (dirA (aug γ f) + dirB (aug γ g))) / (Z (eig (L := L) β t t' U_int μ) : ℂ) =
      W_link (L := L) β t t' U_int μ (planePath (square L) f g s) := by
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  rw [partition_K_diag_eq, Z_eig_eq, W_link]
  refine congrArg (· / Z_link (L := L) β t t' U_int μ 1)
    (congrArg (Z_link (L := L) β t t' U_int μ) ?_)
  funext e
  have hsite (z : Cell L) :
      siteGen γ (s • (dirA (aug γ f) + dirB (aug γ g))) z = s • sourceAt f g z := by
    simp only [siteGen, dirA, dirB, Prod.mk_add_mk, Prod.smul_mk, Pi.smul_apply,
      add_zero, zero_add, aug, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, smul_eq_mul, sourceAt, plane, smul_add, smul_smul]
    have h1 : γ⁻¹ * (s * (γ * (f z).re)) = s * (f z).re := by field_simp
    have h2 : γ⁻¹ * (s * (γ * (g z).re)) = s * (g z).re := by field_simp
    rw [h1, h2]
  have hlink :
      linkGen (s • (dirA (aug γ f) + dirB (aug γ g))) e =
      s • (rightAxis (square L) f g e - leftAxis (square L) f g e) := by
    simp only [linkGen, dirA, dirB, Prod.mk_add_mk, Prod.smul_mk, Pi.smul_apply,
      add_zero, zero_add, aug, square, Links.d, Complex.sub_re, smul_eq_mul,
      rightAxis, leftAxis, sourceAt, plane, smul_add, smul_sub, smul_smul]
    module
  rw [hsite e.1, hsite (e.1 + disp e.2), hlink]
  simp only [planePath, loop, ray, Pi.mul_apply, Pi.coe_exp, Pi.smul_apply, Pi.sub_apply,
    Pi.neg_apply, leftAxis, rightAxis, square, smul_neg]

theorem partition_K_diag_axisA (β t t' U_int μ : ℝ) {γ : ℝ} (hγ : γ ≠ 0)
    {f : Cell L → ℂ} (hf : RealField f) (s : ℝ) :
    partition (K_diag (L := L) β t t' U_int μ γ) (s • dirA (aug γ f)) =
      partition (K_diag (L := L) β t t' U_int μ γ) 0 := by
  have h0 : RealField (0 : Cell L → ℂ) := star_zero _
  have hpl := partition_K_diag_plane (L := L) β t t' U_int μ hγ hf h0 s
  have hB0 : dirB (aug (L := L) γ (0 : Cell L → ℂ)) = 0 := by
    ext ⟨z, _ | d⟩ <;> simp [dirB, aug, Links.d]
  rw [hB0, add_zero] at hpl
  have hcomm : Commute (leftAxis (square L) f 0) (rightAxis (square L) f 0) := by
    change leftAxis (square L) f 0 * rightAxis (square L) f 0 =
      rightAxis (square L) f 0 * leftAxis (square L) f 0
    funext e
    simp only [Pi.mul_apply, leftAxis, rightAxis, sourceAt, plane, Pi.zero_apply,
      Complex.zero_re, zero_smul, add_zero]
    exact (((Commute.refl ax).smul_left _).smul_right _).eq
  rw [planePath, loop_commute _ _ s hcomm, W_link,
    div_self (Z_link_one_ne_zero β t t' U_int μ)] at hpl
  have hZne : (Z (eig (L := L) β t t' U_int μ) : ℂ) ≠ 0 := by exact_mod_cast (Z_pos _).ne'
  have hpart0 : partition (K_diag (L := L) β t t' U_int μ γ) 0 =
      (Z (eig (L := L) β t t' U_int μ) : ℂ) := by
    rw [partition, rho, Function.comp_apply, K_diag_zero, trace_diag]
  rw [hpart0]
  exact (div_eq_one_iff_eq hZne).mp hpl

theorem partition_K_diag_axisB (β t t' U_int μ : ℝ) {γ : ℝ} (hγ : γ ≠ 0)
    {g : Cell L → ℂ} (hg : RealField g) (s : ℝ) :
    partition (K_diag (L := L) β t t' U_int μ γ) (s • dirB (aug γ g)) =
      partition (K_diag (L := L) β t t' U_int μ γ) 0 := by
  have h0 : RealField (0 : Cell L → ℂ) := star_zero _
  have hpl := partition_K_diag_plane (L := L) β t t' U_int μ hγ h0 hg s
  have hA0 : dirA (aug (L := L) γ (0 : Cell L → ℂ)) = 0 := by
    ext ⟨z, _ | d⟩ <;> simp [dirA, aug, Links.d]
  rw [hA0, zero_add] at hpl
  have hcomm : Commute (leftAxis (square L) 0 g) (rightAxis (square L) 0 g) := by
    change leftAxis (square L) 0 g * rightAxis (square L) 0 g =
      rightAxis (square L) 0 g * leftAxis (square L) 0 g
    funext e
    simp only [Pi.mul_apply, leftAxis, rightAxis, sourceAt, plane, Pi.zero_apply,
      Complex.zero_re, zero_smul, zero_add]
    exact (((Commute.refl ay).smul_left _).smul_right _).eq
  rw [planePath, loop_commute _ _ s hcomm, W_link,
    div_self (Z_link_one_ne_zero β t t' U_int μ)] at hpl
  have hZne : (Z (eig (L := L) β t t' U_int μ) : ℂ) ≠ 0 := by exact_mod_cast (Z_pos _).ne'
  have hpart0 : partition (K_diag (L := L) β t t' U_int μ γ) 0 =
      (Z (eig (L := L) β t t' U_int μ) : ℂ) := by
    rw [partition, rho, Function.comp_apply, K_diag_zero, trace_diag]
  rw [hpart0]
  exact (div_eq_one_iff_eq hZne).mp hpl

/-- At the exact symmetric point `t' = 0, μ = 0`, `H_aux U F` is independent of the
site orientation field `F`. -/
theorem H_aux_symm_indep_F (t U_int : ℝ) (U : Config (Edge L)) (F : Cell L → M₂) :
    H_aux (L := L) t 0 U_int 0 U F = H_aux (L := L) t 0 U_int 0 U 0 := by
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  rw [H_aux, H_aux]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun e _ => ?_
    unfold auxHopEdge
    have hM : exp (-F e.1) * L0 t 0 e.2 * exp (F e.1) * U e =
        exp (-(0 : Cell L → M₂) e.1) * L0 t 0 e.2 * exp ((0 : Cell L → M₂) e.1) * U e := by
      unfold L0
      cases e.2.1
      · simp only [Bool.false_eq_true, ite_false, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.one_mul, Pi.zero_apply, neg_zero, NormedSpace.exp_zero]
        have hinv : exp (-F e.1) * exp (F e.1) = 1 := by
          rw [← NormedSpace.exp_add_of_commute ((Commute.refl (F e.1)).neg_left),
            neg_add_cancel, NormedSpace.exp_zero]
        rw [hinv, Matrix.one_mul]
      · simp only [ite_true, Complex.ofReal_zero, neg_zero, zero_smul, Matrix.mul_zero,
          Matrix.zero_mul]
    rw [hM]
  · refine sum_congr rfl fun z _ => ?_
    unfold auxSite V0
    simp only [Complex.ofReal_zero, neg_zero, zero_smul, Matrix.mul_zero, Matrix.zero_mul]

/-- Exact link-loop identity at the symmetric point `t' = 0, μ = 0, γ = 0`. -/
theorem partition_K_diag_plane_zero (β t U_int : ℝ)
    {f g : Cell L → ℂ} (hf : RealField f) (hg : RealField g) (s : ℝ) :
    partition (K_diag (L := L) β t 0 U_int 0 0)
      (s • (dirA (aug 0 f) + dirB (aug 0 g))) / (Z (eig (L := L) β t 0 U_int 0) : ℂ) =
      W_link (L := L) β t 0 U_int 0 (planePath (square L) f g s) := by
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  let x := s • (dirA (aug (L := L) 0 f) + dirB (aug (L := L) 0 g))
  let F : Cell L → M₂ := fun z => s • sourceAt f g z
  have hF_skew : ∀ z, (F z)ᴴ = -F z := by
    intro z
    rw [← Matrix.star_eq_conjTranspose]
    simp only [F, sourceAt, plane, smul_add, smul_smul, star_add, star_smul, star_trivial,
      axes_star.1, axes_star.2.1, smul_neg, neg_add]
  have hlink (e : Edge L) :
      linkGen x e = s • (rightAxis (square L) f g e - leftAxis (square L) f g e) := by
    dsimp only [x]
    simp only [linkGen, dirA, dirB, Prod.mk_add_mk, Prod.smul_mk, Pi.smul_apply,
      add_zero, zero_add, aug, square, Links.d, Complex.sub_re, smul_eq_mul,
      rightAxis, leftAxis, sourceAt, plane, smul_add, smul_sub, smul_smul]
    module
  have hsite0 : siteGen (L := L) 0 x = 0 := by
    funext z; simp [siteGen]
  have hnum : partition (K_diag (L := L) β t 0 U_int 0 0) x =
      Z_link (L := L) β t 0 U_int 0 (planePath (square L) f g s) := by
    rw [partition, rho, Function.comp_apply, K_diag, trace_exp_toDiag, K_src, hsite0,
      ← H_aux_symm_indep_F t U_int _ F, Z_aux_gauge β t 0 U_int 0 _ hF_skew]
    refine congrArg (Z_link (L := L) β t 0 U_int 0) ?_
    funext e
    rw [hlink e]
    simp only [F, planePath, loop, ray, Pi.mul_apply, Pi.coe_exp, Pi.smul_apply, Pi.sub_apply,
      Pi.neg_apply, leftAxis, rightAxis, square, smul_neg]
  rw [hnum, Z_eig_eq, W_link]

/-- Unified link-loop identity valid for any `γ ≠ 0`, and also at `γ = 0, t' = 0, μ = 0`. -/
theorem partition_K_diag_plane_any (β t t' U_int μ γ : ℝ)
    (hγ : γ ≠ 0 ∨ (t' = 0 ∧ μ = 0))
    {f g : Cell L → ℂ} (hf : RealField f) (hg : RealField g) (s : ℝ) :
    partition (K_diag (L := L) β t t' U_int μ γ)
      (s • (dirA (aug γ f) + dirB (aug γ g))) / (Z (eig (L := L) β t t' U_int μ) : ℂ) =
      W_link (L := L) β t t' U_int μ (planePath (square L) f g s) := by
  by_cases h0 : γ = 0
  · subst h0
    rcases hγ with hne | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · exact partition_K_diag_plane_zero β t U_int hf hg s
  · exact partition_K_diag_plane β t t' U_int μ h0 hf hg s

theorem partition_K_diag_axisA_any (β t t' U_int μ γ : ℝ)
    (hγ : γ ≠ 0 ∨ (t' = 0 ∧ μ = 0))
    {f : Cell L → ℂ} (hf : RealField f) (s : ℝ) :
    partition (K_diag (L := L) β t t' U_int μ γ) (s • dirA (aug γ f)) =
      partition (K_diag (L := L) β t t' U_int μ γ) 0 := by
  have h0 : RealField (0 : Cell L → ℂ) := star_zero _
  have hpl := partition_K_diag_plane_any (L := L) β t t' U_int μ γ hγ hf h0 s
  have hB0 : dirB (aug (L := L) γ (0 : Cell L → ℂ)) = 0 := by
    ext ⟨z, _ | d⟩ <;> simp [dirB, aug, Links.d]
  rw [hB0, add_zero] at hpl
  have hcomm : Commute (leftAxis (square L) f 0) (rightAxis (square L) f 0) := by
    change leftAxis (square L) f 0 * rightAxis (square L) f 0 =
      rightAxis (square L) f 0 * leftAxis (square L) f 0
    funext e
    simp only [Pi.mul_apply, leftAxis, rightAxis, sourceAt, plane, Pi.zero_apply,
      Complex.zero_re, zero_smul, add_zero]
    exact (((Commute.refl ax).smul_left _).smul_right _).eq
  rw [planePath, loop_commute _ _ s hcomm, W_link,
    div_self (Z_link_one_ne_zero β t t' U_int μ)] at hpl
  have hZne : (Z (eig (L := L) β t t' U_int μ) : ℂ) ≠ 0 := by exact_mod_cast (Z_pos _).ne'
  have hpart0 : partition (K_diag (L := L) β t t' U_int μ γ) 0 =
      (Z (eig (L := L) β t t' U_int μ) : ℂ) := by
    rw [partition, rho, Function.comp_apply, K_diag_zero, trace_diag]
  rw [hpart0]
  exact (div_eq_one_iff_eq hZne).mp hpl

theorem partition_K_diag_axisB_any (β t t' U_int μ γ : ℝ)
    (hγ : γ ≠ 0 ∨ (t' = 0 ∧ μ = 0))
    {g : Cell L → ℂ} (hg : RealField g) (s : ℝ) :
    partition (K_diag (L := L) β t t' U_int μ γ) (s • dirB (aug γ g)) =
      partition (K_diag (L := L) β t t' U_int μ γ) 0 := by
  have h0 : RealField (0 : Cell L → ℂ) := star_zero _
  have hpl := partition_K_diag_plane_any (L := L) β t t' U_int μ γ hγ h0 hg s
  have hA0 : dirA (aug (L := L) γ (0 : Cell L → ℂ)) = 0 := by
    ext ⟨z, _ | d⟩ <;> simp [dirA, aug, Links.d]
  rw [hA0, zero_add] at hpl
  have hcomm : Commute (leftAxis (square L) 0 g) (rightAxis (square L) 0 g) := by
    change leftAxis (square L) 0 g * rightAxis (square L) 0 g =
      rightAxis (square L) 0 g * leftAxis (square L) 0 g
    funext e
    simp only [Pi.mul_apply, leftAxis, rightAxis, sourceAt, plane, Pi.zero_apply,
      Complex.zero_re, zero_smul, zero_add]
    exact (((Commute.refl ay).smul_left _).smul_right _).eq
  rw [planePath, loop_commute _ _ s hcomm, W_link,
    div_self (Z_link_one_ne_zero β t t' U_int μ)] at hpl
  have hZne : (Z (eig (L := L) β t t' U_int μ) : ℂ) ≠ 0 := by exact_mod_cast (Z_pos _).ne'
  have hpart0 : partition (K_diag (L := L) β t t' U_int μ γ) 0 =
      (Z (eig (L := L) β t t' U_int μ) : ℂ) := by
    rw [partition, rho, Function.comp_apply, K_diag_zero, trace_diag]
  rw [hpart0]
  exact (div_eq_one_iff_eq hZne).mp hpl

end RescaledSource

section GradientCurrents

variable {L : ℕ} [NeZero L]

/-- Pauli generator for axis `b` (`false` = `ax`, `true` = `ay`). -/
def axisMat (b : Bool) : M₂ := if b then ay else ax

/-- Coordinate basis vector `eA l` (`b = false`) or `eB l` (`b = true`). -/
def axisBasis (b : Bool) (l : Label L) : Src (Label L) := if b then eB l else eA l

/-- Real field embedding `(u, 0)` (`b = false`) or `(0, u)` (`b = true`). -/
def axisEmbed (b : Bool) (u : Label L → ℝ) : Src (Label L) := if b then (0, u) else (u, 0)

theorem axisMat_sq (b : Bool) : axisMat b * axisMat b = (-1 / 4 : ℂ) • (1 : M₂) := by
  cases b
  · exact ax_sq
  · exact ay_sq

theorem σz_conj_axisMat (b : Bool) : σz * axisMat b * σz = -axisMat b := by
  cases b
  · exact σz_conj_ax
  · exact σz_conj_ay

/-- Effective single-axis angle on edge `e` (including `2 γ⁻¹` orientation twist on diagonals). -/
def coeffEdge (γ : ℝ) (u : Label L → ℝ) (e : Edge L) : ℝ :=
  if e.2.1 then 2 * γ⁻¹ * u (e.1, none) + u (e.1, some e.2) else u (e.1, some e.2)

/-- Effective single-axis angle on site `z`. -/
def coeffSite (γ : ℝ) (u : Label L → ℝ) (z : Cell L) : ℝ :=
  2 * γ⁻¹ * u (z, none)

/-- Simplified single-axis formula for `K_diag (s • axisEmbed b u)`. -/
theorem K_diag_axis_eq (β t t' U_int μ γ : ℝ) (b : Bool) (u : Label L → ℝ) (s : ℝ) :
    K_diag (L := L) β t t' U_int μ γ (s • axisEmbed b u) =
      toDiag (L := L) β t t' U_int μ ((-β) •
        ((∑ e : Edge L,
          (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * exp ((s * coeffEdge γ u e) • axisMat b)) +
           (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * exp ((s * coeffEdge γ u e) • axisMat b)))ᴴ)) +
         (∑ z : Cell L,
          (((U_int / 2 : ℝ) : ℂ) • (physCharge z * physCharge z) +
           siteBilin z z (V0 μ * exp ((s * coeffSite γ u z) • axisMat b)))))) := by
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  have hlink (e : Edge L) :
      linkGen (s • axisEmbed b u) e = (s * u (e.1, some e.2)) • axisMat b := by
    cases b <;> simp [linkGen, axisEmbed, axisMat]
  have hsite (z : Cell L) :
      siteGen γ (s • axisEmbed b u) z = (s * (γ⁻¹ * u (z, none))) • axisMat b := by
    cases b <;> simp [siteGen, axisEmbed, axisMat, mul_left_comm]
  have hconj_σz (r : ℝ) :
      exp (-(r • axisMat b)) * σz * exp (r • axisMat b) = σz * exp ((2 * r) • axisMat b) := by
    have hF : σz * (r • axisMat b) * σz = -(r • axisMat b) := by
      simp only [smul_mul_assoc, mul_smul_comm, σz_conj_axisMat, smul_neg]
    simpa only [smul_smul] using exp_conj_σz hF
  rw [K_diag, K_src, H_aux]
  congr 2
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun e _ => ?_
    rw [auxHopEdge]
    have hM :
        exp (-siteGen γ (s • axisEmbed b u) e.1) * L0 t t' e.2 *
          exp (siteGen γ (s • axisEmbed b u) e.1) * exp (linkGen (s • axisEmbed b u) e) =
        L0 t t' e.2 * exp ((s * coeffEdge γ u e) • axisMat b) := by
      rw [hlink e, hsite e.1]
      unfold L0 coeffEdge
      cases e.2.1
      · simp only [Bool.false_eq_true, ite_false, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.one_mul]
        rw [← NormedSpace.exp_add_of_commute (Commute.refl _).neg_left,
          neg_add_cancel, exp_zero, Matrix.one_mul]
      · simp only [ite_true, Matrix.mul_smul, Matrix.smul_mul]
        rw [hconj_σz, Matrix.mul_assoc σz,
          ← NormedSpace.exp_add_of_commute (((Commute.refl (axisMat b)).smul_left _).smul_right _),
          ← add_smul]
        congr 3
        ring
    rw [hM]
  · refine sum_congr rfl fun z _ => ?_
    rw [auxSite]
    have hV :
        exp (-siteGen γ (s • axisEmbed b u) z) * V0 μ * exp (siteGen γ (s • axisEmbed b u) z) =
        V0 μ * exp ((s * coeffSite γ u z) • axisMat b) := by
      rw [hsite z]
      unfold V0 coeffSite
      simp only [Matrix.mul_smul, Matrix.smul_mul]
      rw [hconj_σz]
      congr 2
      ring
    rw [hV]

/-- Exact first derivative `B_axis(s) = d/ds K_diag(s • axisEmbed b u)`. -/
def B_axis (β t t' U_int μ γ : ℝ) (b : Bool) (u : Label L → ℝ) (s : ℝ) : Op (FockL L) :=
  toDiag (L := L) β t t' U_int μ ((-β) •
    ((∑ e : Edge L,
      coeffEdge γ u e •
        (siteBilin e.1 (e.1 + disp e.2)
          (L0 t t' e.2 * (axisMat b * exp ((s * coeffEdge γ u e) • axisMat b))) +
         (siteBilin e.1 (e.1 + disp e.2)
          (L0 t t' e.2 * (axisMat b * exp ((s * coeffEdge γ u e) • axisMat b))))ᴴ)) +
     (∑ z : Cell L,
      coeffSite γ u z •
        siteBilin z z (V0 μ * (axisMat b * exp ((s * coeffSite γ u z) • axisMat b))))))

/-- Exact second derivative `K2_axis = d²/ds²|_{s=0} K_diag(s • axisEmbed b u)`. -/
def K2_axis (β t t' U_int μ γ : ℝ) (b : Bool) (u : Label L → ℝ) : Op (FockL L) :=
  toDiag (L := L) β t t' U_int μ ((-β) •
    ((∑ e : Edge L,
      (coeffEdge γ u e ^ 2) •
        (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * (axisMat b * axisMat b)) +
         (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * (axisMat b * axisMat b)))ᴴ)) +
     (∑ z : Cell L,
      (coeffSite γ u z ^ 2) •
        siteBilin z z (V0 μ * (axisMat b * axisMat b)))))

theorem hasDerivAt_K_diag_axis (β t t' U_int μ γ : ℝ) (b : Bool) (u : Label L → ℝ) (s : ℝ) :
    HasDerivAt (fun r => K_diag (L := L) β t t' U_int μ γ (r • axisEmbed b u))
      (B_axis (L := L) β t t' U_int μ γ b u s) s := by
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  let toDiagCLM : Op (FockL L) →L[ℝ] Op (FockL L) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => toDiag (L := L) β t t' U_int μ ((-β) • X)
        map_add' := fun X Y => by rw [smul_add, map_add]
        map_smul' := fun r X => by
          simp only [RingHom.id_apply, smul_comm r (-β), toDiag_rsmul] }
  have hexp (c : ℝ) :
      HasDerivAt (fun r : ℝ => exp ((r * c) • axisMat b))
        (c • (axisMat b * exp ((s * c) • axisMat b))) s := by
    have h1 := hasDerivAt_exp_smul_const (c • axisMat b) s
    have heq : (fun r : ℝ => exp (r • (c • axisMat b))) =
        (fun r : ℝ => exp ((r * c) • axisMat b)) := by funext r; rw [smul_smul]
    rw [heq] at h1
    have hc : exp ((s * c) • axisMat b) * axisMat b = axisMat b * exp ((s * c) • axisMat b) :=
      ((Commute.refl (axisMat b)).smul_left (s * c)).exp_left.eq
    convert h1 using 1
    rw [smul_smul, Matrix.mul_smul, hc]
  have hedge (e : Edge L) :
      HasDerivAt (fun r : ℝ =>
        siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * exp ((r * coeffEdge γ u e) • axisMat b)) +
        (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * exp ((r * coeffEdge γ u e) • axisMat b)))ᴴ)
        (coeffEdge γ u e •
          (siteBilin e.1 (e.1 + disp e.2)
            (L0 t t' e.2 * (axisMat b * exp ((s * coeffEdge γ u e) • axisMat b))) +
           (siteBilin e.1 (e.1 + disp e.2)
            (L0 t t' e.2 * (axisMat b * exp ((s * coeffEdge γ u e) • axisMat b))))ᴴ)) s := by
    let phi_e : M₂ →L[ℝ] Op (FockL L) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M => siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * M) +
            (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * M))ᴴ
          map_add' := fun M N => by
            simp only [Matrix.mul_add, siteBilin_add, Matrix.conjTranspose_add]; abel
          map_smul' := fun r M => by
            simp only [RingHom.id_apply, Matrix.mul_smul, siteBilin_rsmul,
              Matrix.conjTranspose_smul, star_trivial, smul_add] }
    have hc := phi_e.hasFDerivAt.comp_hasDerivAt s (hexp (coeffEdge γ u e))
    simpa only [phi_e, Function.comp_def, map_smul, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk] using hc
  have hsite (z : Cell L) :
      HasDerivAt (fun r : ℝ =>
        ((U_int / 2 : ℝ) : ℂ) • (physCharge z * physCharge z) +
        siteBilin z z (V0 μ * exp ((r * coeffSite γ u z) • axisMat b)))
        (coeffSite γ u z •
          siteBilin z z (V0 μ * (axisMat b * exp ((s * coeffSite γ u z) • axisMat b)))) s := by
    let phi_z : M₂ →L[ℝ] Op (FockL L) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M => siteBilin z z (V0 μ * M)
          map_add' := fun M N => by simp only [Matrix.mul_add, siteBilin_add]
          map_smul' := fun r M => by simp only [RingHom.id_apply, Matrix.mul_smul, siteBilin_rsmul] }
    have hc := (phi_z.hasFDerivAt.comp_hasDerivAt s (hexp (coeffSite γ u z))).const_add
      (((U_int / 2 : ℝ) : ℂ) • (physCharge z * physCharge z))
    simpa only [phi_z, Function.comp_def, map_smul, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk] using hc
  have hsum := (HasDerivAt.fun_sum (u := univ) (fun e _ => hedge e)).add
    (HasDerivAt.fun_sum (u := univ) (fun z _ => hsite z))
  have hcomp := toDiagCLM.hasFDerivAt.comp_hasDerivAt s hsum
  have hfun :
      (toDiagCLM ∘ ((fun y => ∑ i : Edge L,
          (siteBilin i.1 (i.1 + disp i.2) (L0 t t' i.2 * exp ((y * coeffEdge γ u i) • axisMat b)) +
           (siteBilin i.1 (i.1 + disp i.2) (L0 t t' i.2 * exp ((y * coeffEdge γ u i) • axisMat b)))ᴴ)) +
        fun y => ∑ i : Cell L,
          (((U_int / 2 : ℝ) : ℂ) • (physCharge i * physCharge i) +
           siteBilin i i (V0 μ * exp ((y * coeffSite γ u i) • axisMat b))))) =
      fun r => K_diag (L := L) β t t' U_int μ γ (r • axisEmbed b u) := by
    funext r
    exact (K_diag_axis_eq β t t' U_int μ γ b u r).symm
  rw [hfun] at hcomp
  exact hcomp

theorem hasDerivAt_B_axis_zero (β t t' U_int μ γ : ℝ) (b : Bool) (u : Label L → ℝ) :
    HasDerivAt (B_axis (L := L) β t t' U_int μ γ b u)
      (K2_axis (L := L) β t t' U_int μ γ b u) 0 := by
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  let toDiagCLM : Op (FockL L) →L[ℝ] Op (FockL L) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => toDiag (L := L) β t t' U_int μ ((-β) • X)
        map_add' := fun X Y => by rw [smul_add, map_add]
        map_smul' := fun r X => by
          simp only [RingHom.id_apply, smul_comm r (-β), toDiag_rsmul] }
  have hexp0 (c : ℝ) : HasDerivAt (fun r : ℝ => exp ((r * c) • axisMat b)) (c • axisMat b) 0 := by
    have h1 := hasDerivAt_exp_smul_const (c • axisMat b) (0 : ℝ)
    have heq : (fun r : ℝ => exp (r • (c • axisMat b))) =
        (fun r : ℝ => exp ((r * c) • axisMat b)) := by funext r; rw [smul_smul]
    rw [heq] at h1
    simpa only [zero_smul, exp_zero, Matrix.one_mul] using h1
  have hedge (e : Edge L) :
      HasDerivAt (fun r : ℝ => coeffEdge γ u e •
        (siteBilin e.1 (e.1 + disp e.2)
          (L0 t t' e.2 * (axisMat b * exp ((r * coeffEdge γ u e) • axisMat b))) +
         (siteBilin e.1 (e.1 + disp e.2)
          (L0 t t' e.2 * (axisMat b * exp ((r * coeffEdge γ u e) • axisMat b))))ᴴ))
        ((coeffEdge γ u e ^ 2) •
          (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * (axisMat b * axisMat b)) +
           (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * (axisMat b * axisMat b)))ᴴ)) 0 := by
    let phi_e : M₂ →L[ℝ] Op (FockL L) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M => coeffEdge γ u e •
            (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * (axisMat b * M)) +
             (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * (axisMat b * M)))ᴴ)
          map_add' := fun M N => by
            simp only [Matrix.mul_add, siteBilin_add, Matrix.conjTranspose_add, smul_add]; abel
          map_smul' := fun r M => by
            simp only [RingHom.id_apply, Matrix.mul_smul, siteBilin_rsmul,
              Matrix.conjTranspose_smul, star_trivial, smul_add, smul_comm r] }
    have hc := phi_e.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hexp0 (coeffEdge γ u e))
    have hval : phi_e (coeffEdge γ u e • axisMat b) =
        (coeffEdge γ u e ^ 2) •
          (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * (axisMat b * axisMat b)) +
           (siteBilin e.1 (e.1 + disp e.2) (L0 t t' e.2 * (axisMat b * axisMat b)))ᴴ) := by
      rw [map_smul]
      simp only [phi_e, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        smul_smul, sq]
    rw [hval] at hc
    exact hc
  have hsite (z : Cell L) :
      HasDerivAt (fun r : ℝ => coeffSite γ u z •
        siteBilin z z (V0 μ * (axisMat b * exp ((r * coeffSite γ u z) • axisMat b))))
        ((coeffSite γ u z ^ 2) • siteBilin z z (V0 μ * (axisMat b * axisMat b))) 0 := by
    let phi_z : M₂ →L[ℝ] Op (FockL L) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M => coeffSite γ u z • siteBilin z z (V0 μ * (axisMat b * M))
          map_add' := fun M N => by simp only [Matrix.mul_add, siteBilin_add, smul_add]
          map_smul' := fun r M => by
            simp only [RingHom.id_apply, Matrix.mul_smul, siteBilin_rsmul, smul_comm r] }
    have hc := phi_z.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hexp0 (coeffSite γ u z))
    have hval : phi_z (coeffSite γ u z • axisMat b) =
        (coeffSite γ u z ^ 2) • siteBilin z z (V0 μ * (axisMat b * axisMat b)) := by
      rw [map_smul]
      simp only [phi_z, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        smul_smul, sq]
    rw [hval] at hc
    exact hc
  have hsum := (HasDerivAt.fun_sum (u := univ) (fun e _ => hedge e)).add
    (HasDerivAt.fun_sum (u := univ) (fun z _ => hsite z))
  exact toDiagCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hsum

theorem B_axis_zero_eq_delta (β t t' U_int μ γ : ℝ) (b : Bool) (u : Label L → ℝ) :
    B_axis (L := L) β t t' U_int μ γ b u 0 =
      δ (axisEmbed b u) (K_diag (L := L) β t t' U_int μ γ) 0 := by
  have h1 := hasDerivAt_K_diag_axis β t t' U_int μ γ b u 0
  have h2 := hasDerivAt_line (K_diag_smooth (L := L) β t t' U_int μ γ) (axisEmbed b u) 0
  rw [zero_smul] at h2
  exact h1.unique h2

/-- Uniform `ε`-independent bound on the second-derivative contact operator `K2_axis` (Eq. (6)/(8)):
`‖K2_axis‖ ≤ 36 * β * J * ∑ l, (u l)^2` whenever `0 ≤ γ ≤ 1`, `|t| ≤ J`, `|t'| ≤ J γ^4`, `|μ| ≤ J γ^4`. -/
theorem norm_K2_axis_le {β t t' U_int μ γ J : ℝ}
    (hβ : 0 ≤ β) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ht : |t| ≤ J) (ht' : |t'| ≤ J * γ ^ 4) (hμ : |μ| ≤ J * γ ^ 4)
    (b : Bool) (u : Label L → ℝ) :
    ‖K2_axis (L := L) β t t' U_int μ γ b u‖ ≤ 36 * β * J * ∑ l : Label L, u l ^ 2 := by
  have hJ : 0 ≤ J := (abs_nonneg t).trans ht
  have hq : ‖(-1 / 4 : ℂ)‖ = 1 / 4 := by
    rw [show (-1 / 4 : ℂ) = ((-1 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
    norm_num
  have hγ2_le : γ ^ 2 ≤ 1 := by nlinarith
  have hγ4_le : γ ^ 4 ≤ 1 := by
    have : γ ^ 4 = (γ ^ 2) ^ 2 := by ring
    rw [this]; nlinarith
  apply (norm_toDiag_le β t t' U_int μ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hβ]
  have hcore :
      ‖(∑ e : Edge L, (coeffEdge γ u e ^ 2) •
        (siteBilin (L := L) e.1 (e.1 + disp e.2) (L0 t t' e.2 * (axisMat b * axisMat b)) +
         (siteBilin (L := L) e.1 (e.1 + disp e.2) (L0 t t' e.2 * (axisMat b * axisMat b)))ᴴ)) +
       (∑ z : Cell L, (coeffSite γ u z ^ 2) •
        siteBilin (L := L) z z (V0 μ * (axisMat b * axisMat b)))‖ ≤
      36 * J * ∑ l : Label L, u l ^ 2 := by
    have hedge_le (e : Edge L) :
        ‖(coeffEdge γ u e ^ 2) •
          (siteBilin (L := L) e.1 (e.1 + disp e.2) (L0 t t' e.2 * (axisMat b * axisMat b)) +
           (siteBilin (L := L) e.1 (e.1 + disp e.2) (L0 t t' e.2 * (axisMat b * axisMat b)))ᴴ)‖ ≤
        if e.2.1 then 16 * J * u (e.1, none) ^ 2 + 4 * J * u (e.1, some e.2) ^ 2
        else 2 * J * u (e.1, some e.2) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), axisMat_sq,
        Matrix.mul_smul, Matrix.mul_one]
      have hsb : ‖siteBilin (L := L) e.1 (e.1 + disp e.2) ((-1 / 4 : ℂ) • L0 t t' e.2) +
          (siteBilin (L := L) e.1 (e.1 + disp e.2) ((-1 / 4 : ℂ) • L0 t t' e.2))ᴴ‖ ≤
          2 * ‖L0 t t' e.2‖ := by
        apply (norm_add_le _ _).trans
        rw [← Matrix.star_eq_conjTranspose, norm_star]
        have h1 := norm_siteBilin_le (L := L) e.1 (e.1 + disp e.2) ((-1 / 4 : ℂ) • L0 t t' e.2)
        rw [norm_smul, hq] at h1
        linarith
      cases hd : e.2.1
      · simp only [Bool.false_eq_true, ite_false, coeffEdge, hd]
        have hL0 : ‖L0 t t' e.2‖ ≤ J := norm_L0_le ht (ht'.trans (by nlinarith)) e.2
        have hsb' : ‖siteBilin (L := L) e.1 (e.1 + disp e.2) ((-1 / 4 : ℂ) • L0 t t' e.2) +
            (siteBilin (L := L) e.1 (e.1 + disp e.2) ((-1 / 4 : ℂ) • L0 t t' e.2))ᴴ‖ ≤ 2 * J := by
          linarith
        have := mul_le_mul_of_nonneg_left hsb' (sq_nonneg (u (e.1, some e.2)))
        linarith
      · simp only [ite_true, coeffEdge, hd]
        have hL0 : ‖L0 t t' e.2‖ ≤ J * γ ^ 4 := by
          unfold L0
          simp only [hd, ite_true, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
          calc |t'| * ‖σz‖ ≤ |t'| * 1 := mul_le_mul_of_nonneg_left norm_σz_le_one (abs_nonneg _)
            _ = |t'| := mul_one _
            _ ≤ J * γ ^ 4 := ht'
        have hsq : (2 * γ⁻¹ * u (e.1, none) + u (e.1, some e.2)) ^ 2 ≤
            8 * (γ⁻¹) ^ 2 * u (e.1, none) ^ 2 + 2 * u (e.1, some e.2) ^ 2 := by
          nlinarith [sq_nonneg (2 * γ⁻¹ * u (e.1, none) - u (e.1, some e.2))]
        have hprod :
            (2 * γ⁻¹ * u (e.1, none) + u (e.1, some e.2)) ^ 2 * (2 * (J * γ ^ 4)) ≤
            16 * J * u (e.1, none) ^ 2 + 4 * J * u (e.1, some e.2) ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ 2 * (J * γ ^ 4))
          have hg2 : (γ⁻¹) ^ 2 * γ ^ 4 = γ ^ 2 := by
            by_cases hγz : γ = 0
            · subst hγz; simp
            · field_simp
          have h2 : (8 * (γ⁻¹) ^ 2 * u (e.1, none) ^ 2 + 2 * u (e.1, some e.2) ^ 2) *
              (2 * (J * γ ^ 4)) =
              16 * J * γ ^ 2 * u (e.1, none) ^ 2 + 4 * J * γ ^ 4 * u (e.1, some e.2) ^ 2 := by
            calc
              _ = 16 * J * ((γ⁻¹) ^ 2 * γ ^ 4) * u (e.1, none) ^ 2 +
                  4 * J * γ ^ 4 * u (e.1, some e.2) ^ 2 := by ring
              _ = _ := by rw [hg2]
          rw [h2] at h1
          have ha : 16 * J * γ ^ 2 * u (e.1, none) ^ 2 ≤ 16 * J * u (e.1, none) ^ 2 := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ2_le (by positivity : 0 ≤ 16 * J))
              (sq_nonneg (u (e.1, none)))
            linarith
          have hb : 4 * J * γ ^ 4 * u (e.1, some e.2) ^ 2 ≤ 4 * J * u (e.1, some e.2) ^ 2 := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ4_le (by positivity : 0 ≤ 4 * J))
              (sq_nonneg (u (e.1, some e.2)))
            linarith
          linarith
        have hsb' : ‖siteBilin (L := L) e.1 (e.1 + disp e.2) ((-1 / 4 : ℂ) • L0 t t' e.2) +
            (siteBilin (L := L) e.1 (e.1 + disp e.2) ((-1 / 4 : ℂ) • L0 t t' e.2))ᴴ‖ ≤
            2 * (J * γ ^ 4) := by linarith
        have hstep := mul_le_mul_of_nonneg_left hsb'
          (sq_nonneg (2 * γ⁻¹ * u (e.1, none) + u (e.1, some e.2)))
        linarith
    have hsite_le (z : Cell L) :
        ‖(coeffSite γ u z ^ 2) • siteBilin (L := L) z z (V0 μ * (axisMat b * axisMat b))‖ ≤
        4 * J * u (z, none) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), axisMat_sq,
        Matrix.mul_smul, Matrix.mul_one]
      have hsb : ‖siteBilin (L := L) z z ((-1 / 4 : ℂ) • V0 μ)‖ ≤ J * γ ^ 4 := by
        have h1 := norm_siteBilin_le (L := L) z z ((-1 / 4 : ℂ) • V0 μ)
        rw [norm_smul, hq] at h1
        linarith [norm_V0_le hμ]
      have hstep := mul_le_mul_of_nonneg_left hsb (sq_nonneg (coeffSite γ u z))
      have hsimp : coeffSite γ u z ^ 2 * (J * γ ^ 4) = 4 * J * γ ^ 2 * u (z, none) ^ 2 := by
        unfold coeffSite
        by_cases hγz : γ = 0
        · subst hγz; simp
        · field_simp; ring
      rw [hsimp] at hstep
      have ha : 4 * J * γ ^ 2 * u (z, none) ^ 2 ≤ 4 * J * u (z, none) ^ 2 := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ2_le (by positivity : 0 ≤ 4 * J))
          (sq_nonneg (u (z, none)))
        linarith
      linarith
    apply (norm_add_le _ _).trans
    have hE := (norm_sum_le (univ : Finset (Edge L)) _).trans (sum_le_sum fun e _ => hedge_le e)
    have hZ := (norm_sum_le (univ : Finset (Cell L)) _).trans (sum_le_sum fun z _ => hsite_le z)
    apply (add_le_add hE hZ).trans
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type (f := fun l : Label L => u l ^ 2),
      ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [Fintype.sum_prod_type (f := fun d : Dir =>
      if d.1 then 16 * J * u (z, none) ^ 2 + 4 * J * u (z, some d) ^ 2
      else 2 * J * u (z, some d) ^ 2)]
    simp only [Fintype.sum_option, Fintype.sum_bool, Fintype.sum_prod_type,
      Bool.false_eq_true, ite_true, ite_false]
    have h0 : 0 ≤ J * u (z, some (false, true)) ^ 2 := mul_nonneg hJ (sq_nonneg _)
    have h1 : 0 ≤ J * u (z, some (false, false)) ^ 2 := mul_nonneg hJ (sq_nonneg _)
    have h2 : 0 ≤ J * u (z, some (true, true)) ^ 2 := mul_nonneg hJ (sq_nonneg _)
    have h3 : 0 ≤ J * u (z, some (true, false)) ^ 2 := mul_nonneg hJ (sq_nonneg _)
    linarith
  have := mul_le_mul_of_nonneg_left hcore hβ
  linarith

/-- Uniform thermal gradient-current bound for the rescaled auxiliary source family (Eq. (8)).
Constant `Real.sqrt (72 * β * J)` is completely independent of `L, ε, γ`. -/
theorem qbpKernels_currents {β t t' U_int μ γ J : ℝ}
    (hβ : 0 ≤ β) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ht : |t| ≤ J) (ht' : |t'| ≤ J * γ ^ 4) (hμ : |μ| ≤ J * γ ^ 4) :
    (qbpKernels (K_diag (L := L) β t t' U_int μ γ)).Currents
      (Weak.fields L γ) (state (eig (L := L) β t t' U_int μ)) (Real.sqrt (72 * β * J)) := by
  have hγ_or : γ ≠ 0 ∨ (t' = 0 ∧ μ = 0) := by
    by_cases hγz : γ = 0
    · right
      subst hγz
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at ht' hμ
      exact ⟨abs_nonpos_iff.mp ht', abs_nonpos_iff.mp hμ⟩
    · exact Or.inl hγz
  let ev := eig (L := L) β t t' U_int μ
  let K := K_diag (L := L) β t t' U_int μ γ
  have hcur (b : Bool) :
      Current (Weak.fields L γ) (state ev) (Real.sqrt (72 * β * J))
        (fun l => phi K (axisBasis b l) 0) := by
    let X (l : Label L) : Op (FockL L) := δ (axisBasis b l) K 0
    have hphi_eq : (fun l => phi K (axisBasis b l) 0) = fun l => dress ev (X l) := by
      funext l
      exact phi_diag (K_diag_smooth β t t' U_int μ γ) (K_diag_herm β t t' U_int μ γ)
        (K_diag_zero β t t' U_int μ γ) (axisBasis b l)
    rw [hphi_eq]
    have hX_herm (l : Label L) : (X l).IsHermitian :=
      delta_herm (K_diag_smooth β t t' U_int μ γ) (K_diag_herm β t t' U_int μ γ) _ 0
    have hW_real (f : Cell L → ℂ) (hf : RealField f) :
        W (aug γ f) X = B_axis (L := L) β t t' U_int μ γ b (fun l => (aug γ f l).re) 0 := by
      rw [B_axis_zero_eq_delta]
      have hembed : axisEmbed b (fun l => (aug γ f l).re) =
          ∑ l : Label L, (aug γ f l).re • axisBasis b l := by
        cases b
        · exact dirA_eq_sum (aug γ f)
        · exact dirB_eq_sum (aug γ f)
      rw [hembed, delta_dir_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [delta_dir_smul]
      have hrf : RealField (aug γ f) := realField_d (Weak.fields L γ) hf
      exact (real_smul_eq_complex hrf l (X l)).symm
    have hzero_real (f : Cell L → ℂ) (hf : RealField f) :
        (state ev (K2_axis (L := L) β t t' U_int μ γ b (fun l => (aug γ f l).re))).re +
          duhamel ev (W (aug γ f) X) = 0 := by
      let u : Label L → ℝ := fun l => (aug γ f l).re
      have hconst : ∀ s : ℝ, partition K (s • axisEmbed b u) = partition K 0 := by
        intro s
        cases b
        · exact partition_K_diag_axisA_any β t t' U_int μ γ hγ_or hf s
        · exact partition_K_diag_axisB_any β t t' U_int μ γ hγ_or hf s
      let A (s : ℝ) := K (s • axisEmbed b u)
      let B (s : ℝ) := B_axis (L := L) β t t' U_int μ γ b u s
      have hdA (s : ℝ) : HasDerivAt A (B s) s := hasDerivAt_K_diag_axis β t t' U_int μ γ b u s
      have hdB : HasDerivAt B (K2_axis (L := L) β t t' U_int μ γ b u) 0 :=
        hasDerivAt_B_axis_zero β t t' U_int μ γ b u
      have hZ1 (s : ℝ) : HasDerivAt (fun r => trace (exp (A r))) (trace (B s * exp (A s))) s :=
        trace_exp_hasDeriv (hdA s) (K_diag_herm β t t' U_int μ γ _)
      have hZ1_zero (s : ℝ) : trace (B s * exp (A s)) = 0 := by
        have hc : (fun r => trace (exp (A r))) = fun _ => partition K 0 := funext hconst
        have h0 : HasDerivAt (fun r => trace (exp (A r))) 0 s := by
          rw [hc]; exact hasDerivAt_const s _
        exact (hZ1 s).unique h0
      have hZ2 : HasDerivAt (fun s => trace (B s * exp (A s)))
          (trace (K2_axis (L := L) β t t' U_int μ γ b u * exp (A 0) +
            B 0 * fderiv ℝ exp (A 0) (B 0))) 0 :=
        trace_exp_mixed (hdA 0) hdB
      have hZ2_zero :
          trace (K2_axis (L := L) β t t' U_int μ γ b u * exp (A 0) +
            B 0 * fderiv ℝ exp (A 0) (B 0)) = 0 := by
        have hc : (fun s => trace (B s * exp (A s))) = fun _ => 0 := funext hZ1_zero
        have h0 : HasDerivAt (fun s => trace (B s * exp (A s))) 0 0 := by
          rw [hc]; exact hasDerivAt_const 0 0
        exact hZ2.unique h0
      have hA0 : A 0 = Spectral.diag ev := by simp [A, K, K_diag_zero, ev]
      have hB0_herm : (B 0).IsHermitian := by
        rw [show B 0 = δ (axisEmbed b u) K 0 from B_axis_zero_eq_delta β t t' U_int μ γ b u]
        exact delta_herm (K_diag_smooth β t t' U_int μ γ) (K_diag_herm β t t' U_int μ γ) _ 0
      have hns := normalized_second ev hB0_herm (K2_axis (L := L) β t t' U_int μ γ b u)
      rw [← hA0, hZ2_zero, Complex.zero_re, zero_div] at hns
      rw [hW_real f hf]
      exact hns.symm
    let fRe (f : Cell L → ℂ) : Cell L → ℂ := fun z => ((f z).re : ℂ)
    let fIm (f : Cell L → ℂ) : Cell L → ℂ := fun z => ((f z).im : ℂ)
    have hfRe (f : Cell L → ℂ) : RealField (fRe f) := by unfold RealField; funext z; simp [fRe]
    have hfIm (f : Cell L → ℂ) : RealField (fIm f) := by unfold RealField; funext z; simp [fIm]
    have hfSplit (f : Cell L → ℂ) : f = fRe f + Complex.I • fIm f := by
      funext z
      simp only [fRe, fIm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm Complex.I]
      exact (Complex.re_add_im (f z)).symm
    let contactC (f : Cell L → ℂ) : ℝ :=
      (state ev (K2_axis (L := L) β t t' U_int μ γ b (fun l => (aug γ (fRe f) l).re))).re +
      (state ev (K2_axis (L := L) β t t' U_int μ γ b (fun l => (aug γ (fIm f) l).re))).re
    have hzero (f : Cell L → ℂ) :
        contactC f + duhamel ev (W ((Weak.fields L γ).d f) X) = 0 := by
      have hsplit : (Weak.fields L γ).d f =
          aug γ (fRe f) + Complex.I • aug γ (fIm f) := by
        conv_lhs => rw [hfSplit f]
        simp only [map_add, map_smul]
        rfl
      have hWsplit : W ((Weak.fields L γ).d f) X =
          W (aug γ (fRe f)) X + Complex.I • W (aug γ (fIm f)) X := by
        rw [hsplit, add_dir, smul_dir]
      have hA_herm : (W (aug γ (fRe f)) X).IsHermitian := by
        have hr : RealField (aug γ (fRe f)) := realField_d (Weak.fields L γ) (hfRe f)
        change (W (aug γ (fRe f)) X)ᴴ = W (aug γ (fRe f)) X
        rw [← star_dir _ hX_herm, hr]
      have hB_herm : (W (aug γ (fIm f)) X).IsHermitian := by
        have hr : RealField (aug γ (fIm f)) := realField_d (Weak.fields L γ) (hfIm f)
        change (W (aug γ (fIm f)) X)ᴴ = W (aug γ (fIm f)) X
        rw [← star_dir _ hX_herm, hr]
      rw [hWsplit, duhamel_add_I_smul ev hA_herm hB_herm]
      linarith [hzero_real (fRe f) (hfRe f), hzero_real (fIm f) (hfIm f)]
    have hbound (f : Cell L → ℂ) :
        -contactC f ≤ (36 * β * J) * sqL ((Weak.fields L γ).d f) := by
      have hterm (u : Label L → ℝ) :
          -(state ev (K2_axis (L := L) β t t' U_int μ γ b u)).re ≤
          36 * β * J * ∑ l : Label L, u l ^ 2 := by
        exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
          ((Thermal.contract _ (state_one ev) _).trans
            (norm_K2_axis_le hβ hγ0 hγ1 ht ht' hμ b u)))
      have hsq_eq :
          (∑ l : Label L, (aug γ (fRe f) l).re ^ 2) +
          (∑ l : Label L, (aug γ (fIm f) l).re ^ 2) = sqL ((Weak.fields L γ).d f) := by
        rw [← sum_add_distrib, sqL]
        refine sum_congr rfl fun l _ => ?_
        have hre : (aug γ (fRe f) l).re = (aug γ f l).re := by
          rcases l with ⟨z, _ | d⟩ <;> simp [aug, Links.d, fRe, Complex.mul_re]
        have him : (aug γ (fIm f) l).re = (aug γ f l).im := by
          rcases l with ⟨z, _ | d⟩ <;> simp [aug, Links.d, fIm, Complex.mul_re, Complex.mul_im]
        rw [hre, him, Complex.sq_norm, Complex.normSq_apply, sq, sq]
        rfl
      have h1 := hterm (fun l => (aug γ (fRe f) l).re)
      have h2 := hterm (fun l => (aug γ (fIm f) l).re)
      dsimp only [contactC]
      rw [← hsq_eq]
      linarith [h1, h2]
    have hcs := current_of_second ev (Weak.fields L γ) X contactC (36 * β * J) hzero hbound
    rwa [show 2 * (36 * β * J) = 72 * β * J by ring] at hcs
  exact ⟨hcur false, hcur true, hcur false, hcur true⟩

#print axioms K_diag_smooth
#print axioms partition_K_diag_even
#print axioms partition_K_diag_plane
#print axioms norm_K2_axis_le
#print axioms qbpKernels_currents

end GradientCurrents

end Hubbard.Ward.Weak
