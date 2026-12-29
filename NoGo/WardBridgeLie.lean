module

public import NoGo.WardBridgeTaylor
public import NoGo.WeakAxes
public import NoGo.ThermoForm

@[expose] public section

/-!
# Lie-algebra parameterization, site gauge action, and exact 2nd variations

Connects the matrix-exponential link parameterization `linkExp : Lie E → Config E`
with:
1. `WeakAxes` rays, loops, global Pauli rotations (`σz`, `σx`, `conjL`), and
   local SU(2) site gauge transformations `gaugeExp`.
2. Exact second-derivative identity for `partition H` in terms of `state` and
   `innerD` (`ThermoForm.response`).
3. Automatic derivation of `G.Response` and `Current` (`WardGibbs.current_of_second`)
   from real abelian gauge invariance and diagonal 2nd-derivative norm bounds,
   at arbitrary (not necessarily diagonal) Hermitian base points.
-/

noncomputable section
namespace Hubbard.Ward

open scoped ContDiff Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Spectral TraceJet Geometry Matrix NormedSpace Finset

section LieCoords
variable {E V : Type} [Fintype E] [DecidableEq E]

/-- Real `su(2)` coordinates `(θ_x, θ_y, θ_z)` on each oriented link. -/
abbrev Lie (E : Type) := E → Fin 3 → ℝ

def su2 (v : Fin 3 → ℝ) : M₂ := v 0 • ax + v 1 • ay + v 2 • az

def su2CLM : (Fin 3 → ℝ) →L[ℝ] M₂ :=
  ({ toFun := su2
     map_add' := fun u v => by
       simp only [su2, Pi.add_apply, add_smul]
       abel
     map_smul' := fun r v => by
       simp only [su2, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul, RingHom.id_apply] } :
    (Fin 3 → ℝ) →ₗ[ℝ] M₂).toContinuousLinearMap

theorem su2CLM_apply (v : Fin 3 → ℝ) : su2CLM v = su2 v := rfl

theorem su2_star (v : Fin 3 → ℝ) : star (su2 v) = -su2 v := by
  simp only [su2, star_add, star_smul, star_trivial, axes_star.1, axes_star.2.1,
    axes_star.2.2, smul_neg]
  abel

theorem su2_q (v : Fin 3 → ℝ) : Quaternionic (su2 v) :=
  ((axes_q.1.smul _).add (axes_q.2.1.smul _)).add (axes_q.2.2.smul _)

theorem su2_zero : su2 0 = 0 := by simp [su2]

theorem su2_smul (r : ℝ) (v : Fin 3 → ℝ) : su2 (r • v) = r • su2 v :=
  su2CLM.map_smul r v

theorem su2_add (u v : Fin 3 → ℝ) : su2 (u + v) = su2 u + su2 v :=
  su2CLM.map_add u v

theorem su2_neg (v : Fin 3 → ℝ) : su2 (-v) = -su2 v :=
  su2CLM.map_neg v

/-- Exponential link configuration `e ↦ exp(su2(θ e)) ∈ SU(2)`. -/
def linkExp (θ : Lie E) : Config E := fun e => NormedSpace.exp (su2 (θ e))

omit [Fintype E] [DecidableEq E] in
theorem linkExp_zero : linkExp (E := E) 0 = 1 := by
  funext e
  simp [linkExp, su2_zero]

omit [Fintype E] [DecidableEq E] in
theorem linkExp_unitary (θ : Lie E) (e : E) :
    star (linkExp θ e) * linkExp θ e = 1 := by
  simpa [linkExp, ray] using ray_unit (su2 (θ e)) (su2_star (θ e)) 1

omit [Fintype E] [DecidableEq E] in
theorem linkExp_quaternionic (θ : Lie E) : QuaternionicL (linkExp θ) :=
  fun e => (su2_q (θ e)).exp

theorem contDiff_linkExp : ContDiff ℝ ∞ (linkExp (E := E)) := by
  rw [contDiff_pi]
  intro e
  have hlin : ContDiff ℝ ∞ (fun θ : Lie E => su2 (θ e)) :=
    su2CLM.contDiff.comp (contDiff_apply ℝ (fun _ : E => Fin 3 → ℝ) e)
  rw [contDiff_iff_contDiffAt]
  intro θ
  exact (exp_analytic (𝕂 := ℝ) (su2 (θ e))).contDiffAt.comp θ hlin.contDiffAt

/-- Single-edge coordinate basis vectors in `Lie E` along `ax`, `ay`, `az`. -/
def dirX (e : E) : Lie E := fun e' i => if e' = e ∧ i = 0 then 1 else 0
def dirY (e : E) : Lie E := fun e' i => if e' = e ∧ i = 1 then 1 else 0
def dirZ (e : E) : Lie E := fun e' i => if e' = e ∧ i = 2 then 1 else 0

theorem lin_dirX_apply (a : E → ℝ) (e : E) (i : Fin 3) :
    lin dirX a e i = if i = 0 then a e else 0 := by
  simp only [lin, dirX, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hi : i = 0
  · simp [hi]
  · simp [hi]

theorem lin_dirY_apply (b : E → ℝ) (e : E) (i : Fin 3) :
    lin dirY b e i = if i = 1 then b e else 0 := by
  simp only [lin, dirY, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hi : i = 1
  · simp [hi]
  · simp [hi]

theorem lin_dirZ_apply (c : E → ℝ) (e : E) (i : Fin 3) :
    lin dirZ c e i = if i = 2 then c e else 0 := by
  simp only [lin, dirZ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hi : i = 2
  · simp [hi]
  · simp [hi]

theorem su2_linRe_dirX (a : E → ℂ) (e : E) :
    su2 (linRe dirX a e) = (a e).re • ax := by
  simp [su2, linRe, lin_dirX_apply]

theorem su2_linRe_dirY (b : E → ℂ) (e : E) :
    su2 (linRe dirY b e) = (b e).re • ay := by
  simp [su2, linRe, lin_dirY_apply]

theorem su2_linRe_dirZ (h : E → ℂ) (e : E) :
    su2 (linRe dirZ h e) = charge h e := by
  simp [su2, linRe, lin_dirZ_apply, charge]

theorem su2_linRe_dirXY (a b : E → ℂ) (e : E) :
    su2 ((linRe dirX a + linRe dirY b) e) = plane (a e).re (b e).re := by
  rw [Pi.add_apply, su2_add, su2_linRe_dirX, su2_linRe_dirY, plane]

theorem su2_linRe_dirXY_sub (a b : E → ℂ) (e : E) :
    su2 ((linRe dirX a - linRe dirY b) e) = plane (a e).re (-(b e).re) := by
  rw [Pi.sub_apply, sub_eq_add_neg, su2_add, su2_neg, su2_linRe_dirX, su2_linRe_dirY,
    plane, neg_smul]

theorem linkExp_ray_z (h : E → ℂ) (t : ℝ) :
    linkExp (t • linRe dirZ h) = ray (charge h) t := by
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  funext e
  rw [linkExp, ray, Pi.coe_exp, Pi.smul_apply, Pi.smul_apply, su2_smul, su2_linRe_dirZ]

theorem linkExp_plane_diff (G : Links V E) (f g : V → ℂ) (t : ℝ) :
    linkExp (t • (linRe dirX (G.d f) + linRe dirY (G.d g))) =
      ray (rightAxis G f g - leftAxis G f g) t := by
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  funext e
  rw [linkExp, ray, Pi.coe_exp, Pi.smul_apply, Pi.smul_apply, su2_smul, su2_linRe_dirXY]
  congr 2
  simp only [Pi.sub_apply, rightAxis, leftAxis, sourceAt, Links.d, Complex.sub_re, plane,
    sub_smul]
  abel

theorem linkExp_plane_diff_neg (G : Links V E) (f g : V → ℂ) (t : ℝ) :
    linkExp (t • (linRe dirX (G.d f) - linRe dirY (G.d g))) =
      ray (rightAxis G f (-g) - leftAxis G f (-g)) t := by
  have hd : G.d (-g) = -G.d g := by
    funext e; simp [Links.d]; ring
  have h1 : linRe dirX (G.d f) - linRe dirY (G.d g) =
      linRe dirX (G.d f) + linRe dirY (G.d (-g)) := by
    funext e i
    simp only [Pi.sub_apply, Pi.add_apply, linRe, lin_dirX_apply, lin_dirY_apply, hd,
      Pi.neg_apply, Complex.neg_re]
    fin_cases i <;> simp
  rw [h1, linkExp_plane_diff]

end LieCoords

section PauliAndGauge
variable {E V : Type} [Fintype E] [DecidableEq E]

theorem rot_σz_ax : σz * ax * σz = -ax := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [σz, ax]

theorem rot_σz_ay : σz * ay * σz = -ay := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [σz, ay]

theorem rot_σz_az : σz * az * σz = az := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [σz, az]

theorem rot_σx_az : σx * az * σx = -az := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [σx, az] <;> ring

theorem bar_az : bar az = -az := by
  ext i j
  simp only [bar_apply, Matrix.neg_apply]
  fin_cases i <;> fin_cases j <;> simp [az] <;> ring

theorem rot_exp_matrix {s : M₂} (hs : s * s = 1) (A : M₂) :
    s * NormedSpace.exp A * s = NormedSpace.exp (s * A * s) := by
  let u : M₂ˣ := ⟨s, s, hs, hs⟩
  exact (Matrix.exp_units_conj u A).symm

theorem rot_σz_linkExp_xy (a b : E → ℂ) (t : ℝ) :
    rot σz (linkExp (t • (linRe dirX a + linRe dirY b))) =
      linkExp ((-t) • (linRe dirX a + linRe dirY b)) := by
  funext e
  simp only [rot, linkExp, Pi.smul_apply, su2_smul, su2_linRe_dirXY, plane,
    rot_exp_matrix z_sq]
  congr 1
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, rot_σz_ax, rot_σz_ay]
  module

theorem rot_σz_linkExp_xy_sub (a b : E → ℂ) (t : ℝ) :
    rot σz (linkExp (t • (linRe dirX a - linRe dirY b))) =
      linkExp ((-t) • (linRe dirX a - linRe dirY b)) := by
  funext e
  simp only [rot, linkExp, Pi.smul_apply, su2_smul, su2_linRe_dirXY_sub, plane,
    rot_exp_matrix z_sq]
  congr 1
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, rot_σz_ax, rot_σz_ay]
  module

omit [DecidableEq E] in
theorem rot_σx_ray_z (h : E → ℂ) (t : ℝ) :
    rot σx (ray (charge h) t) = ray (charge h) (-t) := by
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  funext e
  simp only [rot, ray, Pi.coe_exp, Pi.smul_apply, Pi.neg_apply, charge, rot_exp_matrix x_sq,
    smul_mul_assoc, mul_smul_comm, rot_σx_az, smul_neg, neg_smul]

omit [DecidableEq E] in
theorem conjL_ray_z (h : E → ℂ) (t : ℝ) :
    conjL (ray (charge h) t) = ray (charge h) (-t) := by
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  funext e
  simp only [conjL, ray, Pi.coe_exp, Pi.smul_apply, Pi.neg_apply, charge, bar_exp, bar_smul,
    bar_az, smul_neg, neg_smul]

/-- Local SU(2) site gauge transformation acting on link matrices `U : Config E`. -/
def gaugeExp (G : Links V E) (F : V → Fin 3 → ℝ) (U : Config E) : Config E :=
  fun e => NormedSpace.exp (su2 (F (G.tail e))) * U e * NormedSpace.exp (-su2 (F (G.head e)))

theorem loop_eq_gaugeExp (G : Links V E) (f g : V → ℂ) (t : ℝ) :
    loop (leftAxis G f g) (rightAxis G f g) t =
      gaugeExp G (fun v i => if i = 0 then t * (f v).re else if i = 1 then t * (g v).re else 0)
        (linkExp (t • (linRe dirX (G.d f) + linRe dirY (G.d g)))) := by
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  rw [linkExp_plane_diff]
  funext e
  have hsu (v : V) :
      su2 (fun i => if i = 0 then t * (f v).re else if i = 1 then t * (g v).re else 0) =
        t • sourceAt f g v := by
    simp only [su2, sourceAt, plane, smul_add, smul_smul]
    simp
  simp only [loop, gaugeExp, Pi.mul_apply, ray, Pi.coe_exp, Pi.smul_apply, Pi.neg_apply,
    leftAxis, rightAxis, hsu, smul_neg]

theorem pureX_eq_gaugeExp (G : Links V E) (f : V → ℂ) (t : ℝ) :
    linkExp (t • linRe dirX (G.d f)) =
      gaugeExp G (fun v i => if i = 0 then -(t * (f v).re) else 0) 1 := by
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  funext e
  have hsu (v : V) :
      su2 (fun i => if i = 0 then -(t * (f v).re) else 0) = (-(t * (f v).re)) • ax := by
    simp [su2]
  simp only [linkExp, gaugeExp, Pi.smul_apply, Pi.one_apply, mul_one, su2_smul,
    su2_linRe_dirX, hsu, ← neg_smul, neg_neg]
  rw [← NormedSpace.exp_add_of_commute (((Commute.refl ax).smul_left _).smul_right _),
    ← add_smul, smul_smul]
  congr 1
  simp only [Links.d, Complex.sub_re]
  ring_nf

theorem pureY_eq_gaugeExp (G : Links V E) (g : V → ℂ) (t : ℝ) :
    linkExp (t • linRe dirY (G.d g)) =
      gaugeExp G (fun v i => if i = 1 then -(t * (g v).re) else 0) 1 := by
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  funext e
  have hsu (v : V) :
      su2 (fun i => if i = 1 then -(t * (g v).re) else 0) = (-(t * (g v).re)) • ay := by
    simp [su2]
  simp only [linkExp, gaugeExp, Pi.smul_apply, Pi.one_apply, mul_one, su2_smul,
    su2_linRe_dirY, hsu, ← neg_smul, neg_neg]
  rw [← NormedSpace.exp_add_of_commute (((Commute.refl ay).smul_left _).smul_right _),
    ← add_smul, smul_smul]
  congr 1
  simp only [Links.d, Complex.sub_re]
  ring_nf

omit [DecidableEq E] in
theorem ray_z_shift_eq_gaugeExp (G : Links V E) (h : E → ℂ) (f : V → ℂ) (t : ℝ) :
    ray (charge (h + G.d f)) t =
      gaugeExp G (fun v i => if i = 2 then -(t * (f v).re) else 0) (ray (charge h) t) := by
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  funext e
  have hsu (v : V) :
      su2 (fun i => if i = 2 then -(t * (f v).re) else 0) = (-(t * (f v).re)) • az := by
    simp [su2]
  simp only [gaugeExp, ray, Pi.coe_exp, Pi.smul_apply, charge, hsu, ← neg_smul, neg_neg, smul_smul]
  rw [← NormedSpace.exp_add_of_commute (((Commute.refl az).smul_left _).smul_right _),
    ← NormedSpace.exp_add_of_commute
      ((((Commute.refl az).smul_left _).add_left ((Commute.refl az).smul_left _)).smul_right _)]
  simp only [← add_smul, Pi.add_apply, Complex.add_re, Links.d, Complex.sub_re]
  congr 1
  ring

end PauliAndGauge

section SecondVariation
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ι E V : Type} [Fintype ι] [DecidableEq ι] [Fintype E]

theorem delta_partition_eq {H : X → Op ι} (hd : ContDiff ℝ ∞ H)
    (hH : ∀ y, (H y).IsHermitian) (u y : X) :
    δ u (partition H) y = trace (δ u H y * rho H y) := by
  unfold partition
  rw [delta_trace u (smooth_rho hd)]
  dsimp only
  have ha : δ u (rho H) y = fderiv ℝ NormedSpace.exp (H y) (δ u H y) := by
    rw [δ, rho, ((exp_differentiable (H y)).comp y
      (hd.differentiable (by simp) y).hasFDerivAt).fderiv]
    rfl
  rw [ha, trace_dexp (hH y), rho, Function.comp_apply]

theorem trace_mul_dexp_diag (k : ι → ℝ) (A B : Op ι) :
    trace (A * fderiv ℝ NormedSpace.exp (Spectral.diag k) B) / (Z k : ℂ) = innerD k A B := by
  simp only [trace, Matrix.diag_apply, Matrix.mul_apply, frechet_exp, innerD,
    sum_div, Complex.ofReal_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [quotient_symm (k j) (k i)]
  ring

theorem second_partition_diag {H : X → Op ι} (hd : ContDiff ℝ ∞ H)
    (hH : ∀ y, (H y).IsHermitian) {k : ι → ℝ} {x : X} (hdiag : H x = Spectral.diag k)
    (u v : X) :
    δ v (δ u (partition H)) x / (Z k : ℂ) =
      state k (δ v (δ u H) x) + innerD k (δ u H x) (δ v H x) := by
  have h1 : δ u (partition H) = fun y => trace ((δ u H * rho H) y) :=
    funext (delta_partition_eq hd hH u)
  rw [h1, delta_trace v (F := δ u H * rho H) ((smooth hd u).mul (smooth_rho hd))]
  dsimp only
  rw [delta_mul v (smooth hd u) (smooth_rho hd), Pi.add_apply, Pi.mul_apply, Pi.mul_apply]
  have ha : δ v (rho H) x = fderiv ℝ NormedSpace.exp (H x) (δ v H x) := by
    rw [δ, rho, ((exp_differentiable (H x)).comp x
      (hd.differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl
  rw [ha, rho, Function.comp_apply, hdiag, trace_add, add_div, normalized, trace_mul_dexp_diag]

omit [DecidableEq ι] in
theorem state_hermitian_re (k : ι → ℝ) {A : Op ι} (hA : A.IsHermitian) :
    ((state k A).re : ℂ) = state k A := by
  have him : (state k A).im = 0 := by
    rw [state_apply, Complex.im_sum]
    refine sum_eq_zero fun i _ => ?_
    have hdiag : (A i i).im = 0 := by
      have he : star (A i i) = A i i := by
        have h := congrFun (congrFun hA.eq i) i
        simpa [Matrix.conjTranspose_apply] using h
      have hi := congrArg Complex.im he
      rw [Complex.star_def, Complex.conj_im] at hi
      linarith
    simp [Complex.mul_im, hdiag]
  exact Complex.ext rfl him.symm

/-- When cross-edge second derivatives of `H` along `dir` vanish at `x`,
the real second variation of `partition H / Z` equals `-Spectral.response`. -/
theorem second_partition_response {H : X → Op ι} (hd : ContDiff ℝ ∞ H)
    (hH : ∀ y, (H y).IsHermitian) {k : ι → ℝ} {x : X} (hdiag : H x = Spectral.diag k)
    (dir : E → X)
    (hloc : ∀ e₁ e₂, e₁ ≠ e₂ → δ (dir e₂) (δ (dir e₁) H) x = 0)
    (a b : E → ℝ) :
    δ (lin dir b) (δ (lin dir a) (partition H)) x / (Z k : ℂ) =
      -Spectral.response k (fun e => δ (dir e) H x) (fun e => δ (dir e) (δ (dir e) H) x)
        (ofReal a) (ofReal b) := by
  rw [second_partition_diag hd hH hdiag]
  have h1 (c : E → ℝ) : δ (lin dir c) H x = W (ofReal c) (fun e => δ (dir e) H x) := by
    simp only [lin, delta_sum_dir, delta_smul_dir, Pi.smul_apply, W, ofReal]
    rfl
  have h2 : δ (lin dir b) (δ (lin dir a) H) x =
      ∑ e, (a e * b e) • δ (dir e) (δ (dir e) H) x := by
    have hinner : δ (lin dir a) H = fun y => ∑ e₁, a e₁ • δ (dir e₁) H y := by
      funext y
      simp only [lin, delta_sum_dir, delta_smul_dir, Pi.smul_apply]
    rw [hinner, delta_sum_fun univ (lin dir b)
      (fun e₁ _ => (smooth hd (dir e₁)).const_smul (a e₁)) x]
    refine sum_congr rfl fun e₁ _ => ?_
    rw [delta_scale_fun, lin, delta_sum_dir,
      Finset.sum_eq_single e₁
        (fun e₂ _ hne => by
          rw [delta_smul_dir, Pi.smul_apply, hloc e₁ e₂ hne.symm, smul_zero])
        (fun h => absurd (mem_univ e₁) h),
      delta_smul_dir, Pi.smul_apply, smul_smul]
  rw [h1 a, h1 b, h2]
  change state k (∑ e, (a e * b e) • δ (dir e) (δ (dir e) H) x) +
      innerD k (W (ofReal a) (fun e => δ (dir e) H x))
        (W (ofReal b) (fun e => δ (dir e) H x)) =
    -(-((∑ e, (ofReal a e * ofReal b e) *
        ((state k (δ (dir e) (δ (dir e) H) x)).re : ℂ)) +
      innerD k (W (ofReal a) (fun e => δ (dir e) H x))
        (W (ofReal b) (fun e => δ (dir e) H x))))
  rw [neg_neg, map_sum]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  have hT : (δ (dir e) (δ (dir e) H) x).IsHermitian :=
    isHermitian_delta (smooth hd (dir e)) (isHermitian_delta hd hH (dir e)) (dir e) x
  have hsmul : (a e * b e) • δ (dir e) (δ (dir e) H) x =
      ((a e * b e : ℝ) : ℂ) • δ (dir e) (δ (dir e) H) x := rfl
  rw [hsmul, map_smul, smul_eq_mul, state_hermitian_re k hT]
  simp only [ofReal, Complex.ofReal_mul]

/-- Complex-gradient vanishing of a symmetric bilinear form from real-gradient
vanishing on its diagonal. -/
theorem diag_zero_of_real (G : Links V E) (R : Form E)
    (hsymm : ∀ a b, R a b = R b a)
    (hreal : ∀ f, RealField f → R (G.d f) (G.d f) = 0) (f : V → ℂ) :
    R (G.d f) (star (G.d f)) = 0 := by
  let u : V → ℂ := fun v => ((f v).re : ℂ)
  let v : V → ℂ := fun v => ((f v).im : ℂ)
  have hu : RealField u := by unfold RealField; funext; simp [u]
  have hv : RealField v := by unfold RealField; funext; simp [v]
  have hdu : RealField (G.d u) := by
    unfold RealField at hu ⊢; rw [← G.d_star, hu]
  have hdv : RealField (G.d v) := by
    unfold RealField at hv ⊢; rw [← G.d_star, hv]
  have hf : f = u + Complex.I • v := by
    funext i
    simp only [u, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm Complex.I]
    exact (Complex.re_add_im _).symm
  have hdf : G.d f = G.d u + Complex.I • G.d v := by
    rw [hf]
    funext e
    simp only [Links.d, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hstar : star (G.d f) = G.d u + (-Complex.I) • G.d v := by
    rw [hdf, star_add, star_smul, hdu, hdv]
    simp
  rw [hstar, hdf]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hreal u hu, hreal v hv, hsymm (G.d v) (G.d u)]
  ring

/-- Automatic `Current` bound for `phi H (dir e) x` from real abelian
gauge invariance along `dir` and a uniform diagonal 2nd-derivative bound. -/
theorem current_of_gauge [Nonempty ι] (G : Links V E) {H : X → Op ι}
    (hd : ContDiff ℝ ∞ H) (hH : ∀ y, (H y).IsHermitian)
    {k : ι → ℝ} {x : X} (hdiag : H x = Spectral.diag k)
    (dir : E → X) {C : ℝ}
    (hloc : ∀ e₁ e₂, e₁ ≠ e₂ → δ (dir e₂) (δ (dir e₁) H) x = 0)
    (hbound : ∀ e, ‖δ (dir e) (δ (dir e) H) x‖ ≤ C)
    (hgauge : ∀ f, RealField f → δ (linRe dir (G.d f)) (δ (linRe dir (G.d f)) (partition H)) x = 0) :
    Current G.fields (state k) (Real.sqrt (2 * C)) (fun e => phi H (dir e) x) := by
  let Xop : E → Op ι := fun e => δ (dir e) H x
  let Top : E → Op ι := fun e => δ (dir e) (δ (dir e) H) x
  have hXh : ∀ e, (Xop e).IsHermitian := fun e => isHermitian_delta hd hH (dir e) x
  have hphi : (fun e => phi H (dir e) x) = fun e => dress k (Xop e) :=
    funext fun e => phi_diag hd hH hdiag (dir e)
  rw [hphi]
  refine current_of_second k G.fields Xop (fun f => contact k Top (G.d f)) C ?_ ?_
  · intro f
    have hreal : ∀ g, RealField g → Spectral.response k Xop Top (G.d g) (G.d g) = 0 := by
      intro g hg
      have hdg : RealField (G.d g) := by unfold RealField at hg ⊢; rw [← G.d_star, hg]
      have hs := second_partition_response hd hH hdiag dir hloc
        (fun e => (G.d g e).re) (fun e => (G.d g e).re)
      rw [ofReal_re hdg] at hs
      change δ (linRe dir (G.d g)) (δ (linRe dir (G.d g)) (partition H)) x / (Z k : ℂ) =
        -Spectral.response k Xop Top (G.d g) (G.d g) at hs
      rw [hgauge g hg, zero_div] at hs
      linear_combination hs
    have hz := diag_zero_of_real G (Spectral.response k Xop Top) (response_symm k Xop Top) hreal f
    rw [response_diag k Top hXh] at hz
    have hre := congrArg Complex.re hz
    simp only [Complex.ofReal_re, Complex.zero_re] at hre
    change contact k Top (G.d f) + duhamel k (W (G.d f) Xop) = 0
    linarith only [hre]
  · intro f
    exact contact_le k hbound (G.d f)

end SecondVariation

#print axioms contDiff_linkExp
#print axioms loop_eq_gaugeExp
#print axioms pureX_eq_gaugeExp
#print axioms ray_z_shift_eq_gaugeExp
#print axioms second_partition_response
#print axioms current_of_gauge

end Hubbard.Ward
