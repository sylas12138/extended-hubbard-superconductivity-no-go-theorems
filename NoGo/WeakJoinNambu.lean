module

public import NoGo.WeakJoinCAR
public import NoGo.WeakWard
public import NoGo.WeakCarrier
public import NoGo.ThermoHessian
public import Mathlib.Analysis.Analytic.Linear

@[expose] public section

/-!
# Exact square-torus Hubbard model, Nambu transform, and auxiliary orientation (§2)

We construct the spinful square-lattice Hubbard Hamiltonian on an even `L × L`
periodic torus with real nearest-neighbor hopping `t`, real diagonal hopping
`t'`, arbitrary finite onsite `U_int`, real centered chemical potential `μ`,
and physical Peierls phase `θ h_e` on *all* hopping links (including diagonals).

Using the exact Nambu particle-hole CAR automorphism `χ_z = (c_{z↑}, η_z c_{z↓}†)`
with bipartite sign `η_z = (-1)^(z_x + z_y)`, we prove:
1. Exact identification `H_phys = H_aux (ray (charge h) (-2 * θ)) 0`.
2. Exact local `SU(2)` unitary gauge equivalence
   `adjointBy (nambuUnitary F) (H_aux U F) = H_aux (fun e => exp (F x) * U e * exp (-F y)) 0`.
3. Exact `Geometry.Symmetries` (`AnalyticAt`, `rot σz`, `conjL`) of `W_link`.
4. Exact physical charge gauge invariance `Z_link (ray (charge (h + d f)) t) = Z_link (ray (charge h) t)`.
5. Exact evenness `Z_phys (-θ) = Z_phys θ` of the physical partition function.
-/

noncomputable section
namespace Hubbard.Ward.Weak

open Matrix Finset NormedSpace Spectral Geometry Torus
open scoped Matrix.Norms.L2Operator

section LatticeModes

variable (L : ℕ) [NeZero L]

/-- Explicit equivalence `ZMod L ≃ Fin L` for positive `L`. -/
def zmodFin : ZMod L ≃ Fin L where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun i := (i.val : ZMod L)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)

/-- Explicit bijection from spin-orbitals `Cell L × Fin 2` to `Fin (L * L * 2)`. -/
def modeEquiv : Cell L × Fin 2 ≃ Fin (L * L * 2) :=
  ((Equiv.prodCongr (zmodFin L) (zmodFin L)).trans finProdFinEquiv).prodCongr (Equiv.refl (Fin 2))
    |>.trans finProdFinEquiv

/-- Full Fock-space occupation basis on the `L × L` torus. -/
abbrev FockL (L : ℕ) := Fock (Fin (L * L * 2))

instance instNonemptyFockL : Nonempty (FockL L) := ⟨∅⟩

variable {L}

/-- Physical electron annihilation matrix `c_{z, s}` on the full Fock space. -/
def cPhys (z : Cell L) (s : Fin 2) : Op (FockL L) :=
  cOp (modeEquiv L (z, s))

theorem cPhys_car : CARFamily (fun p : Cell L × Fin 2 => cPhys (L := L) p.1 p.2) := by
  refine ⟨fun p q => concrete_car.aa _ _, fun p q => ?_⟩
  have h := concrete_car.adag (modeEquiv L p) (modeEquiv L q)
  simp only [(modeEquiv L).injective.eq_iff] at h
  exact h

theorem entryConj_cPhys (z : Cell L) (s : Fin 2) :
    entryConj (cPhys (L := L) z s) = cPhys (L := L) z s :=
  entryConj_cOp _

/-- Bipartite sign `η_z = (-1)^(z_x + z_y)` on the torus. -/
def bipSign (z : Cell L) : ℝ := (-1 : ℝ) ^ (z.1.val + z.2.val)

omit [NeZero L] in
theorem bipSign_sq (z : Cell L) : bipSign z * bipSign z = 1 := by
  rw [bipSign, ← pow_add, ← two_mul, pow_mul]
  norm_num

omit [NeZero L] in
theorem bipSign_sqC (z : Cell L) : (bipSign z : ℂ) * (bipSign z : ℂ) = 1 := by
  exact_mod_cast bipSign_sq z

theorem neg_one_pow_val_add_one (he : Even L) (a : ZMod L) :
    (-1 : ℝ) ^ (a + 1 : ZMod L).val = -((-1 : ℝ) ^ a.val) := by
  have hlt : a.val < L := a.val_lt
  have hL2 : 1 < L := by
    have hpos : 0 < L := NeZero.pos L
    rcases he with ⟨k, hk⟩
    omega
  have h1val : (1 : ZMod L).val = 1 := by
    simpa using ZMod.val_natCast_of_lt (a := 1) hL2
  have hval : (a + 1 : ZMod L).val = (a.val + 1) % L := by
    rw [ZMod.val_add, h1val]
  by_cases h : a.val + 1 < L
  · rw [hval, Nat.mod_eq_of_lt h, pow_succ]
    ring
  · have ha : a.val + 1 = L := by omega
    rw [hval, ha, Nat.mod_self, pow_zero]
    rcases he with ⟨k, hk⟩
    have hkpos : 1 ≤ k := by omega
    have haodd : a.val = 2 * (k - 1) + 1 := by omega
    rw [haodd, pow_succ, pow_mul]
    norm_num

theorem neg_one_pow_val_sub_one (he : Even L) (a : ZMod L) :
    (-1 : ℝ) ^ (a - 1 : ZMod L).val = -((-1 : ℝ) ^ a.val) := by
  have h := neg_one_pow_val_add_one he (a - 1)
  rw [sub_add_cancel] at h
  linarith

theorem bipSign_disp (he : Even L) (z : Cell L) (d : Dir) :
    bipSign (z + disp d) = if d.1 then bipSign z else -bipSign z := by
  have hx : ∀ w : Cell L, bipSign (w + step false) = -bipSign w := by
    intro w
    simp only [bipSign, step, Bool.false_eq_true, ite_false, Prod.fst_add, Prod.snd_add,
      add_zero, pow_add, neg_one_pow_val_add_one he]
    ring
  have hy : ∀ w : Cell L, bipSign (w + step true) = -bipSign w := by
    intro w
    simp only [bipSign, step, ite_true, Prod.fst_add, Prod.snd_add,
      add_zero, pow_add, neg_one_pow_val_add_one he]
    ring
  have hym : ∀ w : Cell L, bipSign (w + -step true) = -bipSign w := by
    intro w
    have h1 : (w + -step true).1 = w.1 := by simp [step]
    have h2 : (w + -step true).2 = w.2 - 1 := by simp [step, sub_eq_add_neg]
    rw [bipSign, h1, h2, pow_add, neg_one_pow_val_sub_one he, bipSign, pow_add]
    ring
  rcases d with ⟨_ | _, _ | _⟩
  · simp [disp, hx]
  · simp [disp, hy]
  · simp only [disp, Bool.false_eq_true, ite_true, ite_false, ← add_assoc, hy, hx, neg_neg]
  · simp only [disp, ite_true, ← add_assoc, hym, hx, neg_neg]

theorem neg_bipSign_mul_disp (he : Even L) (z : Cell L) (d : Dir) :
    -(bipSign z * bipSign (z + disp d)) = if d.1 then -1 else 1 := by
  rw [bipSign_disp he z d]
  cases d.1 <;> simp [bipSign_sq]

omit [NeZero L] in
theorem disp_ne_zero (hL : 2 ≤ L) (d : Dir) : disp (L := L) d ≠ 0 := by
  have h1 : (1 : ZMod L) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    have h1v : (1 : ZMod L).val = 1 := by
      simpa using ZMod.val_natCast_of_lt (a := 1) (by omega : 1 < L)
    rw [h1v, ZMod.val_zero] at this
    exact one_ne_zero this
  rcases d with ⟨_ | _, _ | _⟩
  · intro h
    have := congrArg Prod.fst h
    simp [disp, step] at this
    exact h1 this
  · intro h
    have := congrArg Prod.snd h
    simp [disp, step] at this
    exact h1 this
  · intro h
    have := congrArg Prod.fst h
    simp [disp, step] at this
    exact h1 this
  · intro h
    have := congrArg Prod.fst h
    simp [disp, step] at this
    exact h1 this

theorem tail_ne_head (hL : 2 ≤ L) (e : Edge L) :
    (square L).tail e ≠ (square L).head e := by
  intro h
  have : disp (L := L) e.2 = 0 := by
    simpa [square] using (eq_sub_of_add_eq' h.symm)
  exact disp_ne_zero hL e.2 this

end LatticeModes

section NambuOperators

variable {L : ℕ} [NeZero L]

/-- Nambu CAR doublet `χ_z = (c_{z↑}, η_z c_{z↓}†)` on the full Fock space. -/
def nambu : Cell L × Fin 2 → Op (FockL L)
  | (z, 0) => cPhys z 0
  | (z, 1) => (bipSign z : ℂ) • (cPhys z 1)ᴴ

theorem nambu_car : CARFamily (nambu (L := L)) := by
  have hc := cPhys_car (L := L)
  refine ⟨fun p q => ?_, fun p q => ?_⟩
  · rcases p with ⟨x, r⟩
    rcases q with ⟨y, s⟩
    fin_cases r <;> fin_cases s
    · exact hc.aa (x, 0) (y, 0)
    · simp only [nambu, mul_smul_comm, smul_mul_assoc, ← smul_add]
      have hne : (x, (0 : Fin 2)) ≠ (y, 1) := by simp
      have h := hc.adag (x, 0) (y, 1)
      simp only [hne, ite_false] at h
      rw [h, smul_zero]
    · simp only [nambu, mul_smul_comm, smul_mul_assoc, ← smul_add]
      have hne : (x, (1 : Fin 2)) ≠ (y, 0) := by simp
      have h := hc.dag_a (x, 1) (y, 0)
      simp only [hne, ite_false] at h
      rw [h, smul_zero]
    · simp only [nambu, mul_smul_comm, smul_mul_assoc, smul_smul]
      rw [mul_comm (bipSign y : ℂ), ← smul_add, hc.dag_dag (x, 1) (y, 1), smul_zero]
  · rcases p with ⟨x, r⟩
    rcases q with ⟨y, s⟩
    fin_cases r <;> fin_cases s
    · simpa [nambu] using hc.adag (x, 0) (y, 0)
    · simp only [nambu, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose,
        Complex.star_def, Complex.conj_ofReal, mul_smul_comm, smul_mul_assoc, ← smul_add]
      rw [hc.aa (x, 0) (y, 1), smul_zero]
      simp
    · simp only [nambu, mul_smul_comm, smul_mul_assoc, ← smul_add]
      rw [hc.dag_dag (x, 1) (y, 0), smul_zero]
      simp
    · simp only [nambu, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose,
        Complex.star_def, Complex.conj_ofReal, mul_smul_comm, smul_mul_assoc, smul_smul]
      rw [mul_comm (bipSign y : ℂ), ← smul_add, hc.dag_a (x, 1) (y, 1)]
      by_cases hxy : x = y
      · subst hxy
        simp [bipSign_sqC]
      · simp [hxy]

theorem entryConj_nambu (p : Cell L × Fin 2) :
    entryConj (nambu (L := L) p) = nambu (L := L) p := by
  rcases p with ⟨z, r⟩
  fin_cases r
  · exact entryConj_cPhys z 0
  · simp only [nambu, entryConj_smul, Complex.star_def, Complex.conj_ofReal,
      entryConj_conjTranspose, entryConj_cPhys]

/-- Site bilinear `∑ r s, M r s • χ_{x, r}† χ_{y, s}` in Nambu operators. -/
def siteBilin (x y : Cell L) (M : M₂) : Op (FockL L) :=
  ∑ r : Fin 2, ∑ s : Fin 2, M r s • ((nambu (x, r))ᴴ * nambu (y, s))

theorem siteBilin_add (x y : Cell L) (M N : M₂) :
    siteBilin x y (M + N) = siteBilin x y M + siteBilin x y N := by
  simp only [siteBilin, Matrix.add_apply, add_smul, sum_add_distrib]

theorem siteBilin_smul (x y : Cell L) (z : ℂ) (M : M₂) :
    siteBilin x y (z • M) = z • siteBilin x y M := by
  simp only [siteBilin, Matrix.smul_apply, smul_eq_mul, smul_sum, smul_smul]

theorem siteBilin_rsmul (x y : Cell L) (r : ℝ) (M : M₂) :
    siteBilin x y (r • M) = r • siteBilin x y M := by
  simp only [siteBilin, Matrix.smul_apply, smul_sum, smul_assoc]

theorem siteBilin_conjTranspose (x y : Cell L) (M : M₂) :
    (siteBilin x y M)ᴴ = siteBilin y x Mᴴ := by
  simp only [siteBilin, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by
    simp only [Matrix.conjTranspose_apply]

theorem entryConj_siteBilin (x y : Cell L) (M : M₂) :
    entryConj (siteBilin (L := L) x y M) = siteBilin (L := L) x y (bar M) := by
  simp only [siteBilin, entryConj_sum, entryConj_smul, entryConj_mul,
    entryConj_conjTranspose, entryConj_nambu, bar_apply]

theorem norm_entry_le_l2 {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℂ) (r s : κ) :
    ‖M r s‖ ≤ ‖M‖ := by
  have hproj (i : κ) : ‖Matrix.single i i (1 : ℂ)‖ = 1 := by
    let P : Matrix κ κ ℂ := Matrix.single i i 1
    have hPstar : star P = P := by
      ext a b
      simp only [P, Matrix.star_apply, Matrix.single_apply]
      by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb]
    have hPmul : P * P = P := by
      ext a b
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp only [P, Matrix.single_apply]
        by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb]
      · intro k _ hk
        simp [P, Matrix.single_apply, hk.symm]
      · intro h; exact absurd (mem_univ i) h
    have hPne : P ≠ 0 := by
      intro h
      have := congrArg (fun X : Matrix κ κ ℂ => X i i) h
      simp [P] at this
    have hsq : ‖P‖ * ‖P‖ = ‖P‖ := by
      have := CStarRing.norm_star_mul_self (x := P)
      rw [hPstar, hPmul] at this
      exact this.symm
    have hpos : 0 < ‖P‖ := norm_pos_iff.mpr hPne
    nlinarith
  have hunit : ‖Matrix.single r s (1 : ℂ)‖ = 1 := by
    let E : Matrix κ κ ℂ := Matrix.single r s 1
    have hEE : star E * E = Matrix.single s s 1 := by
      ext a b
      rw [Matrix.mul_apply, Finset.sum_eq_single r]
      · simp only [E, Matrix.star_apply, Matrix.single_apply]
        by_cases ha : s = a <;> by_cases hb : s = b <;> simp [ha, hb]
      · intro k _ hk
        simp [E, Matrix.star_apply, hk.symm]
      · intro h; exact absurd (mem_univ r) h
    have hsq : ‖E‖ * ‖E‖ = 1 := by
      rw [← CStarRing.norm_star_mul_self, hEE, hproj s]
    have hn : 0 ≤ ‖E‖ := norm_nonneg E
    nlinarith
  have hprod : Matrix.single r r (1 : ℂ) * M * Matrix.single s s (1 : ℂ) =
      M r s • Matrix.single r s (1 : ℂ) := by
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single s]
    · rw [Matrix.mul_apply, Finset.sum_eq_single r]
      · simp only [Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
        by_cases ha : r = a <;> by_cases hb : s = b <;> simp [ha, hb]
      · intro k _ hk; simp [hk.symm]
      · intro h; exact absurd (mem_univ r) h
    · intro k _ hk; simp [hk.symm]
    · intro h; exact absurd (mem_univ s) h
  have hle : ‖M r s • Matrix.single r s (1 : ℂ)‖ ≤
      ‖Matrix.single r r (1 : ℂ)‖ * ‖M‖ * ‖Matrix.single s s (1 : ℂ)‖ := by
    rw [← hprod]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  rw [norm_smul, hunit, hproj r, hproj s, mul_one, one_mul, mul_one] at hle
  exact hle

theorem norm_siteBilin_le (x y : Cell L) (M : M₂) :
    ‖siteBilin (L := L) x y M‖ ≤ 4 * ‖M‖ := by
  have hsum : ‖siteBilin (L := L) x y M‖ ≤ ∑ _r : Fin 2, ∑ _s : Fin 2, ‖M‖ := by
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun r _ => (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
    rw [norm_smul]
    calc
      ‖M r s‖ * ‖(nambu (L := L) (x, r))ᴴ * nambu (L := L) (y, s)‖
          ≤ ‖M‖ * 1 := mul_le_mul (norm_entry_le_l2 M r s) (nambu_car.norm_bilin_le_one _ _)
              (norm_nonneg _) (norm_nonneg _)
      _ = ‖M‖ := mul_one _
  exact hsum.trans (by simp; ring_nf; exact le_rfl)

/-- Embed a single `2 × 2` block `M` at site pair `(x, y)` inside `Matrix (Cell L × Fin 2)`. -/
def linkEmbed (x y : Cell L) (M : M₂) : Matrix (Cell L × Fin 2) (Cell L × Fin 2) ℂ :=
  Matrix.of fun p q => if p.1 = x ∧ q.1 = y then M p.2 q.2 else 0

/-- Embed a site-diagonal family `F : Cell L → M₂` inside `Matrix (Cell L × Fin 2)`. -/
def siteDiagEmbed (F : Cell L → M₂) : Matrix (Cell L × Fin 2) (Cell L × Fin 2) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then F p.1 p.2 q.2 else 0

theorem siteBilin_eq_quadGen (x y : Cell L) (M : M₂) :
    siteBilin (L := L) x y M = quadGen nambu (linkEmbed x y M) := by
  rw [quadGen, Fintype.sum_prod_type]
  have h1 :
      (∑ z : Cell L, ∑ r : Fin 2, ∑ q : Cell L × Fin 2,
        linkEmbed x y M (z, r) q • ((nambu (L := L) (z, r))ᴴ * nambu (L := L) q)) =
      ∑ r : Fin 2, ∑ q : Cell L × Fin 2,
        linkEmbed x y M (x, r) q • ((nambu (L := L) (x, r))ᴴ * nambu (L := L) q) := by
    rw [Finset.sum_eq_single x]
    · intro w _ hw
      refine sum_eq_zero fun r _ => sum_eq_zero fun q _ => ?_
      simp [linkEmbed, hw]
    · intro h; exact absurd (mem_univ x) h
  rw [h1, siteBilin]
  refine sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
  · refine sum_congr rfl fun s _ => ?_
    simp [linkEmbed]
  · intro z _ hz
    refine sum_eq_zero fun s _ => ?_
    simp [linkEmbed, hz]
  · intro h; exact absurd (mem_univ y) h

omit [NeZero L] in
theorem siteDiagEmbed_add (F G : Cell L → M₂) :
    siteDiagEmbed (F + G) = siteDiagEmbed F + siteDiagEmbed G := by
  ext ⟨x, r⟩ ⟨y, s⟩
  simp only [siteDiagEmbed, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> simp

omit [NeZero L] in
theorem siteDiagEmbed_neg (F : Cell L → M₂) :
    siteDiagEmbed (-F) = -siteDiagEmbed F := by
  ext ⟨x, r⟩ ⟨y, s⟩
  simp only [siteDiagEmbed, Matrix.of_apply, Matrix.neg_apply, Pi.neg_apply]
  split_ifs <;> simp

omit [NeZero L] in
theorem siteDiagEmbed_smul (c : ℝ) (F : Cell L → M₂) :
    siteDiagEmbed (c • F) = c • siteDiagEmbed F := by
  ext ⟨x, r⟩ ⟨y, s⟩
  simp only [siteDiagEmbed, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply]
  split_ifs <;> simp

omit [NeZero L] in
theorem siteDiagEmbed_one : siteDiagEmbed (fun _ : Cell L => (1 : M₂)) = 1 := by
  ext ⟨x, r⟩ ⟨y, s⟩
  simp only [siteDiagEmbed, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : x = y <;> simp [h]

theorem siteDiagEmbed_mul (F G : Cell L → M₂) :
    siteDiagEmbed (F * G) = siteDiagEmbed F * siteDiagEmbed G := by
  ext ⟨x, r⟩ ⟨y, s⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [siteDiagEmbed, Matrix.of_apply, Pi.mul_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [ite_true]
    rw [Finset.sum_eq_single x]
    · simp [Matrix.mul_apply]
    · intro z _ hz
      refine sum_eq_zero fun t _ => ?_
      simp [hz.symm]
    · intro h; exact absurd (mem_univ x) h
  · simp only [hxy, ite_false]
    symm
    refine sum_eq_zero fun z _ => sum_eq_zero fun t _ => ?_
    by_cases hxz : x = z
    · subst hxz; simp [hxy]
    · simp [hxz]

omit [NeZero L] in
theorem siteDiagEmbed_conjTranspose (F : Cell L → M₂) :
    (siteDiagEmbed F)ᴴ = siteDiagEmbed (fun z => (F z)ᴴ) := by
  ext ⟨x, r⟩ ⟨y, s⟩
  simp only [siteDiagEmbed, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h]

theorem siteDiagEmbed_exp (F : Cell L → M₂) :
    exp (siteDiagEmbed F) = siteDiagEmbed (fun z => exp (F z)) := by
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  let +nondep : NormedAlgebra ℚ (Cell L → M₂) := NormedAlgebra.restrictScalars ℚ ℝ (Cell L → M₂)
  let +nondep : NormedAlgebra ℚ (Matrix (Cell L × Fin 2) (Cell L × Fin 2) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Cell L × Fin 2) (Cell L × Fin 2) ℂ)
  let φ : (Cell L → M₂) →ₐ[ℝ] Matrix (Cell L × Fin 2) (Cell L × Fin 2) ℂ :=
    { toFun := siteDiagEmbed
      map_one' := siteDiagEmbed_one
      map_mul' := fun A B => siteDiagEmbed_mul A B
      map_zero' := by ext ⟨x, r⟩ ⟨y, s⟩; simp [siteDiagEmbed]
      map_add' := siteDiagEmbed_add
      commutes' := fun r => by
        change siteDiagEmbed (fun _ => algebraMap ℝ M₂ r) = algebraMap ℝ _ r
        ext ⟨x, i⟩ ⟨y, j⟩
        simp only [siteDiagEmbed, Matrix.of_apply, Algebra.algebraMap_eq_smul_one,
          Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq]
        by_cases h : x = y <;> simp [h] }
  have hc : Continuous φ := φ.toLinearMap.continuous_of_finiteDimensional
  have h : exp (φ F) = φ (exp F) := (map_exp (φ.restrictScalars ℚ) hc F).symm
  have hpi : exp F = fun z => exp (F z) := funext fun z => Pi.coe_exp F z
  rw [hpi] at h
  exact h

theorem siteDiagEmbed_mul_linkEmbed (A B : Cell L → M₂) (x y : Cell L) (M : M₂) :
    siteDiagEmbed A * linkEmbed x y M * siteDiagEmbed B =
      linkEmbed x y (A x * M * B y) := by
  ext ⟨u, r⟩ ⟨v, s⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hmid (z : Cell L) (t : Fin 2) :
      (siteDiagEmbed A * linkEmbed x y M) (u, r) (z, t) =
        if u = x ∧ z = y then (A x * M) r t else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases huz : u = x ∧ z = y
    · rcases huz with ⟨rfl, rfl⟩
      simp only [and_self, ite_true]
      rw [Finset.sum_eq_single u]
      · simp [siteDiagEmbed, linkEmbed, Matrix.mul_apply]
      · intro w _ hw
        refine sum_eq_zero fun k _ => ?_
        simp [siteDiagEmbed, linkEmbed, hw.symm]
      · intro h; exact absurd (mem_univ u) h
    · simp only [huz, ite_false]
      refine sum_eq_zero fun w _ => sum_eq_zero fun k _ => ?_
      by_cases huw : u = w
      · subst huw; simp [siteDiagEmbed, linkEmbed, huz]
      · simp [siteDiagEmbed, huw]
  simp_rw [hmid]
  by_cases huv : u = x ∧ v = y
  · rcases huv with ⟨rfl, rfl⟩
    rw [Finset.sum_eq_single v]
    · simp [siteDiagEmbed, linkEmbed, Matrix.mul_apply]
    · intro z _ hz
      refine sum_eq_zero fun t _ => ?_
      simp [siteDiagEmbed, hz]
    · intro h; exact absurd (mem_univ v) h
  · simp only [linkEmbed, Matrix.of_apply, huv, ite_false]
    refine sum_eq_zero fun z _ => sum_eq_zero fun t _ => ?_
    by_cases hzv : z = v
    · subst hzv; simp [siteDiagEmbed, huv]
    · simp [siteDiagEmbed, hzv]

/-- Local `SU(2)` unitary gauge transformation `exp (quadGen nambu (siteDiagEmbed F))`. -/
def nambuUnitary {F : Cell L → M₂} (hF : ∀ z, (F z)ᴴ = -F z) : unitary (Op (FockL L)) :=
  expUnitary (Q := quadGen nambu (siteDiagEmbed F)) (by
    have hM : siteDiagEmbed (fun z => (F z)ᴴ) = -siteDiagEmbed F := by
      rw [← siteDiagEmbed_neg]
      congr 1; funext z; exact hF z
    rw [quadGen_conjTranspose, siteDiagEmbed_conjTranspose, hM, quadGen_neg])

theorem adjointBy_nambu_siteBilin {F : Cell L → M₂} (hF : ∀ z, (F z)ᴴ = -F z)
    (x y : Cell L) (M : M₂) :
    adjointBy (nambuUnitary hF) (siteBilin (L := L) x y M) =
      siteBilin (L := L) x y (exp (F x) * M * exp (-F y)) := by
  have hM : (siteDiagEmbed F)ᴴ = -siteDiagEmbed F := by
    rw [siteDiagEmbed_conjTranspose, ← siteDiagEmbed_neg]
    congr 1; funext z; exact hF z
  rw [siteBilin_eq_quadGen, siteBilin_eq_quadGen]
  have h := nambu_car.adjointBy_quadGen hM (linkEmbed x y M)
  rw [siteDiagEmbed_exp, ← siteDiagEmbed_neg, siteDiagEmbed_exp,
    siteDiagEmbed_mul_linkEmbed] at h
  exact h

/-- Physical spin-resolved number operator `n_{z, s} = c_{z, s}† c_{z, s}`. -/
def physNum (z : Cell L) (s : Fin 2) : Op (FockL L) := (cPhys z s)ᴴ * cPhys z s

/-- Centered physical charge `n_z - 1 = n_{z↑} + n_{z↓} - 1`. -/
def physCharge (z : Cell L) : Op (FockL L) := physNum z 0 + physNum z 1 - 1

theorem physCharge_herm (z : Cell L) : (physCharge (L := L) z).IsHermitian := by
  simp [physCharge, physNum, Matrix.IsHermitian, Matrix.conjTranspose_mul]

theorem entryConj_physCharge (z : Cell L) :
    entryConj (physCharge (L := L) z) = physCharge (L := L) z := by
  simp [physCharge, physNum, entryConj_sub, entryConj_add, entryConj_mul,
    entryConj_conjTranspose, entryConj_cPhys, entryConj_one]

theorem physCharge_eq_siteBilin (z : Cell L) :
    physCharge (L := L) z = siteBilin (L := L) z z σz := by
  have hc := cPhys_car (L := L)
  have hdown : (nambu (L := L) (z, 1))ᴴ * nambu (L := L) (z, 1) = 1 - physNum z 1 := by
    simp only [nambu, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose,
      Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, smul_smul,
      bipSign_sqC, one_smul]
    exact eq_sub_of_add_eq (by simpa [physNum] using hc.adag (z, 1) (z, 1))
  simp only [siteBilin, Fin.sum_univ_two, σz, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, zero_smul, one_smul, neg_one_smul,
    add_zero, zero_add, hdown]
  change physNum z 0 + physNum z 1 - 1 = physNum z 0 + -(1 - physNum z 1)
  abel

theorem physCharge_sq_eq_nambu (z : Cell L) :
    physCharge (L := L) z * physCharge (L := L) z =
      1 - (siteBilin (L := L) z z 1 - 1) * (siteBilin (L := L) z z 1 - 1) := by
  let n0 := (nambu (L := L) (z, 0))ᴴ * nambu (L := L) (z, 0)
  let n1 := (nambu (L := L) (z, 1))ᴴ * nambu (L := L) (z, 1)
  have h0 : n0 * n0 = n0 := nambu_car.num_idem (z, 0)
  have h1 : n1 * n1 = n1 := nambu_car.num_idem (z, 1)
  have h01 : n0 * n1 = n1 * n0 := nambu_car.num_comm (z, 0) (z, 1)
  have hq : physCharge (L := L) z = n0 - n1 := by
    rw [physCharge_eq_siteBilin]
    simp only [siteBilin, Fin.sum_univ_two, σz, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, zero_smul, one_smul, neg_one_smul,
      add_zero, zero_add, n0, n1]
    abel
  have hN : siteBilin (L := L) z z 1 = n0 + n1 := by
    simp only [siteBilin, Fin.sum_univ_two, Matrix.one_apply, zero_ne_one, one_ne_zero,
      ite_true, ite_false, one_smul, zero_smul, add_zero, zero_add, n0, n1]
  rw [hq, hN]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_one, Matrix.one_mul, h0, h1, h01]
  abel

theorem adjointBy_nambu_physCharge_sq {F : Cell L → M₂} (hF : ∀ z, (F z)ᴴ = -F z) (z : Cell L) :
    adjointBy (nambuUnitary hF) (physCharge (L := L) z * physCharge (L := L) z) =
      physCharge (L := L) z * physCharge (L := L) z := by
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  have hN : adjointBy (nambuUnitary hF) (siteBilin (L := L) z z 1) = siteBilin (L := L) z z 1 := by
    rw [adjointBy_nambu_siteBilin hF z z 1, Matrix.mul_one,
      ← exp_add_of_commute (Commute.refl (F z)).neg_right, add_neg_cancel, exp_zero]
  rw [physCharge_sq_eq_nambu, map_sub, map_one, map_mul, map_sub, map_one, hN]

end NambuOperators

section HubbardHamiltonians

variable {L : ℕ} [NeZero L]

/-- Real hopping amplitude on edge direction `d` (`t` for NN, `t'` for diagonal). -/
def hopCoeff (t t' : ℝ) (d : Dir) : ℝ := if d.1 then t' else t

/-- Physical Peierls hopping on a single oriented edge `e = (x, d)` for both spins. -/
def physHopEdge (t t' : ℝ) (h : Edge L → ℝ) (θ : ℝ) (e : Edge L) : Op (FockL L) :=
  let K : ℂ := (-(hopCoeff t t' e.2) : ℂ) * Complex.exp (Complex.I * (θ * h e : ℝ))
  ∑ s : Fin 2,
    (K • ((cPhys e.1 s)ᴴ * cPhys (e.1 + disp e.2) s) +
     (star K) • ((cPhys (e.1 + disp e.2) s)ᴴ * cPhys e.1 s))

/-- Physical spinful 2D square-lattice Hubbard Hamiltonian with Peierls phase `θ h` on *all*
hopping links (both nearest-neighbor `t` and diagonal `t'`), arbitrary finite onsite `U_int`,
and centered chemical potential `μ`. -/
def H_phys (t t' U_int μ : ℝ) (h : Edge L → ℝ) (θ : ℝ) : Op (FockL L) :=
  (∑ e : Edge L, physHopEdge t t' h θ e) +
  (∑ z : Cell L, (((U_int / 2 : ℝ) : ℂ) • (physCharge z * physCharge z) +
    ((-μ : ℝ) : ℂ) • physCharge z))

/-- Bare `2 × 2` Nambu hopping matrix `L_e^0 = j_e I + D_e` (`-t I` on NN, `-t' σz` on diagonals). -/
def L0 (t t' : ℝ) (d : Dir) : M₂ :=
  if d.1 then (-(t' : ℂ)) • σz else (-(t : ℂ)) • 1

/-- Bare `2 × 2` Nambu chemical-potential matrix `V_0 = -μ σz`. -/
def V0 (μ : ℝ) : M₂ := (-(μ : ℂ)) • σz

theorem bar_σz : bar σz = σz := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bar_apply, σz]

theorem bar_L0 (t t' : ℝ) (d : Dir) : bar (L0 t t' d) = L0 t t' d := by
  unfold L0
  cases d.1
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [bar_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [bar_apply, σz]

theorem bar_V0 (μ : ℝ) : bar (V0 μ) = V0 μ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bar_apply, V0, σz]

theorem V0_herm (μ : ℝ) : (V0 μ).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [V0, σz, Matrix.conjTranspose_apply]

theorem L0_comm_σz (t t' : ℝ) (d : Dir) : σz * L0 t t' d * σz = L0 t t' d := by
  unfold L0
  cases d.1
  · simp [z_sq]
  · simp [z_sq]

theorem V0_comm_σz (μ : ℝ) : σz * V0 μ * σz = V0 μ := by
  simp [V0, z_sq]

theorem L0_comm_az (t t' : ℝ) (d : Dir) : Commute (L0 t t' d) az := by
  change L0 t t' d * az = az * L0 t t' d
  unfold L0
  cases d.1 <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, σz, az] <;> ring)

theorem V0_comm_az (μ : ℝ) : Commute (V0 μ) az := by
  change V0 μ * az = az * V0 μ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [V0, Matrix.mul_apply, Fin.sum_univ_two, σz, az] <;> ring

theorem exp_smul_az (s : ℝ) :
    exp (s • az) = Matrix.diagonal ![Complex.exp (-(s : ℂ) * Complex.I / 2),
      Complex.exp ((s : ℂ) * Complex.I / 2)] := by
  have hd : s • az = Matrix.diagonal ![-(s : ℂ) * Complex.I / 2, (s : ℂ) * Complex.I / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [az, Complex.real_smul] <;> ring
  rw [hd, Matrix.exp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal, Complex.exp_eq_exp_ℂ]

/-- Auxiliary Nambu hopping operator on edge `e` with link matrix `U e` and site orientation `F`. -/
def auxHopEdge (t t' : ℝ) (U : Config (Edge L)) (F : Cell L → M₂) (e : Edge L) : Op (FockL L) :=
  let M := exp (-F e.1) * L0 t t' e.2 * exp (F e.1) * U e
  siteBilin e.1 (e.1 + disp e.2) M + (siteBilin e.1 (e.1 + disp e.2) M)ᴴ

/-- Auxiliary onsite term at site `z`. -/
def auxSite (U_int μ : ℝ) (F : Cell L → M₂) (z : Cell L) : Op (FockL L) :=
  ((U_int / 2 : ℝ) : ℂ) • (physCharge z * physCharge z) +
  siteBilin z z (exp (-F z) * V0 μ * exp (F z))

/-- Full auxiliary Nambu Hubbard Hamiltonian `H_aux (U, F)` with independent link matrices `U`
and site orientations `F`. -/
def H_aux (t t' U_int μ : ℝ) (U : Config (Edge L)) (F : Cell L → M₂) : Op (FockL L) :=
  (∑ e : Edge L, auxHopEdge t t' U F e) + (∑ z : Cell L, auxSite U_int μ F z)

theorem auxHopEdge_herm (t t' : ℝ) (U : Config (Edge L)) (F : Cell L → M₂) (e : Edge L) :
    (auxHopEdge t t' U F e).IsHermitian := by
  unfold auxHopEdge
  simp [Matrix.IsHermitian, add_comm]

theorem auxSite_herm (U_int μ : ℝ) {F : Cell L → M₂} (hF : ∀ z, (F z)ᴴ = -F z) (z : Cell L) :
    (auxSite (L := L) U_int μ F z).IsHermitian := by
  have hq : (physCharge (L := L) z * physCharge (L := L) z).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_mul, (physCharge_herm z).eq]
  have he1 : (exp (F z))ᴴ = exp (-F z) := by
    rw [← Matrix.star_eq_conjTranspose, star_exp, Matrix.star_eq_conjTranspose, hF z]
  have he2 : (exp (-F z))ᴴ = exp (F z) := by
    rw [← Matrix.star_eq_conjTranspose, star_exp, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_neg, hF z, neg_neg]
  have hM : (exp (-F z) * V0 μ * exp (F z)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      he1, he2, (V0_herm μ).eq, Matrix.mul_assoc]
  rw [auxSite, Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, hq.eq, siteBilin_conjTranspose, hM.eq]

theorem H_aux_herm (t t' U_int μ : ℝ) (U : Config (Edge L))
    {F : Cell L → M₂} (hF : ∀ z, (F z)ᴴ = -F z) :
    (H_aux (L := L) t t' U_int μ U F).IsHermitian := by
  rw [H_aux, Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_sum]
  congr 1
  · exact sum_congr rfl fun e _ => (auxHopEdge_herm t t' U F e).eq
  · exact sum_congr rfl fun z _ => (auxSite_herm U_int μ hF z).eq

theorem H_aux_zero_herm (t t' U_int μ : ℝ) (U : Config (Edge L)) :
    (H_aux (L := L) t t' U_int μ U 0).IsHermitian :=
  H_aux_herm t t' U_int μ U (fun _ => by simp)

theorem isHermitian_rsmul {κ : Type} [Fintype κ] [DecidableEq κ] {A : Op κ}
    (hA : A.IsHermitian) (r : ℝ) : (r • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

/-- Exact identification of the physical Peierls Hubbard Hamiltonian (including diagonal `t'` links!)
with the Nambu auxiliary Hamiltonian at `U = ray (charge h) (-2 * θ)`, `F = 0`. -/
theorem H_phys_eq_H_aux (he : Even L) (hL : 2 ≤ L) (t t' U_int μ : ℝ)
    (h : Edge L → ℝ) (θ : ℝ) :
    H_phys (L := L) t t' U_int μ h θ =
      H_aux (L := L) t t' U_int μ (ray (charge (fun e => (h e : ℂ))) (-2 * θ)) 0 := by
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  have hc := cPhys_car (L := L)
  rw [H_phys, H_aux]
  congr 1
  · refine sum_congr rfl fun e _ => ?_
    rcases e with ⟨x, d⟩
    let y := x + disp d
    have hxy : x ≠ y := tail_ne_head hL (x, d)
    have hanti : (cPhys y 1)ᴴ * cPhys x 1 = -(cPhys x 1 * (cPhys y 1)ᴴ) := by
      have h1 := hc.dag_a (y, 1) (x, 1)
      have hne : (y, (1 : Fin 2)) ≠ (x, 1) := fun hh => hxy (congrArg Prod.fst hh).symm
      simp only [hne, ite_false] at h1
      exact eq_neg_of_add_eq_zero_left h1
    have hanti' : (cPhys x 1)ᴴ * cPhys y 1 = -(cPhys y 1 * (cPhys x 1)ᴴ) := by
      have h1 := hc.dag_a (x, 1) (y, 1)
      have hne : (x, (1 : Fin 2)) ≠ (y, 1) := fun hh => hxy (congrArg Prod.fst hh)
      simp only [hne, ite_false] at h1
      exact eq_neg_of_add_eq_zero_left h1
    let K : ℂ := (-(hopCoeff t t' d) : ℂ) * Complex.exp (Complex.I * (θ * h (x, d) : ℝ))
    have hphase_exp :
        ray (charge (fun e : Edge L => (h e : ℂ))) (-2 * θ) (x, d) =
          Matrix.diagonal ![Complex.exp (Complex.I * (θ * h (x, d) : ℝ)),
            star (Complex.exp (Complex.I * (θ * h (x, d) : ℝ)))] := by
      rw [ray, Pi.coe_exp, Pi.smul_apply, charge, Complex.ofReal_re, smul_smul, exp_smul_az]
      have h1 : -((-2 * θ * h (x, d) : ℝ) : ℂ) * Complex.I / 2 =
          Complex.I * (θ * h (x, d) : ℝ) := by push_cast; ring
      have h2 : ((-2 * θ * h (x, d) : ℝ) : ℂ) * Complex.I / 2 =
          -(Complex.I * (θ * h (x, d) : ℝ)) := by push_cast; ring
      have hstar : star (Complex.exp (Complex.I * (θ * h (x, d) : ℝ))) =
          Complex.exp (-(Complex.I * (θ * h (x, d) : ℝ))) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        simp [Complex.conj_ofReal]
      rw [h1, h2, hstar]
    have hmat :
        L0 t t' d * ray (charge (fun e : Edge L => (h e : ℂ))) (-2 * θ) (x, d) =
          Matrix.diagonal ![K, ((-(bipSign x * bipSign y) : ℝ) : ℂ) * star K] := by
      rw [hphase_exp]
      have hsign : (-(bipSign x * bipSign y) : ℝ) = if d.1 then -1 else 1 :=
        neg_bipSign_mul_disp he x d
      rw [hsign]
      unfold L0 K
      unfold hopCoeff
      cases d.1 <;>
        (ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, σz, Complex.conj_ofReal] <;>
          ring)
    have hM_eq :
        exp (-(0 : Cell L → M₂) x) * L0 t t' d * exp ((0 : Cell L → M₂) x) *
          ray (charge (fun e : Edge L => (h e : ℂ))) (-2 * θ) (x, d) =
        Matrix.diagonal ![K, ((-(bipSign x * bipSign y) : ℝ) : ℂ) * star K] := by
      simpa using hmat
    have hsC : ((-(bipSign x * bipSign y) : ℝ) : ℂ) * ((bipSign x : ℂ) * (bipSign y : ℂ)) = -1 := by
      have h1 : ((bipSign x : ℂ) * (bipSign y : ℂ)) * ((bipSign x : ℂ) * (bipSign y : ℂ)) = 1 := by
        calc
          _ = ((bipSign x : ℂ) * (bipSign x : ℂ)) * ((bipSign y : ℂ) * (bipSign y : ℂ)) := by ring
          _ = 1 * 1 := by rw [bipSign_sqC, bipSign_sqC]
          _ = 1 := one_mul 1
      push_cast
      linear_combination -h1
    have hterm1 :
        (((-(bipSign x * bipSign y) : ℝ) : ℂ) * star K * ((bipSign x : ℂ) * (bipSign y : ℂ))) •
          (cPhys x 1 * (cPhys y 1)ᴴ) =
        star K • ((cPhys y 1)ᴴ * cPhys x 1) := by
      rw [hanti, smul_neg, ← neg_smul]
      congr 1
      linear_combination star K * hsC
    have hterm2 :
        (star (((-(bipSign x * bipSign y) : ℝ) : ℂ) * star K) * ((bipSign y : ℂ) * (bipSign x : ℂ))) •
          (cPhys y 1 * (cPhys x 1)ᴴ) =
        K • ((cPhys x 1)ᴴ * cPhys y 1) := by
      rw [hanti', smul_neg, ← neg_smul, star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
      congr 1
      linear_combination K * hsC
    simp only [auxHopEdge, hM_eq, siteBilin, Fin.sum_univ_two, Matrix.diagonal_apply,
      zero_ne_one, one_ne_zero, ite_true, ite_false, zero_smul, add_zero, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    simp only [physHopEdge, Fin.sum_univ_two, nambu, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    change K • ((cPhys x 0)ᴴ * cPhys y 0) + star K • ((cPhys y 0)ᴴ * cPhys x 0) +
      (K • ((cPhys x 1)ᴴ * cPhys y 1) + star K • ((cPhys y 1)ᴴ * cPhys x 1)) =
      (K • ((cPhys x 0)ᴴ * cPhys y 0) +
        (((-(bipSign x * bipSign y) : ℝ) : ℂ) * star K * ((bipSign y : ℂ) * (bipSign x : ℂ))) •
          (cPhys x 1 * (cPhys y 1)ᴴ)) +
      (star K • ((cPhys y 0)ᴴ * cPhys x 0) +
        (star (((-(bipSign x * bipSign y) : ℝ) : ℂ) * star K) * ((bipSign x : ℂ) * (bipSign y : ℂ))) •
          (cPhys y 1 * (cPhys x 1)ᴴ))
    rw [mul_comm (bipSign y : ℂ) (bipSign x : ℂ), hterm1,
      mul_comm (bipSign x : ℂ) (bipSign y : ℂ), hterm2]
    abel
  · refine sum_congr rfl fun z _ => ?_
    simp only [auxSite, Pi.zero_apply, neg_zero, exp_zero, Matrix.one_mul, Matrix.mul_one,
      V0, siteBilin_smul, ← physCharge_eq_siteBilin, Complex.ofReal_neg]

/-- Exact local `SU(2)` unitary equivalence of `H_aux (U, F)` with `H_aux (e^{F_x} U_e e^{-F_y}, 0)`
on the full Fock space (Eq. (3) in §2 without matrix logarithms). -/
theorem H_aux_gauge (t t' U_int μ : ℝ) (U : Config (Edge L))
    {F : Cell L → M₂} (hF : ∀ z, (F z)ᴴ = -F z) :
    adjointBy (nambuUnitary hF) (H_aux (L := L) t t' U_int μ U F) =
      H_aux (L := L) t t' U_int μ (fun e => exp (F e.1) * U e * exp (-F (e.1 + disp e.2))) 0 := by
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  have hexp (z : Cell L) : exp (F z) * exp (-F z) = 1 := by
    rw [← exp_add_of_commute (Commute.refl (F z)).neg_right, add_neg_cancel, exp_zero]
  rw [H_aux, H_aux, map_add, map_sum, map_sum]
  congr 1
  · refine sum_congr rfl fun e _ => ?_
    rw [auxHopEdge, auxHopEdge, map_add, ← Matrix.star_eq_conjTranspose, map_star,
      Matrix.star_eq_conjTranspose, adjointBy_nambu_siteBilin hF]
    have hmul :
        exp (F e.1) * (exp (-F e.1) * L0 t t' e.2 * exp (F e.1) * U e) * exp (-F (e.1 + disp e.2)) =
        exp (-(0 : Cell L → M₂) e.1) * L0 t t' e.2 * exp ((0 : Cell L → M₂) e.1) *
          (exp (F e.1) * U e * exp (-F (e.1 + disp e.2))) := by
      simp only [Pi.zero_apply, neg_zero, exp_zero, Matrix.one_mul, Matrix.mul_one]
      calc
        exp (F e.1) * (exp (-F e.1) * L0 t t' e.2 * exp (F e.1) * U e) * exp (-F (e.1 + disp e.2))
            = (exp (F e.1) * exp (-F e.1)) * L0 t t' e.2 * (exp (F e.1) * U e * exp (-F (e.1 + disp e.2))) := by
                simp only [Matrix.mul_assoc]
        _ = L0 t t' e.2 * (exp (F e.1) * U e * exp (-F (e.1 + disp e.2))) := by
                rw [hexp, Matrix.one_mul]
    rw [hmul]
  · refine sum_congr rfl fun z _ => ?_
    rw [auxSite, auxSite, map_add, map_smul, adjointBy_nambu_physCharge_sq hF,
      adjointBy_nambu_siteBilin hF]
    congr 2
    simp only [Pi.zero_apply, neg_zero, exp_zero, Matrix.one_mul, Matrix.mul_one]
    calc
      exp (F z) * (exp (-F z) * V0 μ * exp (F z)) * exp (-F z)
          = (exp (F z) * exp (-F z)) * V0 μ * (exp (F z) * exp (-F z)) := by
              simp only [Matrix.mul_assoc]
      _ = V0 μ := by rw [hexp, Matrix.one_mul, Matrix.mul_one]

theorem entryConj_H_aux_zero (t t' U_int μ : ℝ) (U : Config (Edge L)) :
    entryConj (H_aux (L := L) t t' U_int μ U 0) = H_aux (L := L) t t' U_int μ (conjL U) 0 := by
  simp only [H_aux, auxHopEdge, auxSite, Pi.zero_apply, neg_zero, exp_zero,
    Matrix.one_mul, Matrix.mul_one, entryConj_add, entryConj_sum, entryConj_smul,
    entryConj_mul, entryConj_conjTranspose, entryConj_physCharge, entryConj_siteBilin,
    Complex.star_def, Complex.conj_ofReal, bar_mul, bar_L0, bar_V0, conjL]

/-- Unnormalized link-matrix partition function at `F = 0`. -/
def Z_link (β t t' U_int μ : ℝ) (U : Config (Edge L)) : ℂ :=
  trace (exp ((-β) • H_aux (L := L) t t' U_int μ U 0))

/-- Normalized link-matrix partition function at `F = 0`. -/
def W_link (β t t' U_int μ : ℝ) (U : Config (Edge L)) : ℂ :=
  Z_link (L := L) β t t' U_int μ U / Z_link (L := L) β t t' U_int μ 1

theorem Z_aux_gauge (β t t' U_int μ : ℝ) (U : Config (Edge L))
    {F : Cell L → M₂} (hF : ∀ z, (F z)ᴴ = -F z) :
    trace (exp ((-β) • H_aux (L := L) t t' U_int μ U F)) =
      Z_link (L := L) β t t' U_int μ (fun e => exp (F e.1) * U e * exp (-F (e.1 + disp e.2))) := by
  have hsmul :
      adjointBy (nambuUnitary hF) ((-β) • H_aux (L := L) t t' U_int μ U F) =
      (-β) • adjointBy (nambuUnitary hF) (H_aux (L := L) t t' U_int μ U F) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul]
  rw [Z_link, ← H_aux_gauge t t' U_int μ U hF, ← hsmul, exp_adjointBy, tr_adjointBy]

theorem Z_link_one_pos (β t t' U_int μ : ℝ) :
    0 < (Z_link (L := L) β t t' U_int μ 1).re := by
  have hh : ((-β) • H_aux (L := L) t t' U_int μ 1 0).IsHermitian :=
    isHermitian_rsmul (H_aux_zero_herm t t' U_int μ 1) (-β)
  exact part_pos (A := fun _ : ℝ => (-β) • H_aux (L := L) t t' U_int μ 1 0) (s := 0) hh

theorem Z_link_one_ne_zero (β t t' U_int μ : ℝ) :
    Z_link (L := L) β t t' U_int μ 1 ≠ 0 := by
  intro h
  have := Z_link_one_pos (L := L) β t t' U_int μ
  rw [h, Complex.zero_re] at this
  exact lt_irrefl 0 this

theorem Z_link_rot_z (β t t' U_int μ : ℝ) (U : Config (Edge L)) :
    Z_link (L := L) β t t' U_int μ (rot σz U) = Z_link (L := L) β t t' U_int μ U := by
  let F : Cell L → M₂ := fun _ => (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • σz
  have hF : ∀ z, (F z)ᴴ = -F z := by
    intro z
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, σz, Matrix.conjTranspose_apply, Complex.conj_ofReal]
  have hp : Complex.exp ((Real.pi / 2 : ℂ) * Complex.I) = Complex.I := by
    simpa [div_eq_mul_inv] using Complex.exp_pi_div_two_mul_I
  have hm : Complex.exp (-((Real.pi / 2 : ℂ) * Complex.I)) = -Complex.I := by
    rw [Complex.exp_neg, hp]
    simp
  have hexpF : ∀ z, exp (F z) = Complex.I • σz := by
    intro z
    have hd : F z = Matrix.diagonal ![(Real.pi / 2 : ℂ) * Complex.I, -((Real.pi / 2 : ℂ) * Complex.I)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [F, σz] <;> ring
    rw [hd, Matrix.exp_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal, ← Complex.exp_eq_exp_ℂ, σz, hp, hm]
  have hexpNF : ∀ z, exp (-F z) = (-Complex.I) • σz := by
    intro z
    have hd : -F z = Matrix.diagonal ![-((Real.pi / 2 : ℂ) * Complex.I), (Real.pi / 2 : ℂ) * Complex.I] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [F, σz] <;> ring
    rw [hd, Matrix.exp_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal, ← Complex.exp_eq_exp_ℂ, σz, hp, hm]
  have hHF : H_aux (L := L) t t' U_int μ U F = H_aux (L := L) t t' U_int μ U 0 := by
    rw [H_aux, H_aux]
    apply congrArg₂ (· + ·)
    · refine sum_congr rfl fun e _ => ?_
      rw [auxHopEdge, auxHopEdge]
      have hM : exp (-F e.1) * L0 t t' e.2 * exp (F e.1) * U e =
          exp (-(0 : Cell L → M₂) e.1) * L0 t t' e.2 * exp ((0 : Cell L → M₂) e.1) * U e := by
        simp only [hexpF, hexpNF, Pi.zero_apply, neg_zero, exp_zero, Matrix.one_mul, Matrix.mul_one,
          smul_mul_assoc, mul_smul_comm, smul_smul]
        have hi : Complex.I * -Complex.I = 1 := by simp
        rw [hi, one_smul, L0_comm_σz]
      rw [hM]
    · refine sum_congr rfl fun z _ => ?_
      rw [auxSite, auxSite]
      have hV : exp (-F z) * V0 μ * exp (F z) =
          exp (-(0 : Cell L → M₂) z) * V0 μ * exp ((0 : Cell L → M₂) z) := by
        simp only [hexpF, hexpNF, Pi.zero_apply, neg_zero, exp_zero, Matrix.one_mul, Matrix.mul_one,
          smul_mul_assoc, mul_smul_comm, smul_smul]
        have hi : Complex.I * -Complex.I = 1 := by simp
        rw [hi, one_smul, V0_comm_σz]
      rw [hV]
  have hrot : (fun e : Edge L => exp (F e.1) * U e * exp (-F (e.1 + disp e.2))) = rot σz U := by
    funext e
    simp only [rot, hexpF, hexpNF, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hi : -Complex.I * Complex.I = 1 := by simp
    rw [hi, one_smul]
  have hg := Z_aux_gauge β t t' U_int μ U hF
  rw [hHF, hrot] at hg
  exact hg.symm

theorem Z_link_conjL (β t t' U_int μ : ℝ) (U : Config (Edge L)) :
    Z_link (L := L) β t t' U_int μ (conjL U) = Z_link (L := L) β t t' U_int μ U := by
  rw [Z_link, Z_link, ← entryConj_H_aux_zero, ← entryConj_rsmul]
  exact trace_exp_entryConj (isHermitian_rsmul (H_aux_zero_herm t t' U_int μ U) (-β))

theorem H_aux_zero_analytic (t t' U_int μ : ℝ) (U₀ : Config (Edge L)) :
    AnalyticAt ℝ (fun U : Config (Edge L) => H_aux (L := L) t t' U_int μ U 0) U₀ := by
  let lin : Config (Edge L) →ₗ[ℝ] Op (FockL L) :=
    { toFun := fun U => ∑ e : Edge L, auxHopEdge t t' U 0 e
      map_add' := fun U V => by
        simp only [auxHopEdge, Pi.add_apply, Pi.zero_apply, neg_zero, exp_zero,
          Matrix.one_mul, Matrix.mul_one, Matrix.mul_add, siteBilin_add,
          Matrix.conjTranspose_add, sum_add_distrib]
        abel
      map_smul' := fun r U => by
        simp only [auxHopEdge, Pi.smul_apply, Pi.zero_apply, neg_zero, exp_zero,
          Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, siteBilin_rsmul,
          Matrix.conjTranspose_smul, star_trivial, smul_add, smul_sum, RingHom.id_apply] }
  let Lc : Config (Edge L) →L[ℝ] Op (FockL L) := lin.toContinuousLinearMap
  have heq : (fun U : Config (Edge L) => H_aux (L := L) t t' U_int μ U 0) =
      fun U => Lc U + ∑ z : Cell L, auxSite U_int μ 0 z := funext fun _ => rfl
  rw [heq]
  exact (Lc.analyticAt U₀).add analyticAt_const

theorem Z_link_analytic (β t t' U_int μ : ℝ) (U₀ : Config (Edge L)) :
    AnalyticAt ℝ (Z_link (L := L) β t t' U_int μ) U₀ := by
  have h1 : AnalyticAt ℝ (fun U => (-β) • H_aux (L := L) t t' U_int μ U 0) U₀ :=
    (analyticAt_const (v := -β)).smul (H_aux_zero_analytic t t' U_int μ U₀)
  have h2 : AnalyticAt ℝ (fun U => exp ((-β) • H_aux (L := L) t t' U_int μ U 0)) U₀ :=
    (exp_analytic _).comp h1
  exact ((trCLM (FockL L)).analyticAt _).comp h2

theorem W_link_symmetries (β t t' U_int μ : ℝ) :
    Symmetries (W_link (L := L) β t t' U_int μ) where
  analytic := by
    have h : W_link (L := L) β t t' U_int μ =
        fun U => Z_link (L := L) β t t' U_int μ U * (Z_link (L := L) β t t' U_int μ 1)⁻¹ :=
      funext fun U => div_eq_mul_inv (Z_link (L := L) β t t' U_int μ U) _
    rw [h]
    exact (Z_link_analytic β t t' U_int μ 1).mul analyticAt_const
  z := fun U => by simp only [W_link, Z_link_rot_z]
  other := Or.inr fun U => by simp only [W_link, Z_link_conjL]

/-- Exact physical charge gauge invariance (Eq. (4) in §2), valid at arbitrary nonzero `t'` and `μ`. -/
theorem Z_link_charge_gauge (β t t' U_int μ : ℝ) (h : Edge L → ℂ) (f : Cell L → ℂ) (s : ℝ) :
    Z_link (L := L) β t t' U_int μ (ray (charge (h + (square L).d f)) s) =
      Z_link (L := L) β t t' U_int μ (ray (charge h) s) := by
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  let F : Cell L → M₂ := fun z => (s * (f z).re) • az
  have hF : ∀ z, (F z)ᴴ = -F z := by
    intro z
    rw [← Matrix.star_eq_conjTranspose]
    simp only [F, star_smul, star_trivial, axes_star.2.2, smul_neg]
  have hL0F (z : Cell L) (d : Dir) : exp (-F z) * L0 t t' d * exp (F z) = L0 t t' d := by
    have hc : Commute (L0 t t' d) (exp (F z)) :=
      ((L0_comm_az t t' d).smul_right (s * (f z).re)).exp_right
    rw [Matrix.mul_assoc, hc.eq, ← Matrix.mul_assoc,
      ← exp_add_of_commute (Commute.refl (F z)).neg_left,
      neg_add_cancel, exp_zero, Matrix.one_mul]
  have hV0F (z : Cell L) : exp (-F z) * V0 μ * exp (F z) = V0 μ := by
    have hc : Commute (V0 μ) (exp (F z)) :=
      ((V0_comm_az μ).smul_right (s * (f z).re)).exp_right
    rw [Matrix.mul_assoc, hc.eq, ← Matrix.mul_assoc,
      ← exp_add_of_commute (Commute.refl (F z)).neg_left,
      neg_add_cancel, exp_zero, Matrix.one_mul]
  have hHF :
      H_aux (L := L) t t' U_int μ (ray (charge (h + (square L).d f)) s) F =
      H_aux (L := L) t t' U_int μ (ray (charge (h + (square L).d f)) s) 0 := by
    rw [H_aux, H_aux]
    apply congrArg₂ (· + ·)
    · refine sum_congr rfl fun e _ => ?_
      rw [auxHopEdge, auxHopEdge, hL0F]
      simp only [Pi.zero_apply, neg_zero, exp_zero, Matrix.one_mul, Matrix.mul_one]
    · refine sum_congr rfl fun z _ => ?_
      rw [auxSite, auxSite, hV0F]
      simp only [Pi.zero_apply, neg_zero, exp_zero, Matrix.one_mul, Matrix.mul_one]
  have hlink :
      (fun e : Edge L => exp (F e.1) * ray (charge (h + (square L).d f)) s e * exp (-F (e.1 + disp e.2))) =
      ray (charge h) s := by
    funext e
    simp only [ray, Pi.coe_exp, Pi.smul_apply, charge, Pi.add_apply, square, Links.d,
      Complex.add_re, Complex.sub_re, F, smul_smul, ← neg_smul]
    have hc1 : Commute ((s * (f e.1).re) • az) ((s * ((h e).re + ((f (e.1 + disp e.2)).re - (f e.1).re))) • az) :=
      ((Commute.refl az).smul_left _).smul_right _
    rw [← exp_add_of_commute hc1]
    have hc2 : Commute ((s * (f e.1).re) • az + (s * ((h e).re + ((f (e.1 + disp e.2)).re - (f e.1).re))) • az)
        ((-(s * (f (e.1 + disp e.2)).re)) • az) := by
      rw [← add_smul]
      exact ((Commute.refl az).smul_left _).smul_right _
    rw [← exp_add_of_commute hc2]
    congr 1
    rw [← add_smul, ← add_smul]
    congr 1
    ring
  have hg := Z_aux_gauge β t t' U_int μ (ray (charge (h + (square L).d f)) s) hF
  rw [hHF, hlink] at hg
  exact hg

/-- Physical real grand-canonical partition function `Z_phys(θ) = Re Tr exp(-β H_phys(θ))`. -/
def Z_phys (β t t' U_int μ : ℝ) (h : Edge L → ℝ) (θ : ℝ) : ℝ :=
  part (fun s => (-β) • H_phys (L := L) t t' U_int μ h s) θ

theorem Z_phys_eq_Z_link (he : Even L) (hL : 2 ≤ L) (β t t' U_int μ : ℝ)
    (h : Edge L → ℝ) (θ : ℝ) :
    Z_phys (L := L) β t t' U_int μ h θ =
      (Z_link (L := L) β t t' U_int μ (ray (charge (fun e => (h e : ℂ))) (-2 * θ))).re := by
  simp only [Z_phys, part, Z_link, H_phys_eq_H_aux he hL]

theorem conjL_ray_charge (h : Edge L → ℂ) (s : ℝ) :
    conjL (ray (charge h) s) = ray (charge h) (-s) := by
  let +nondep : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  have hbaz : bar az = -az := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [bar_apply, az] <;> ring
  funext e
  simp only [conjL, ray, Pi.coe_exp, Pi.smul_apply, charge, bar_exp, bar_smul, hbaz,
    smul_neg, ← neg_smul, smul_smul, neg_mul]

/-- Exact time-reversal / real-hopping evenness `Z_phys(-θ) = Z_phys(θ)`. -/
theorem Z_phys_even (he : Even L) (hL : 2 ≤ L) (β t t' U_int μ : ℝ)
    (h : Edge L → ℝ) (θ : ℝ) :
    Z_phys (L := L) β t t' U_int μ h (-θ) = Z_phys (L := L) β t t' U_int μ h θ := by
  rw [Z_phys_eq_Z_link he hL, Z_phys_eq_Z_link he hL, mul_neg, ← conjL_ray_charge, Z_link_conjL]

#print axioms H_phys_eq_H_aux
#print axioms H_aux_gauge
#print axioms W_link_symmetries
#print axioms Z_link_charge_gauge
#print axioms Z_phys_even

end HubbardHamiltonians

end Hubbard.Ward.Weak
