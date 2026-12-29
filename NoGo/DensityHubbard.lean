module

public import NoGo.DensityThermo
public import NoGo.WardTorus

@[expose] public section

/-!
# Concrete 2D even-torus full-Fock square-lattice Hubbard model (§1, §6)

This module instantiates `NoGo.DensityThermo` on the actual spinful full Fock
space `Finset (Cell L × Fin 2)` of dimension `4^(L^2)` on an even `L × L`
periodic square torus, with nearest-neighbor hopping `t`, diagonal hopping `t'`,
centered onsite interaction `(U/2) ∑ (n_i - 1)^2`, and chemical potential `-μ N`.
All finite-volume thermodynamic inputs required by §6 are proved unconditionally:
* `hubbard_pressure_lip_temp`: uniform `log 4` Lipschitz bound in `T`;
* `hubbard_pressure_lip_t'`: uniform `8 |t'|` Lipschitz bound in `t'`;
* `hubbard_pressure_even`: exact evenness `p_L(T, -μ, 0) = p_L(T, μ, 0)` for even `L`
  via the explicit bipartite particle-hole unitary;
* `hubbard_pressure_strictConvex_mu` and `hubbard_existsUnique_mu`: strict
  convexity in `μ` and unique `μ_L` for every target density `1 - δ ∈ (0, 2)`;
* `hubbard_heisenberg_shift`: exact gauge shift
  `τ_t^(μ₂)(c) = exp(i (μ₂ - μ₁) t) τ_t^(μ₁)(c)` on every CAR annihilator `c`.
-/

noncomputable section
namespace Hubbard.Density
open NormedSpace Matrix Finset Hubbard.Ward.Torus Hubbard.Ward.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder

section FockSpace

abbrev Spin := Fin 2
abbrev Mode (L : ℕ) := Cell L × Spin
abbrev Fock (L : ℕ) := Finset (Mode L)

variable {L : ℕ} [NeZero L]

lemma card_mode : Fintype.card (Mode L) = 2 * L ^ 2 := by
  simp only [Mode, Cell, Spin, Fintype.card_prod, ZMod.card, Fintype.card_fin]
  ring

lemma card_fock : Fintype.card (Fock L) = 4 ^ (L ^ 2) := by
  rw [Fintype.card_finset, card_mode, pow_mul]
  norm_num

/-- Total linear key on modes `(site, spin)` for Jordan–Wigner ordering. -/
def modeKey (a : Mode L) : ℕ :=
  (a.1.1.val * L + a.1.2.val) * 2 + a.2.val

lemma modeKey_injective : Function.Injective (modeKey (L := L)) := by
  intro a b h
  unfold modeKey at h
  have ha1 : a.1.1.val < L := a.1.1.val_lt
  have ha2 : a.1.2.val < L := a.1.2.val_lt
  have ha3 : a.2.val < 2 := a.2.isLt
  have hb1 : b.1.1.val < L := b.1.1.val_lt
  have hb2 : b.1.2.val < L := b.1.2.val_lt
  have hb3 : b.2.val < 2 := b.2.isLt
  have hspin : a.2.val = b.2.val := by omega
  have hsite : a.1.1.val * L + a.1.2.val = b.1.1.val * L + b.1.2.val := by omega
  have hq : a.1.1.val = b.1.1.val := by
    have h1 := congrArg (· / L) hsite
    have ha2' : a.1.2.val / L = 0 := Nat.div_eq_of_lt ha2
    have hb2' : b.1.2.val / L = 0 := Nat.div_eq_of_lt hb2
    rw [add_comm (a.1.1.val * L), add_comm (b.1.1.val * L),
      Nat.add_mul_div_right _ _ (NeZero.pos L), Nat.add_mul_div_right _ _ (NeZero.pos L),
      ha2', hb2', zero_add, zero_add] at h1
    exact h1
  have hr : a.1.2.val = b.1.2.val := by nlinarith
  exact Prod.ext (Prod.ext (ZMod.val_injective L hq) (ZMod.val_injective L hr)) (Fin.ext hspin)

/-- Jordan–Wigner sign `(-1)^#{b ∈ S : modeKey b < modeKey a}`. -/
def jwSign (a : Mode L) (S : Fock L) : ℂ :=
  (-1 : ℂ) ^ (S.filter fun b => modeKey b < modeKey a).card

omit [NeZero L] in
lemma star_jwSign (a : Mode L) (S : Fock L) : star (jwSign a S) = jwSign a S := by
  simp [jwSign]

omit [NeZero L] in
lemma jwSign_mul_self (a : Mode L) (S : Fock L) : jwSign a S * jwSign a S = 1 := by
  rw [jwSign, ← pow_add, ← two_mul, pow_mul]
  norm_num

omit [NeZero L] in
lemma jwSign_insert_self (a : Mode L) (S : Fock L) :
    jwSign a (insert a S) = jwSign a S := by
  simp [jwSign, Finset.filter_insert]

omit [NeZero L] in
lemma jwSign_erase_self (a : Mode L) (S : Fock L) :
    jwSign a (S.erase a) = jwSign a S := by
  unfold jwSign
  congr 2
  ext b
  simp only [mem_filter, mem_erase]
  constructor
  · exact fun ⟨⟨_, hS⟩, hlt⟩ => ⟨hS, hlt⟩
  · intro ⟨hS, hlt⟩
    refine ⟨⟨fun hba => ?_, hS⟩, hlt⟩
    subst hba
    exact lt_irrefl _ hlt

omit [NeZero L] in
lemma jwSign_insert_ne {a b : Mode L} {S : Fock L} (hb : b ∉ S) :
    jwSign a (insert b S) = (if modeKey b < modeKey a then -1 else 1) * jwSign a S := by
  unfold jwSign
  rw [Finset.filter_insert]
  split_ifs with hlt
  · rw [card_insert_of_notMem (by simp [hb]), pow_succ']
  · rw [one_mul]

omit [NeZero L] in
lemma jwSign_erase_ne {a b : Mode L} {S : Fock L} (hb : b ∈ S) :
    jwSign a (S.erase b) = (if modeKey b < modeKey a then -1 else 1) * jwSign a S := by
  have h1 := jwSign_insert_ne (a := a) (S := S.erase b) (notMem_erase b S)
  rw [insert_erase hb] at h1
  split_ifs at h1 ⊢
  · linear_combination h1
  · linear_combination -h1

/-- Fermionic annihilation matrix `c_a` in the full occupation basis. -/
def ann (a : Mode L) : Op (Fock L) :=
  Matrix.of fun T S => if a ∈ S ∧ T = S.erase a then jwSign a S else 0

/-- Fermionic creation matrix `c_a† = (c_a)ᴴ`. -/
def cre (a : Mode L) : Op (Fock L) := (ann a)ᴴ

omit [NeZero L] in
lemma cre_apply (a : Mode L) (T S : Fock L) :
    cre a T S = if a ∉ S ∧ T = insert a S then jwSign a S else 0 := by
  simp only [cre, Matrix.conjTranspose_apply, ann, Matrix.of_apply, apply_ite star,
    star_zero, star_jwSign]
  by_cases h1 : a ∈ T ∧ S = T.erase a
  · have h2 : a ∉ S ∧ T = insert a S := by
      rcases h1 with ⟨haT, rfl⟩
      exact ⟨notMem_erase a T, (insert_erase haT).symm⟩
    rw [ite_eq_left h1, ite_eq_left h2, h2.2, jwSign_insert_self]
  · have h2 : ¬(a ∉ S ∧ T = insert a S) := by
      rintro ⟨haS, rfl⟩
      exact h1 ⟨mem_insert_self a S, (erase_insert haS).symm⟩
    rw [ite_eq_right h1, ite_eq_right h2]

lemma cre_mul_ann_self (a : Mode L) :
    cre a * ann a = diagonal (fun S : Fock L => if a ∈ S then (1 : ℂ) else 0) := by
  ext T S
  rw [Matrix.mul_apply]
  by_cases hS : a ∈ S
  · rw [Finset.sum_eq_single (S.erase a)]
    · rw [ann, Matrix.of_apply, ite_eq_left ⟨hS, rfl⟩, cre_apply]
      by_cases hTS : T = S
      · subst hTS
        rw [ite_eq_left ⟨notMem_erase a T, (insert_erase hS).symm⟩, jwSign_erase_self,
          jwSign_mul_self, diagonal_apply_eq, ite_eq_left hS]
      · rw [ite_eq_right (by intro h; exact hTS (h.2.trans (insert_erase hS))), zero_mul,
          diagonal_apply_ne _ hTS]
    · intro U _ hUne
      rw [ann, Matrix.of_apply, ite_eq_right (fun h => hUne h.2), mul_zero]
    · intro h; exact absurd (mem_univ _) h
  · rw [sum_eq_zero]
    · by_cases hTS : T = S
      · subst hTS; simp [hS]
      · simp [diagonal_apply_ne _ hTS]
    · intro U _
      rw [ann, Matrix.of_apply, ite_eq_right (fun h => hS h.1), mul_zero]

lemma ann_mul_cre_self (a : Mode L) :
    ann a * cre a = diagonal (fun S : Fock L => if a ∉ S then (1 : ℂ) else 0) := by
  ext T S
  rw [Matrix.mul_apply]
  by_cases hS : a ∉ S
  · rw [Finset.sum_eq_single (insert a S)]
    · rw [cre_apply, ite_eq_left ⟨hS, rfl⟩, ann, Matrix.of_apply]
      by_cases hTS : T = S
      · subst hTS
        rw [ite_eq_left ⟨mem_insert_self a T, (erase_insert hS).symm⟩, jwSign_insert_self,
          jwSign_mul_self, diagonal_apply_eq, ite_eq_left hS]
      · rw [ite_eq_right (by intro h; exact hTS (h.2.trans (erase_insert hS))), zero_mul,
          diagonal_apply_ne _ hTS]
    · intro U _ hUne
      rw [cre_apply, ite_eq_right (fun h => hUne h.2), mul_zero]
    · intro h; exact absurd (mem_univ _) h
  · rw [sum_eq_zero]
    · by_cases hTS : T = S
      · subst hTS; simp [hS]
      · simp [diagonal_apply_ne _ hTS]
    · intro U _
      rw [cre_apply, ite_eq_right (fun h => hS h.1), mul_zero]

/-- Exact canonical anticommutation relation `{c_a†, c_a} = 1`. -/
theorem car_same (a : Mode L) : cre a * ann a + ann a * cre a = 1 := by
  rw [cre_mul_ann_self, ann_mul_cre_self]
  ext T S
  by_cases hTS : T = S
  · subst hTS
    by_cases ha : a ∈ T <;> simp [ha]
  · simp [hTS]

/-- Exact canonical anticommutation relation `{c_a, c_b†} = 0` for `a ≠ b`. -/
theorem car_ne {a b : Mode L} (hab : a ≠ b) : ann a * cre b + cre b * ann a = 0 := by
  ext T S
  simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply]
  have h1 : ∑ U, ann a T U * cre b U S =
      if b ∉ S ∧ a ∈ S ∧ T = (insert b S).erase a then
        jwSign a (insert b S) * jwSign b S
      else 0 := by
    by_cases hbS : b ∉ S
    · rw [Finset.sum_eq_single (insert b S)]
      · rw [cre_apply, ite_eq_left ⟨hbS, rfl⟩, ann, Matrix.of_apply]
        have hmem : a ∈ insert b S ↔ a ∈ S := by simp [hab]
        by_cases hcond : a ∈ S ∧ T = (insert b S).erase a
        · rw [ite_eq_left ⟨hmem.mpr hcond.1, hcond.2⟩, ite_eq_left ⟨hbS, hcond.1, hcond.2⟩]
        · rw [ite_eq_right (fun h => hcond ⟨hmem.mp h.1, h.2⟩),
            ite_eq_right (fun h => hcond ⟨h.2.1, h.2.2⟩), zero_mul]
      · intro U _ hUne; rw [cre_apply, ite_eq_right (fun h => hUne h.2), mul_zero]
      · intro h; exact absurd (mem_univ _) h
    · rw [ite_eq_right (fun h => hbS h.1), sum_eq_zero]
      intro U _; rw [cre_apply, ite_eq_right (fun h => hbS h.1), mul_zero]
  have h2 : ∑ U, cre b T U * ann a U S =
      if b ∉ S ∧ a ∈ S ∧ T = insert b (S.erase a) then
        jwSign b (S.erase a) * jwSign a S
      else 0 := by
    by_cases haS : a ∈ S
    · rw [Finset.sum_eq_single (S.erase a)]
      · rw [ann, Matrix.of_apply, ite_eq_left ⟨haS, rfl⟩, cre_apply]
        have hmem : b ∉ S.erase a ↔ b ∉ S := by simp [hab.symm]
        by_cases hcond : b ∉ S ∧ T = insert b (S.erase a)
        · rw [ite_eq_left ⟨hmem.mpr hcond.1, hcond.2⟩, ite_eq_left ⟨hcond.1, haS, hcond.2⟩]
        · rw [ite_eq_right (fun h => hcond ⟨hmem.mp h.1, h.2⟩),
            ite_eq_right (fun h => hcond ⟨h.1, h.2.2⟩), zero_mul]
      · intro U _ hUne; rw [ann, Matrix.of_apply, ite_eq_right (fun h => hUne h.2), mul_zero]
      · intro h; exact absurd (mem_univ _) h
    · rw [ite_eq_right (fun h => haS h.2.1), sum_eq_zero]
      intro U _; rw [ann, Matrix.of_apply, ite_eq_right (fun h => haS h.1), mul_zero]
  rw [h1, h2]
  have hset : (insert b S).erase a = insert b (S.erase a) := erase_insert_of_ne hab.symm
  rw [hset]
  split_ifs with hcond
  · rcases hcond with ⟨hbS, haS, _⟩
    rw [jwSign_insert_ne hbS, jwSign_erase_ne haS]
    have hne_key : modeKey a ≠ modeKey b := fun h => hab (modeKey_injective h)
    rcases lt_or_gt_of_ne hne_key with hlt | hgt
    · rw [ite_eq_right (not_lt_of_gt hlt), ite_eq_left hlt]; ring
    · rw [ite_eq_left hgt, ite_eq_right (not_lt_of_gt hgt)]; ring
  · simp

lemma norm_ann_le_one (a : Mode L) : ‖ann a‖ ≤ 1 := by
  have hsq : ‖ann a‖ * ‖ann a‖ = ‖cre a * ann a‖ :=
    (CStarRing.norm_star_mul_self (x := ann a)).symm
  have hdiag : ‖cre a * ann a‖ ≤ 1 := by
    rw [cre_mul_ann_self, Matrix.l2_opNorm_diagonal]
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro S
    split_ifs <;> simp
  nlinarith [norm_nonneg (ann a)]

lemma norm_cre_le_one (a : Mode L) : ‖cre a‖ ≤ 1 := by
  rw [cre, show (ann a)ᴴ = star (ann a) from rfl, norm_star]
  exact norm_ann_le_one a

/-- Mode number operator `n_a = c_a† c_a`. -/
def num (a : Mode L) : Op (Fock L) := cre a * ann a

/-- Centered site charge `n_i - 1 = n_{i↑} + n_{i↓} - 1`. -/
def siteCharge (i : Cell L) : Op (Fock L) := num (i, 0) + num (i, 1) - 1

/-- Total centered charge `N_L = ∑_i (n_i - 1)`. -/
def totalCharge (L : ℕ) [NeZero L] : Op (Fock L) :=
  ∑ i : Cell L, siteCharge i

lemma num_isHermitian (a : Mode L) : (num a).IsHermitian := by
  change (cre a * ann a)ᴴ = cre a * ann a
  rw [cre, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

lemma siteCharge_isHermitian (i : Cell L) : (siteCharge i).IsHermitian :=
  ((num_isHermitian (i, 0)).add (num_isHermitian (i, 1))).sub Matrix.isHermitian_one

lemma totalCharge_eq_diagR :
    totalCharge L = diagR (fun S : Fock L => (S.card : ℝ) - (L ^ 2 : ℝ)) := by
  ext T S
  simp only [totalCharge, siteCharge, num, cre_mul_ann_self, Matrix.sum_apply,
    Matrix.sub_apply, Matrix.add_apply, diagR, Hubbard.Ward.Spectral.diag]
  by_cases hTS : T = S
  · subst hTS
    simp only [diagonal_apply_eq, Matrix.one_apply_eq]
    rw [sum_sub_distrib, sum_add_distrib, sum_const, card_univ]
    have hcell : (Fintype.card (Cell L) : ℂ) = (L ^ 2 : ℂ) := by
      simp [Cell, ZMod.card, sq]
    have hspin : (∑ i : Cell L, (if (i, (0 : Spin)) ∈ T then (1 : ℂ) else 0)) +
        (∑ i : Cell L, (if (i, (1 : Spin)) ∈ T then (1 : ℂ) else 0)) = (T.card : ℂ) := by
      rw [← sum_add_distrib]
      have hpair : ∑ i : Cell L,
          ((if (i, (0 : Spin)) ∈ T then (1 : ℂ) else 0) +
            (if (i, (1 : Spin)) ∈ T then (1 : ℂ) else 0)) =
          ∑ a : Mode L, (if a ∈ T then (1 : ℂ) else 0) := by
        rw [Fintype.sum_prod_type (f := fun a : Mode L => if a ∈ T then (1 : ℂ) else 0)]
        refine sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_two]
      rw [hpair, sum_boole]
      have hfilt : (univ.filter fun a : Mode L => a ∈ T) = T := by
        ext a; simp
      rw [hfilt]
    rw [hspin, nsmul_eq_mul, mul_one, hcell]
    push_cast; ring
  · simp only [diagonal_apply_ne _ hTS, Matrix.one_apply_ne hTS, add_zero, sub_zero, sum_const_zero]

lemma totalCharge_isHermitian : (totalCharge L).IsHermitian := by
  rw [totalCharge_eq_diagR]
  change (diagR _ )ᴴ = diagR _
  ext T S
  by_cases hTS : T = S
  · subst hTS; simp [diagR, Hubbard.Ward.Spectral.diag]
  · simp [diagR, Hubbard.Ward.Spectral.diag, hTS, Ne.symm hTS]

/-- Every diagonal entry of a real diagonal matrix appears among its Hermitian
eigenvalues. -/
lemma mem_eigenvalues_of_eq_diagR {ι : Type} [Fintype ι] [DecidableEq ι]
    {N : Op ι} (hN : N.IsHermitian) {d : ι → ℝ} (hd : N = diagR d) (s : ι) :
    ∃ i : ι, hN.eigenvalues i = d s := by
  by_contra hall
  push Not at hall
  let U := hN.eigenvectorUnitary
  let e := hN.eigenvalues
  have hspec : N = adjointBy U (diagR e) := spectral_eq hN
  let B : Op ι := adjointBy U (diagR (fun i => (e i - d s)⁻¹))
  have hinv : B * (N - (d s : ℂ) • (1 : Op ι)) = 1 := by
    have h1 : N - (d s : ℂ) • (1 : Op ι) = adjointBy U (diagR (fun i => e i - d s)) := by
      rw [hspec, show (d s : ℂ) • (1 : Op ι) = adjointBy U (diagR (fun _ => d s)) by
        rw [← rsmul_eq_csmul, ← rsmul_one_eq_diagR, adjointBy_rsmul, map_one], ← map_sub]
      congr 1; ext a b; by_cases hab : a = b
      · subst hab; simp [diagR, Hubbard.Ward.Spectral.diag]
      · simp [diagR, Hubbard.Ward.Spectral.diag, hab]
    rw [h1, ← map_mul]
    have hprod : diagR (fun i => (e i - d s)⁻¹) * diagR (fun i => e i - d s) = 1 := by
      ext a b
      rw [diagR, diagR, Hubbard.Ward.Spectral.diag, Hubbard.Ward.Spectral.diag,
        Matrix.diagonal_mul_diagonal]
      by_cases hab : a = b
      · subst hab
        have hne : e a - d s ≠ 0 := sub_ne_zero.mpr (hall a)
        simp only [diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul,
          inv_mul_cancel₀ hne, Complex.ofReal_one]
      · simp [hab]
    rw [hprod, map_one]
  let E : Op ι := Matrix.of fun a b => if a = s ∧ b = s then (1 : ℂ) else 0
  have hNE : (N - (d s : ℂ) • (1 : Op ι)) * E = 0 := by
    rw [hd]
    ext a b
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine sum_eq_zero fun k _ => ?_
    by_cases hks : k = s
    · subst hks
      by_cases hak : a = k
      · subst hak; simp [diagR, Hubbard.Ward.Spectral.diag]
      · simp [diagR, Hubbard.Ward.Spectral.diag, hak]
    · simp [E, hks]
  have hE0 : E = 0 := by
    calc E = 1 * E := (Matrix.one_mul E).symm
      _ = B * ((N - (d s : ℂ) • (1 : Op ι)) * E) := by
          conv_lhs => rw [← hinv]
          rw [Matrix.mul_assoc]
      _ = 0 := by rw [hNE, Matrix.mul_zero]
  have h10 : (1 : ℂ) = 0 := by
    have h := congrFun (congrFun hE0 s) s
    simp [E] at h
  exact one_ne_zero h10

lemma totalCharge_has_max_eigenvalue :
    ∃ i, (totalCharge_isHermitian (L := L)).eigenvalues i = (L ^ 2 : ℝ) := by
  obtain ⟨i, hi⟩ := mem_eigenvalues_of_eq_diagR (totalCharge_isHermitian (L := L))
    totalCharge_eq_diagR (Finset.univ : Fock L)
  refine ⟨i, ?_⟩
  rw [hi, card_univ, card_mode]
  push_cast; ring

lemma totalCharge_has_min_eigenvalue :
    ∃ j, (totalCharge_isHermitian (L := L)).eigenvalues j = -(L ^ 2 : ℝ) := by
  obtain ⟨j, hj⟩ := mem_eigenvalues_of_eq_diagR (totalCharge_isHermitian (L := L))
    totalCharge_eq_diagR (∅ : Fock L)
  refine ⟨j, ?_⟩
  rw [hj, card_empty]
  push_cast; ring

end FockSpace

section HubbardHamiltonian

variable {L : ℕ} [NeZero L]

/-- Diagonal lattice steps `(1, 1)` and `(1, -1)` on the square torus. -/
def diagStep (b : Bool) : Cell L := if b then (1, -1) else (1, 1)

/-- Hermitian bond hopping operator `c_{iσ}† c_{jσ} + c_{jσ}† c_{iσ}`. -/
def hopTerm (i j : Cell L) (s : Spin) : Op (Fock L) :=
  cre (i, s) * ann (j, s) + cre (j, s) * ann (i, s)

lemma hopTerm_isHermitian (i j : Cell L) (s : Spin) : (hopTerm i j s).IsHermitian := by
  change (cre (i, s) * ann (j, s) + cre (j, s) * ann (i, s))ᴴ = _
  simp only [hopTerm, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, cre,
    Matrix.conjTranspose_conjTranspose, add_comm]

lemma norm_hopTerm_le_two (i j : Cell L) (s : Spin) : ‖hopTerm i j s‖ ≤ 2 := by
  have hc1 := norm_cre_le_one (i, s)
  have ha1 := norm_ann_le_one (j, s)
  have hc2 := norm_cre_le_one (j, s)
  have ha2 := norm_ann_le_one (i, s)
  have h1 : ‖cre (i, s) * ann (j, s)‖ ≤ 1 :=
    (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (cre (i, s)), norm_nonneg (ann (j, s))])
  have h2 : ‖cre (j, s) * ann (i, s)‖ ≤ 1 :=
    (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (cre (j, s)), norm_nonneg (ann (i, s))])
  exact (norm_add_le _ _).trans (by linarith)

omit [NeZero L] in
lemma isHermitian_finset_sum {α : Type*} (s : Finset α) (f : α → Op (Fock L))
    (hf : ∀ a ∈ s, (f a).IsHermitian) : (∑ a ∈ s, f a).IsHermitian := by
  change (∑ a ∈ s, f a)ᴴ = ∑ a ∈ s, f a
  rw [Matrix.conjTranspose_sum]
  exact sum_congr rfl fun a ha => (hf a ha).eq

/-- Base square-lattice Hubbard Hamiltonian at `t' = 0, μ = 0`:
nearest-neighbor hopping `t` plus centered onsite interaction `(U/2) ∑ (n_i - 1)^2`. -/
def hubbardH0 (L : ℕ) [NeZero L] (t U : ℝ) : Op (Fock L) :=
  (-t) • (∑ i : Cell L, ∑ b : Bool, ∑ s : Spin, hopTerm i (i + step b) s) +
    (U / 2) • (∑ i : Cell L, siteCharge i * siteCharge i)

/-- Real diagonal hopping perturbation `D_L` (multiplied by `t'`). -/
def hubbardDiag (L : ℕ) [NeZero L] : Op (Fock L) :=
  -(∑ i : Cell L, ∑ b : Bool, ∑ s : Spin, hopTerm i (i + diagStep b) s)

lemma hubbardH0_isHermitian (t U : ℝ) : (hubbardH0 L t U).IsHermitian := by
  refine (isHermitian_rsmul ?_ (-t)).add (isHermitian_rsmul ?_ (U / 2))
  · exact isHermitian_finset_sum _ _ fun i _ =>
      isHermitian_finset_sum _ _ fun b _ =>
      isHermitian_finset_sum _ _ fun s _ => hopTerm_isHermitian i (i + step b) s
  · refine isHermitian_finset_sum _ _ fun i _ => ?_
    change (siteCharge i * siteCharge i)ᴴ = siteCharge i * siteCharge i
    rw [Matrix.conjTranspose_mul, (siteCharge_isHermitian i).eq]

lemma hubbardDiag_isHermitian : (hubbardDiag L).IsHermitian := by
  refine Matrix.IsHermitian.neg ?_
  exact isHermitian_finset_sum _ _ fun i _ =>
    isHermitian_finset_sum _ _ fun b _ =>
    isHermitian_finset_sum _ _ fun s _ => hopTerm_isHermitian i (i + diagStep b) s

/-- Uniform operator-norm bound `‖D_L‖ ≤ 8 L^2` on the diagonal hopping term. -/
theorem norm_hubbardDiag_le : ‖hubbardDiag L‖ ≤ 8 * (L ^ 2 : ℝ) := by
  rw [hubbardDiag, norm_neg]
  calc ‖∑ i : Cell L, ∑ b : Bool, ∑ s : Spin, hopTerm i (i + diagStep b) s‖
      ≤ ∑ i : Cell L, ‖∑ b : Bool, ∑ s : Spin, hopTerm i (i + diagStep b) s‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Cell L, ∑ b : Bool, ‖∑ s : Spin, hopTerm i (i + diagStep b) s‖ :=
        sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ i : Cell L, ∑ b : Bool, ∑ s : Spin, ‖hopTerm i (i + diagStep b) s‖ :=
        sum_le_sum fun i _ => sum_le_sum fun b _ => norm_sum_le _ _
    _ ≤ ∑ _i : Cell L, ∑ _b : Bool, ∑ _s : Spin, (2 : ℝ) :=
        sum_le_sum fun i _ => sum_le_sum fun b _ => sum_le_sum fun s _ =>
          norm_hopTerm_le_two _ _ _
    _ = 8 * (L ^ 2 : ℝ) := by
        simp only [sum_const, card_univ, nsmul_eq_mul, Cell, Spin, Fintype.card_prod,
          Fintype.card_bool, Fintype.card_fin, ZMod.card]
        push_cast; ring

/-- Grand-canonical pressure `p_L(T, μ, t')` of the square-torus Hubbard model. -/
def hubbardPressure (L : ℕ) [NeZero L] (t U T μ t' : ℝ) : ℝ :=
  gcPressure (L ^ 2 : ℝ) (hubbardH0 L t U) (hubbardDiag L) (totalCharge L) T μ t'

lemma vol_pos : (0 : ℝ) < (L ^ 2 : ℝ) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  positivity

/-- Uniform `log 4` temperature Lipschitz bound for the Hubbard pressure. -/
theorem hubbard_pressure_lip_temp (t U μ t' : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    |hubbardPressure L t U T₁ μ t' - hubbardPressure L t U T₂ μ t'| ≤
      Real.log 4 * |T₁ - T₂| := by
  have hH : (hubbardH0 L t U + t' • hubbardDiag L - μ • totalCharge L).IsHermitian :=
    ((hubbardH0_isHermitian t U).add (isHermitian_rsmul hubbardDiag_isHermitian t')).sub
      (isHermitian_rsmul totalCharge_isHermitian μ)
  have hn : 0 < L ^ 2 := by have := NeZero.pos L; positivity
  simpa [hubbardPressure, gcPressure] using
    pressure_lip_temp_log4 hn (card_fock (L := L)) _ hH hT₁ hT₂

/-- Uniform `8 |t'|` diagonal-hopping Lipschitz bound, independent of `L, T, μ, t, U`. -/
theorem hubbard_pressure_lip_t' (t U : ℝ) {T : ℝ} (hT : 0 < T) (μ t'₁ t'₂ : ℝ) :
    |hubbardPressure L t U T μ t'₁ - hubbardPressure L t U T μ t'₂| ≤
      8 * |t'₁ - t'₂| := by
  have h := gcPressure_lip_pert (vol_pos (L := L)) hT
    (hubbardH0_isHermitian (L := L) t U) (hubbardDiag_isHermitian (L := L))
    (totalCharge_isHermitian (L := L)) μ t'₁ t'₂
  have hdiv : ‖hubbardDiag L‖ / (L ^ 2 : ℝ) ≤ 8 := by
    rw [div_le_iff₀ (vol_pos (L := L))]
    exact norm_hubbardDiag_le (L := L)
  exact h.trans (mul_le_mul_of_nonneg_right hdiv (abs_nonneg _))

/-- Finite-volume convexity of the Hubbard pressure in `μ`. -/
theorem hubbard_pressure_convex_mu (t U : ℝ) {T : ℝ} (hT : 0 < T) (t' : ℝ) :
    ConvexOn ℝ Set.univ (fun μ => hubbardPressure L t U T μ t') := by
  have hH : (hubbardH0 L t U + t' • hubbardDiag L).IsHermitian :=
    (hubbardH0_isHermitian t U).add (isHermitian_rsmul hubbardDiag_isHermitian t')
  exact pressure_convexOn_mu (vol_pos (L := L)) hT hH totalCharge_isHermitian

/-- Finite-volume strict convexity of the Hubbard pressure in `μ`. -/
theorem hubbard_pressure_strictConvex_mu (t U : ℝ) {T : ℝ} (hT : 0 < T) (t' : ℝ) :
    StrictConvexOn ℝ Set.univ (fun μ => hubbardPressure L t U T μ t') := by
  have hH : (hubbardH0 L t U + t' • hubbardDiag L).IsHermitian :=
    (hubbardH0_isHermitian t U).add (isHermitian_rsmul hubbardDiag_isHermitian t')
  have hns : ∀ c : ℝ, totalCharge L ≠ (c : ℂ) • (1 : Op (Fock L)) := by
    intro c hc
    have h1 := congrFun (congrFun (totalCharge_eq_diagR.symm.trans hc) ∅) ∅
    have h2 := congrFun (congrFun (totalCharge_eq_diagR.symm.trans hc) univ) univ
    simp only [diagR, Hubbard.Ward.Spectral.diag, diagonal_apply_eq, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, card_empty, card_univ, card_mode] at h1 h2
    have hr1 : (0 : ℝ) - (L ^ 2 : ℝ) = c := by exact_mod_cast h1
    have hr2 : (2 * L ^ 2 : ℝ) - (L ^ 2 : ℝ) = c := by exact_mod_cast h2
    linarith [vol_pos (L := L)]
  exact pressure_strictConvexOn_mu (vol_pos (L := L)) hT hH totalCharge_isHermitian hns

/-- Existence and uniqueness of finite-volume `μ_L` realizing any target mean
density `1 - δ ∈ (0, 2)` (i.e. `|δ| < 1`). -/
theorem hubbard_existsUnique_mu (t U : ℝ) {T : ℝ} (hT : 0 < T) (t' : ℝ)
    {δ : ℝ} (hδ : |δ| < 1) :
    ∃! μ : ℝ, HasDerivAt (fun x => hubbardPressure L t U T x t') (-δ) μ := by
  have hH : (hubbardH0 L t U + t' • hubbardDiag L).IsHermitian :=
    (hubbardH0_isHermitian t U).add (isHermitian_rsmul hubbardDiag_isHermitian t')
  exact existsUnique_mu_of_density (vol_pos (L := L)) hT hH totalCharge_isHermitian
    totalCharge_has_max_eigenvalue totalCharge_has_min_eigenvalue hδ

end HubbardHamiltonian

section ParticleHoleSymmetry

variable {L : ℕ} [NeZero L]

/-- Bipartite sublattice sign `η_i = (-1)^(i_x + i_y)`. -/
def bipartiteSign (i : Cell L) : ℂ := (-1 : ℂ) ^ (i.1.val + i.2.val)

omit [NeZero L] in
lemma bipartiteSign_mul_self (i : Cell L) : bipartiteSign i * bipartiteSign i = 1 := by
  rw [bipartiteSign, ← pow_add, ← two_mul, pow_mul]; norm_num

omit [NeZero L] in
lemma star_bipartiteSign (i : Cell L) : star (bipartiteSign i) = bipartiteSign i := by
  simp [bipartiteSign]

lemma neg_one_pow_mod_two (n : ℕ) : (-1 : ℂ) ^ (n % 2) = (-1 : ℂ) ^ n := by
  have h := (Nat.div_add_mod n 2).symm
  conv_rhs => rw [h, pow_add, pow_mul]
  norm_num

lemma bipartiteSign_step (hL : Even L) (i : Cell L) (b : Bool) :
    bipartiteSign (i + step b) = -bipartiteSign i := by
  obtain ⟨k, hk⟩ := hL
  have h2dvd : 2 ∣ L := ⟨k, by omega⟩
  have hval_add1 (x : ZMod L) : (x + 1).val % 2 = (x.val + 1) % 2 := by
    have h1 : (x + (1 : ZMod L)).val = (x.val + (1 : ZMod L).val) % L := ZMod.val_add x 1
    have h1val : (1 : ZMod L).val = 1 % L := by
      simpa using (ZMod.val_natCast (n := L) 1)
    have hL2 : 2 ≤ L := by have := NeZero.pos L; omega
    have hmod1 : 1 % L = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, h1val, hmod1, Nat.mod_mod_of_dvd _ h2dvd]
  unfold bipartiteSign step
  cases b
  · simp only [Bool.false_eq_true, ite_false, Prod.fst_add, Prod.snd_add, add_zero]
    rw [← neg_one_pow_mod_two, ← neg_one_pow_mod_two (i.1.val + i.2.val)]
    have hmod : ((i.1 + 1).val + i.2.val) % 2 = ((i.1.val + i.2.val) + 1) % 2 := by
      rw [Nat.add_mod, hval_add1, ← Nat.add_mod]
      congr 1; omega
    rw [hmod, neg_one_pow_mod_two, pow_succ, mul_neg_one, neg_one_pow_mod_two]
  · simp only [ite_true, Prod.fst_add, Prod.snd_add, add_zero]
    rw [← neg_one_pow_mod_two, ← neg_one_pow_mod_two (i.1.val + i.2.val)]
    have hmod : (i.1.val + (i.2 + 1).val) % 2 = ((i.1.val + i.2.val) + 1) % 2 := by
      rw [Nat.add_mod, hval_add1, ← Nat.add_mod]
      congr 1
    rw [hmod, neg_one_pow_mod_two, pow_succ, mul_neg_one, neg_one_pow_mod_two]

/-- Position parity sign `(-1)^#{b : Mode L | modeKey b < modeKey a}`. -/
def posSign (a : Mode L) : ℂ :=
  (-1 : ℂ) ^ (univ.filter fun b : Mode L => modeKey b < modeKey a).card

lemma star_posSign (a : Mode L) : star (posSign a) = posSign a := by
  simp [posSign]

lemma posSign_mul_self (a : Mode L) : posSign a * posSign a = 1 := by
  rw [posSign, ← pow_add, ← two_mul, pow_mul]; norm_num

lemma jwSign_mul_compl (a : Mode L) (S : Fock L) :
    jwSign a S * jwSign a Sᶜ = posSign a := by
  rw [jwSign, jwSign, posSign, ← pow_add]
  congr 1
  have hdisj : Disjoint (S.filter fun b => modeKey b < modeKey a)
      (Sᶜ.filter fun b => modeKey b < modeKey a) :=
    disjoint_filter_filter disjoint_compl_right
  rw [← card_union_of_disjoint hdisj]
  congr 1
  ext b
  simp only [mem_union, mem_filter, mem_compl, mem_univ, true_and]
  tauto

/-- Phase factor `∏_{b ∈ S} (η_{b.1} · posSign b)` for the bipartite particle-hole
unitary on full Fock space. -/
def phPhase (S : Fock L) : ℂ :=
  ∏ b ∈ S, (bipartiteSign b.1 * posSign b)

lemma star_phPhase (S : Fock L) : star (phPhase S) = phPhase S := by
  unfold phPhase
  rw [star_prod]
  refine prod_congr rfl fun b _ => ?_
  rw [star_mul, star_bipartiteSign, star_posSign, mul_comm]

lemma phPhase_mul_self (S : Fock L) : phPhase S * phPhase S = 1 := by
  unfold phPhase
  rw [← prod_mul_distrib]
  refine prod_eq_one fun b _ => ?_
  calc (bipartiteSign b.1 * posSign b) * (bipartiteSign b.1 * posSign b)
      = (bipartiteSign b.1 * bipartiteSign b.1) * (posSign b * posSign b) := by ring
    _ = 1 := by rw [bipartiteSign_mul_self, posSign_mul_self, mul_one]

/-- Bipartite particle-hole unitary matrix `U_PH |S⟩ = phPhase S |Sᶜ⟩`. -/
def phMatrix (L : ℕ) [NeZero L] : Op (Fock L) :=
  Matrix.of fun T S => if T = Sᶜ then phPhase S else 0

lemma phMatrix_unitary : phMatrix L ∈ unitary (Op (Fock L)) := by
  rw [Unitary.mem_iff]
  constructor
  · ext T S
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single Sᶜ]
    · simp only [Matrix.star_apply, phMatrix, Matrix.of_apply, ite_true, star_ite, star_zero,
        star_phPhase]
      by_cases hTS : T = S
      · subst hTS; simp [phPhase_mul_self]
      · have hc : Sᶜ ≠ Tᶜ := fun h => hTS (compl_injective h).symm
        simp [hc, hTS]
    · intro U _ hUne; simp [phMatrix, hUne]
    · intro h; exact absurd (mem_univ _) h
  · ext T S
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single Tᶜ]
    · simp only [Matrix.star_apply, phMatrix, Matrix.of_apply, compl_compl, ite_true,
        star_ite, star_zero, star_phPhase]
      by_cases hTS : T = S
      · subst hTS; simp [phPhase_mul_self]
      · simp [hTS, Ne.symm hTS]
    · intro U _ hUne
      have hne : T ≠ Uᶜ := fun h => hUne (by rw [h, compl_compl])
      simp [phMatrix, hne]
    · intro h; exact absurd (mem_univ _) h

def phUnitary (L : ℕ) [NeZero L] : unitary (Op (Fock L)) :=
  ⟨phMatrix L, phMatrix_unitary⟩

lemma phMatrix_mul_ann (a : Mode L) :
    phMatrix L * ann a = bipartiteSign a.1 • (cre a * phMatrix L) := by
  ext T S
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases haS : a ∈ S
  · have hL : ∑ U, phMatrix L T U * ann a U S =
        if T = (S.erase a)ᶜ then phPhase (S.erase a) * jwSign a S else 0 := by
      rw [Finset.sum_eq_single (S.erase a)]
      · simp [phMatrix, ann, haS]
      · intro U _ hUne; simp [ann, hUne]
      · intro h; exact absurd (mem_univ _) h
    have hR : ∑ U, cre a T U * phMatrix L U S =
        if T = insert a Sᶜ then jwSign a Sᶜ * phPhase S else 0 := by
      rw [Finset.sum_eq_single Sᶜ]
      · simp [phMatrix, cre_apply, haS]
      · intro U _ hUne; simp [phMatrix, hUne]
      · intro h; exact absurd (mem_univ _) h
    have hset : (S.erase a)ᶜ = insert a Sᶜ := by
      ext x; simp
    rw [hL, hR, hset]
    split_ifs with hT
    · have hph : phPhase S = (bipartiteSign a.1 * posSign a) * phPhase (S.erase a) := by
        conv_lhs => rw [← insert_erase haS]
        unfold phPhase
        rw [prod_insert (notMem_erase a S)]
      rw [hph, ← jwSign_mul_compl a S]
      calc phPhase (S.erase a) * jwSign a S
          = (bipartiteSign a.1 * bipartiteSign a.1) * (jwSign a Sᶜ * jwSign a Sᶜ) *
              (phPhase (S.erase a) * jwSign a S) := by
                rw [bipartiteSign_mul_self, jwSign_mul_self, one_mul, one_mul]
        _ = bipartiteSign a.1 * (jwSign a Sᶜ *
              (bipartiteSign a.1 * (jwSign a S * jwSign a Sᶜ) * phPhase (S.erase a))) := by
                ring
    · simp
  · have hL : ∑ U, phMatrix L T U * ann a U S = 0 := by
      refine sum_eq_zero fun U _ => ?_; simp [ann, haS]
    have hR : ∑ U, cre a T U * phMatrix L U S = 0 := by
      rw [Finset.sum_eq_single Sᶜ]
      · simp [cre_apply, haS]
      · intro U _ hUne; simp [phMatrix, hUne]
      · intro h; exact absurd (mem_univ _) h
    rw [hL, hR, mul_zero]

lemma ph_ann (a : Mode L) :
    adjointBy (phUnitary L) (ann a) = bipartiteSign a.1 • cre a := by
  change phMatrix L * ann a * star (phMatrix L) = bipartiteSign a.1 • cre a
  have hpu : phMatrix L * star (phMatrix L) = 1 := (phUnitary L).property.2
  rw [phMatrix_mul_ann, smul_mul_assoc, Matrix.mul_assoc, hpu, Matrix.mul_one]

lemma ph_cre (a : Mode L) :
    adjointBy (phUnitary L) (cre a) = bipartiteSign a.1 • ann a := by
  have h := congrArg Matrix.conjTranspose (ph_ann a)
  change (adjointBy (phUnitary L) (ann a))ᴴ = _ at h
  have hstar : (adjointBy (phUnitary L) (ann a))ᴴ = adjointBy (phUnitary L) (cre a) := by
    exact (map_star (adjointBy (phUnitary L)) (ann a)).symm
  rw [hstar, Matrix.conjTranspose_smul, star_bipartiteSign, cre,
    Matrix.conjTranspose_conjTranspose] at h
  exact h

lemma ph_num (a : Mode L) :
    adjointBy (phUnitary L) (num a) = 1 - num a := by
  rw [num, map_mul, ph_cre, ph_ann, smul_mul_assoc, mul_smul_comm, smul_smul,
    bipartiteSign_mul_self, one_smul]
  have hcar := car_same a
  rw [← num] at hcar
  exact eq_sub_of_add_eq' hcar

lemma ph_siteCharge (i : Cell L) :
    adjointBy (phUnitary L) (siteCharge i) = -siteCharge i := by
  rw [siteCharge, map_sub, map_add, map_one, ph_num, ph_num]
  abel

lemma ph_totalCharge :
    adjointBy (phUnitary L) (totalCharge L) = -totalCharge L := by
  rw [totalCharge, map_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => ph_siteCharge i

lemma ph_hopTerm_nn (hL : Even L) (i : Cell L) (b : Bool) (s : Spin) :
    adjointBy (phUnitary L) (hopTerm i (i + step b) s) = hopTerm i (i + step b) s := by
  have hne_site : i ≠ i + step b := by
    obtain ⟨k, hk⟩ := hL
    have hL2 : 2 ≤ L := by have := NeZero.pos L; omega
    have h1ne0 : (1 : ZMod L) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      have h1val : (1 : ZMod L).val = 1 % L := by simpa using (ZMod.val_natCast (n := L) 1)
      rw [ZMod.val_zero, h1val, Nat.mod_eq_of_lt (by omega)] at hv
      omega
    intro h
    have hs0 : step (L := L) b = 0 := by
      have h' : i + step b - i = 0 := by rw [← h, sub_self]
      simpa using h'
    cases b
    · exact h1ne0 (congrArg Prod.fst hs0)
    · exact h1ne0 (congrArg Prod.snd hs0)
  have hne_mode : ((i, s) : Mode L) ≠ (i + step b, s) := fun h =>
    hne_site (congrArg Prod.fst h)
  have h1 : adjointBy (phUnitary L) (cre (i, s) * ann (i + step b, s)) =
      cre (i + step b, s) * ann (i, s) := by
    rw [map_mul, ph_cre, ph_ann, smul_mul_assoc, mul_smul_comm, smul_smul,
      bipartiteSign_step hL i b, mul_neg, bipartiteSign_mul_self, neg_one_smul]
    exact (eq_neg_of_add_eq_zero_right (car_ne hne_mode)).symm
  have h2 : adjointBy (phUnitary L) (cre (i + step b, s) * ann (i, s)) =
      cre (i, s) * ann (i + step b, s) := by
    rw [map_mul, ph_cre, ph_ann, smul_mul_assoc, mul_smul_comm, smul_smul,
      bipartiteSign_step hL i b, neg_mul, bipartiteSign_mul_self, neg_one_smul]
    exact (eq_neg_of_add_eq_zero_right (car_ne hne_mode.symm)).symm
  rw [hopTerm, map_add, h1, h2, add_comm]

lemma ph_hubbardH0 (hL : Even L) (t U : ℝ) :
    adjointBy (phUnitary L) (hubbardH0 L t U) = hubbardH0 L t U := by
  rw [hubbardH0, map_add, adjointBy_rsmul, adjointBy_rsmul, map_sum, map_sum]
  congr 1
  · congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [map_sum]
    refine sum_congr rfl fun s _ => ph_hopTerm_nn hL i b s
  · congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul, ph_siteCharge, neg_mul_neg]

/-- Exact evenness of finite-volume Hubbard pressure at `t' = 0` on every even
`L × L` periodic torus. -/
theorem hubbard_pressure_even (hL : Even L) (t U T μ : ℝ) :
    hubbardPressure L t U T (-μ) 0 = hubbardPressure L t U T μ 0 :=
  gcPressure_even_of_unitary (phUnitary L) (ph_hubbardH0 hL t U) ph_totalCharge T μ

end ParticleHoleSymmetry

section NumberConservationAndShift

variable {L : ℕ} [NeZero L]

lemma commute_totalCharge_of_card {M : Op (Fock L)}
    (hM : ∀ T S, M T S ≠ 0 → T.card = S.card) :
    Commute (totalCharge L) M := by
  change totalCharge L * M = M * totalCharge L
  rw [totalCharge_eq_diagR]
  ext T S
  rw [diagR, Hubbard.Ward.Spectral.diag, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h0 : M T S = 0
  · simp [h0]
  · rw [hM T S h0, mul_comm]

lemma commute_totalCharge_cre_ann (a b : Mode L) :
    Commute (totalCharge L) (cre a * ann b) := by
  refine commute_totalCharge_of_card fun T S hne => ?_
  by_contra hcard
  apply hne
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun U _ => ?_
  rw [cre_apply, ann, Matrix.of_apply]
  split_ifs with h1 h2
  · exfalso
    rcases h1 with ⟨haU, rfl⟩
    rcases h2 with ⟨hbS, rfl⟩
    have hc1 := card_insert_of_notMem haU
    have hc2 := card_erase_add_one hbS
    omega
  · simp
  · simp
  · simp

lemma commute_totalCharge_siteCharge (i : Cell L) :
    Commute (totalCharge L) (siteCharge i) := by
  rw [siteCharge]
  exact ((commute_totalCharge_cre_ann (i, 0) (i, 0)).add_right
    (commute_totalCharge_cre_ann (i, 1) (i, 1))).sub_right (Commute.one_right _)

lemma commute_totalCharge_hubbardH0 (t U : ℝ) :
    Commute (totalCharge L) (hubbardH0 L t U) := by
  rw [hubbardH0]
  refine (Commute.smul_right ?_ (-t)).add_right (Commute.smul_right ?_ (U / 2))
  · exact Commute.sum_right _ _ _ fun i _ =>
      Commute.sum_right _ _ _ fun b _ =>
      Commute.sum_right _ _ _ fun s _ =>
      (commute_totalCharge_cre_ann _ _).add_right (commute_totalCharge_cre_ann _ _)
  · exact Commute.sum_right _ _ _ fun i _ =>
      (commute_totalCharge_siteCharge i).mul_right (commute_totalCharge_siteCharge i)

lemma exp_totalCharge_conj_ann (w : ℂ) (a : Mode L) :
    exp (w • totalCharge L) * ann a * exp ((-w) • totalCharge L) =
      Complex.exp (-w) • ann a := by
  have hdiag (z : ℂ) :
      exp (z • totalCharge L) =
        diagonal (fun S : Fock L => Complex.exp (z * ((S.card : ℝ) - (L ^ 2 : ℝ) : ℝ))) := by
    rw [totalCharge_eq_diagR, diagR, Hubbard.Ward.Spectral.diag]
    have hsmul : z • diagonal (fun S : Fock L => (((S.card : ℝ) - (L ^ 2 : ℝ) : ℝ) : ℂ)) =
        diagonal (fun S : Fock L => z * (((S.card : ℝ) - (L ^ 2 : ℝ) : ℝ) : ℂ)) := by
      ext T S; by_cases h : T = S <;> simp [h]
    rw [hsmul, Matrix.exp_diagonal]
    ext T S; by_cases h : T = S
    · subst h; simp [Pi.exp_def, Complex.exp_eq_exp_ℂ]
    · simp [h]
  rw [hdiag w, hdiag (-w)]
  ext T S
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases hcond : a ∈ S ∧ T = S.erase a
  · rcases hcond with ⟨haS, rfl⟩
    have hcard : ((S.erase a).card : ℂ) = (S.card : ℂ) - 1 := by
      have h := card_erase_add_one haS
      have hC : ((S.erase a).card : ℂ) + 1 = (S.card : ℂ) := by exact_mod_cast h
      linear_combination hC
    have hexp :
        Complex.exp (w * (((S.erase a).card : ℝ) - (L ^ 2 : ℝ) : ℝ)) *
          Complex.exp (-w * ((S.card : ℝ) - (L ^ 2 : ℝ) : ℝ)) = Complex.exp (-w) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      rw [hcard]
      ring
    calc Complex.exp (w * (((S.erase a).card : ℝ) - (L ^ 2 : ℝ) : ℝ)) *
            ann a (S.erase a) S *
            Complex.exp (-w * ((S.card : ℝ) - (L ^ 2 : ℝ) : ℝ))
        = (Complex.exp (w * (((S.erase a).card : ℝ) - (L ^ 2 : ℝ) : ℝ)) *
            Complex.exp (-w * ((S.card : ℝ) - (L ^ 2 : ℝ) : ℝ))) * ann a (S.erase a) S := by ring
      _ = Complex.exp (-w) * ann a (S.erase a) S := by rw [hexp]
  · simp [ann, hcond]

/-- Exact finite-volume chemical-potential gauge shift of Heisenberg time
evolution on every CAR annihilator `c = ann a` (§6):
`τ_t^(μ₂)(c) = exp(i (μ₂ - μ₁) t) τ_t^(μ₁)(c)`. -/
theorem hubbard_heisenberg_shift (t U μ₁ μ₂ s : ℝ) (a : Mode L) :
    heisenberg (hubbardH0 L t U - μ₂ • totalCharge L) s (ann a) =
      Complex.exp (Complex.I * ((μ₂ - μ₁ : ℝ) : ℂ) * (s : ℂ)) •
        heisenberg (hubbardH0 L t U - μ₁ • totalCharge L) s (ann a) := by
  let +nondep : NormedAlgebra ℚ (Op (Fock L)) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Op (Fock L))
  let H₁ : Op (Fock L) := hubbardH0 L t U - μ₁ • totalCharge L
  let Δ : ℝ := μ₁ - μ₂
  have hH₂ : hubbardH0 L t U - μ₂ • totalCharge L = H₁ + Δ • totalCharge L := by
    ext T S
    simp only [H₁, Δ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hcomm : Commute H₁ (totalCharge L) :=
    (commute_totalCharge_hubbardH0 t U).symm.sub_left
      ((Commute.refl (totalCharge L)).smul_left μ₁)
  have hcommC (z₁ z₂ : ℂ) : Commute (z₁ • H₁) (z₂ • totalCharge L) :=
    (hcomm.smul_left z₁).smul_right z₂
  let z : ℂ := Complex.I * (s : ℂ)
  have hexp_pos :
      exp (z • (H₁ + Δ • totalCharge L)) =
        exp (z • H₁) * exp ((z * (Δ : ℂ)) • totalCharge L) := by
    rw [smul_add, rsmul_eq_csmul, smul_smul, NormedSpace.exp_add_of_commute (hcommC _ _)]
  have hexp_neg :
      exp ((-z) • (H₁ + Δ • totalCharge L)) =
        exp ((-(z * (Δ : ℂ))) • totalCharge L) * exp ((-z) • H₁) := by
    rw [smul_add, rsmul_eq_csmul, smul_smul, show -z * (Δ : ℂ) = -(z * (Δ : ℂ)) by ring,
      add_comm, NormedSpace.exp_add_of_commute (hcommC _ _).symm]
  rw [heisenberg, heisenberg, hH₂]
  change exp (z • (H₁ + Δ • totalCharge L)) * ann a * exp ((-z) • (H₁ + Δ • totalCharge L)) = _
  rw [hexp_pos, hexp_neg]
  have hassoc :
      exp (z • H₁) * exp ((z * (Δ : ℂ)) • totalCharge L) * ann a *
        (exp ((-(z * (Δ : ℂ))) • totalCharge L) * exp ((-z) • H₁)) =
      exp (z • H₁) *
        (exp ((z * (Δ : ℂ)) • totalCharge L) * ann a * exp ((-(z * (Δ : ℂ))) • totalCharge L)) *
        exp ((-z) • H₁) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, exp_totalCharge_conj_ann, mul_smul_comm, smul_mul_assoc]
  congr 2
  dsimp [z, Δ]
  push_cast; ring

lemma commute_totalCharge_hubbardDiag :
    Commute (totalCharge L) (hubbardDiag L) := by
  rw [hubbardDiag]
  refine Commute.neg_right ?_
  exact Commute.sum_right _ _ _ fun i _ =>
    Commute.sum_right _ _ _ fun b _ =>
    Commute.sum_right _ _ _ fun s _ =>
    (commute_totalCharge_cre_ann _ _).add_right (commute_totalCharge_cre_ann _ _)

/-- Exact finite-volume compressibility / variance identity for the square-torus
Hubbard model (§6): `∂_μ^2 p_L = (⟨N_L^2⟩ - ⟨N_L⟩^2) / (T L^2)`. -/
theorem hubbard_meanCharge_hasDerivAt_var (t U : ℝ) {T : ℝ} (hT : 0 < T) (t' μ : ℝ) :
    let H : Op (Fock L) := hubbardH0 L t U + t' • hubbardDiag L
    let A : Op (Fock L) := (-(1 / T)) • (H - μ • totalCharge L)
    HasDerivAt (meanCharge (L ^ 2 : ℝ) H (totalCharge L) T)
      ((gibbsExp A (totalCharge L * totalCharge L) - (gibbsExp A (totalCharge L)) ^ 2) /
        (T * (L ^ 2 : ℝ))) μ := by
  intro H A
  have hH : H.IsHermitian :=
    (hubbardH0_isHermitian t U).add (isHermitian_rsmul hubbardDiag_isHermitian t')
  have hcomm : Commute H (totalCharge L) :=
    ((commute_totalCharge_hubbardH0 t U).add_right
      (commute_totalCharge_hubbardDiag.smul_right t')).symm
  exact meanCharge_hasDerivAt_mu_comm (vol_pos (L := L)) hT hH totalCharge_isHermitian hcomm μ

/-- Concrete finite-volume verification of `kms_inconsistent_of_shift`:
on any `L × L` full-Fock Hubbard torus at `β > 0` and `μ₁ ≠ μ₂`, the Gibbs
state at `μ₁` is `β`-KMS for `τ^(μ₁)` and cannot be `β`-KMS for `τ^(μ₂)`. -/
theorem hubbard_finite_kms_distinct {β : ℝ} (hβ : 0 < β) (t U : ℝ)
    {μ₁ μ₂ : ℝ} (hne : μ₁ ≠ μ₂) (a : Mode L) :
    let H₁ := hubbardH0 L t U - μ₁ • totalCharge L
    let H₂ := hubbardH0 L t U - μ₂ • totalCharge L
    IsKMS β (gibbsFunctional β H₁) (heisenberg H₁) (ann a) (cre a) ∧
    ¬ IsKMS β (gibbsFunctional β H₁) (heisenberg H₂) (ann a) (cre a) := by
  intro H₁ H₂
  have hH₁ : H₁.IsHermitian :=
    (hubbardH0_isHermitian t U).sub (isHermitian_rsmul totalCharge_isHermitian μ₁)
  have hkms₁ : IsKMS β (gibbsFunctional β H₁) (heisenberg H₁) (ann a) (cre a) :=
    finite_gibbs_isKMS hβ hH₁ (ann a) (cre a)
  refine ⟨hkms₁, fun hkms₂ => ?_⟩
  have hτ0 : heisenberg H₁ 0 (ann a) = ann a := by
    simp [heisenberg]
  exact kms_inconsistent_of_shift hβ (sub_ne_zero.mpr hne.symm)
    (gibbsFunctional_one β hH₁) (car_same a) hτ0
    (fun s => hubbard_heisenberg_shift t U μ₁ μ₂ s a) hkms₁ hkms₂

/-- Boundary seam bonds of the `L × L` torus (horizontal seam `i_x = L - 1`
and vertical seam `i_y = L - 1`). Removing them yields the free-box (open
boundary) Hubbard Hamiltonian. -/
def hubbardSeam (L : ℕ) [NeZero L] (t : ℝ) : Op (Fock L) :=
  (-t) • (∑ j : ZMod L, ∑ s : Spin,
    (hopTerm ((-(1 : ZMod L)), j) ((-(1 : ZMod L), j) + step false) s +
     hopTerm (j, -(1 : ZMod L)) ((j, -(1 : ZMod L)) + step true) s))

def hubbardOpenH0 (L : ℕ) [NeZero L] (t U : ℝ) : Op (Fock L) :=
  hubbardH0 L t U - hubbardSeam L t

lemma hubbardSeam_isHermitian (t : ℝ) : (hubbardSeam L t).IsHermitian := by
  refine isHermitian_rsmul ?_ (-t)
  exact isHermitian_finset_sum _ _ fun j _ =>
    isHermitian_finset_sum _ _ fun s _ =>
      (hopTerm_isHermitian _ _ _).add (hopTerm_isHermitian _ _ _)

lemma norm_hubbardSeam_le (t : ℝ) : ‖hubbardSeam L t‖ ≤ 8 * |t| * (L : ℝ) := by
  rw [hubbardSeam, norm_smul, Real.norm_eq_abs, abs_neg]
  have hsum :
      ‖∑ j : ZMod L, ∑ s : Spin,
        (hopTerm ((-(1 : ZMod L)), j) ((-(1 : ZMod L), j) + step false) s +
         hopTerm (j, -(1 : ZMod L)) ((j, -(1 : ZMod L)) + step true) s)‖ ≤ 8 * (L : ℝ) := by
    calc _ ≤ ∑ j : ZMod L, ‖∑ s : Spin,
          (hopTerm ((-(1 : ZMod L)), j) ((-(1 : ZMod L), j) + step false) s +
           hopTerm (j, -(1 : ZMod L)) ((j, -(1 : ZMod L)) + step true) s)‖ := norm_sum_le _ _
      _ ≤ ∑ j : ZMod L, ∑ s : Spin,
          ‖hopTerm ((-(1 : ZMod L)), j) ((-(1 : ZMod L), j) + step false) s +
           hopTerm (j, -(1 : ZMod L)) ((j, -(1 : ZMod L)) + step true) s‖ :=
            sum_le_sum fun j _ => norm_sum_le _ _
      _ ≤ ∑ _j : ZMod L, ∑ _s : Spin, (4 : ℝ) :=
            sum_le_sum fun j _ => sum_le_sum fun s _ =>
              (norm_add_le _ _).trans ((add_le_add (norm_hopTerm_le_two _ _ _)
                (norm_hopTerm_le_two _ _ _)).trans (by norm_num))
      _ = 8 * (L : ℝ) := by
            simp only [sum_const, card_univ, nsmul_eq_mul, Spin, ZMod.card, Fintype.card_fin]
            push_cast; ring
  calc |t| * _ ≤ |t| * (8 * (L : ℝ)) := mul_le_mul_of_nonneg_left hsum (abs_nonneg t)
    _ = 8 * |t| * (L : ℝ) := by ring

/-- Periodic-torus vs open-boundary (free-box) pressure difference is `O(1 / L)`
uniformly in `T > 0`, `μ`, and `U` (matching review §5). -/
theorem hubbard_periodic_vs_open_pressure (t U : ℝ) {T : ℝ} (hT : 0 < T) (μ : ℝ) :
    |hubbardPressure L t U T μ 0 -
      pressure (L ^ 2 : ℝ) (hubbardOpenH0 L t U - μ • totalCharge L) T| ≤
      8 * |t| / (L : ℝ) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  let A : Op (Fock L) := (-(1 / T)) • (hubbardOpenH0 L t U - μ • totalCharge L)
  let B : Op (Fock L) := (-(1 / T)) • hubbardSeam L t
  have hA : A.IsHermitian :=
    isHermitian_rsmul (((hubbardH0_isHermitian t U).sub (hubbardSeam_isHermitian t)).sub
      (isHermitian_rsmul totalCharge_isHermitian μ)) _
  have hB : B.IsHermitian := isHermitian_rsmul (hubbardSeam_isHermitian t) _
  have hAB : (-(1 / T)) • (hubbardH0 L t U + (0 : ℝ) • hubbardDiag L - μ • totalCharge L) =
      A + B := by
    ext T₁ S₁
    simp only [A, B, hubbardOpenH0, zero_smul, add_zero, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hnorm : ‖B‖ ≤ (1 / T) * (8 * |t| * (L : ℝ)) := by
    rw [show ‖B‖ = (1 / T) * ‖hubbardSeam L t‖ by
      simp only [B, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos one_pos hT)]]
    exact mul_le_mul_of_nonneg_left (norm_hubbardSeam_le t) (div_pos one_pos hT).le
  have hlog := abs_log_partOp_sub_le hA hB hnorm
  rw [hubbardPressure, gcPressure, pressure, pressure, hAB, ← mul_sub, abs_mul,
    abs_of_pos (div_pos hT (vol_pos (L := L)))]
  calc (T / (L ^ 2 : ℝ)) * |Real.log (partOp (A + B)) - Real.log (partOp A)|
      ≤ (T / (L ^ 2 : ℝ)) * ((1 / T) * (8 * |t| * (L : ℝ))) :=
        mul_le_mul_of_nonneg_left hlog (div_pos hT (vol_pos (L := L))).le
    _ = 8 * |t| / (L : ℝ) := by field_simp [hT.ne', hLpos.ne']

end NumberConservationAndShift

#print axioms car_same
#print axioms car_ne
#print axioms norm_hubbardDiag_le
#print axioms hubbard_pressure_lip_temp
#print axioms hubbard_pressure_lip_t'
#print axioms hubbard_pressure_strictConvex_mu
#print axioms hubbard_existsUnique_mu
#print axioms hubbard_pressure_even
#print axioms hubbard_heisenberg_shift
#print axioms hubbard_meanCharge_hasDerivAt_var
#print axioms hubbard_finite_kms_distinct
#print axioms hubbard_periodic_vs_open_pressure

end Hubbard.Density
