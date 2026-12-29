/-
Adapted from Benedikt Fauseweh, FullDensity.lean, 2026, Zenodo
https://doi.org/10.5281/zenodo.25394137 (CC BY 4.0)
https://creativecommons.org/licenses/by/4.0/
Changes by manybody-lab: split modules, expose intermediate lemmas and
port to Lean/mathlib 4.37.1 for reuse. See PROVENANCE.md.
-/
module

public import NoGo.Original.Cost

@[expose] public section

variable {Δ : ℕ}
noncomputable section

/-! ## Exact spin covariance on a segment -/

namespace Hubbard.GraphPair
open Reflect Finset SpinTurn Pseudospin
variable {L : Graph Δ} {m : ℕ} {i : Site L} {x z : State L} {b U : ℝ} {R : Op L} {t : ℂ}

def entry (m : ℕ) (i : Site L) (u v : State L) (a c : Spin) :=
  overlap u (lineOp (SpinBound.flip a c) m i v)

lemma entry_sum (m : ℕ) (i : Site L) (u v : State L) (a c : Spin) :
    entry m i u v a c =
    (m:ℂ)⁻¹ * ∑ k : Fin m, (checker (lineSite i k):ℂ) *
      overlap (ann (lineSite i k,a) u) (ann (lineSite i k,c) v) := by
  simp only [entry, lineOp, SpinBound.flip, LinearMap.smul_apply, LinearMap.sum_apply,
    mul_apply_eq_comp, ov_smul, ov_sum, adj_ann]

lemma ex (m : ℕ) (i : Site L) (u v : State L) :
    dotR u (sx m i v) = ((entry m i u v 1 0).re + (entry m i u v 0 1).re)/2 := by
  change dotR u (((2:ℂ)⁻¹ • (lineOp (SpinBound.flip 1 0) m i +
    lineOp (SpinBound.flip 0 1) m i) : Op L) v) = _
  simp [dotR, entry, ov_smul, ov_add, Complex.mul_re]
  ring

lemma ey (m : ℕ) (i : Site L) (u v : State L) :
    dotR u (sy m i v) = ((entry m i u v 1 0).im - (entry m i u v 0 1).im)/2 := by
  change dotR u (((2:ℂ)⁻¹ • ((-Complex.I) • lineOp (SpinBound.flip 1 0) m i +
    Complex.I • lineOp (SpinBound.flip 0 1) m i) : Op L) v) = _
  simp only [dotR, entry, LinearMap.smul_apply, LinearMap.add_apply, ov_smul, ov_add]
  simp [Complex.mul_re, Complex.mul_im]
  ring

lemma ez (m : ℕ) (i : Site L) (u v : State L) :
    dotR u (sz m i v) = ((entry m i u v 0 0).re - (entry m i u v 1 1).re)/2 := by
  simp [dotR, sz, longitudinal, entry, ov_smul, ov_sub, Complex.mul_re]
  ring

lemma phase_entry (hr : IsUnitary R) (hf : Phases R m i t)
    (u v : State L) (a c : Spin) :
    entry m i (R u) (R v) a c =
      (star (t^a.val) * t^c.val) * entry m i u v a c := by
  have hh (k : Fin m) (y : State L) (s : Spin) :
      ann (lineSite i k,s) (R y) = t^s.val • R (ann (lineSite i k,s) y) := by
    fin_cases s
    · simpa using (hf k y).1
    · simpa using (hf k y).2
  rw [entry_sum, entry_sum, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Fintype.sum_congr
  intro k
  rw [hh, hh, ov_smul_left, ov_smul, hr]
  ring

lemma phase_spin (hr : IsUnitary R) (ht : ‖t‖ = 1) (hf : Phases R m i t)
    (u v : State L) :
    dotR (R u) (sx m i (R v)) = t.re*dotR u (sx m i v) + t.im*dotR u (sy m i v) ∧
    dotR (R u) (sy m i (R v)) = t.re*dotR u (sy m i v) - t.im*dotR u (sx m i v) ∧
    dotR (R u) (sz m i (R v)) = dotR u (sz m i v) := by
  have h : star t * t = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ht]
    simp
  simp only [ex, ey, ez, phase_entry hr hf, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    star_one, one_mul, mul_one, h]
  simp [Complex.mul_re, Complex.mul_im]
  constructor <;> ring

lemma ov_sumL (u v w : State L) : overlap (u+v) w = overlap u w + overlap v w := by
  rw [← ov_flip, ov_add, star_add, ov_flip, ov_flip]

lemma ov_diffL (u v w : State L) : overlap (u-v) w = overlap u w - overlap v w := by
  rw [← ov_flip, ov_sub, star_sub, ov_flip, ov_flip]

lemma turn_entry (hr : IsUnitary R) (hs : ∀ j, Spins R j)
    (m : ℕ) (i : Site L) (u v : State L) :
    let a := entry m i u v
    let d := entry m i (R u) (R v)
    d 0 0 = (a 0 0 + a 0 1 + a 1 0 + a 1 1)/2 ∧
    d 1 0 = (a 1 0 + a 1 1 - a 0 0 - a 0 1)/2 ∧
    d 0 1 = (a 0 1 - a 0 0 + a 1 1 - a 1 0)/2 ∧
    d 1 1 = (a 1 1 - a 1 0 - a 0 1 + a 0 0)/2 := by
  unfold IsUnitary at hr
  have hh : star halfRoot = halfRoot := by simp [halfRoot]
  simp only [entry_sum, ← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    mul_div_assoc, Finset.sum_div]
  refine ⟨?_,?_,?_,?_⟩ <;> congr 1 <;> apply Fintype.sum_congr <;> intro k <;>
    simp only [fun j => (hs j u).1, fun j => (hs j v).1, fun j => (hs j u).2,
      fun j => (hs j v).2, ov_smul_left, ov_smul, hr, hh,
      ov_sumL, ov_diffL, ov_add, ov_sub, ← mul_assoc halfRoot halfRoot,
      ← pow_two halfRoot, halfRoot_sq] <;> ring

lemma turn_spin (hr : IsUnitary R) (hs : ∀ j, Spins R j)
    (m : ℕ) (i : Site L) (u v : State L) :
    dotR (R u) (sx m i (R v)) = -dotR u (sz m i v) ∧
    dotR (R u) (sy m i (R v)) = dotR u (sy m i v) ∧
    dotR (R u) (sz m i (R v)) = dotR u (sx m i v) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := turn_entry hr hs m i u v
  simp only [ex,ey,ez,h₁,h₂,h₃,h₄, div_eq_mul_inv]
  simp [Complex.mul_re, Complex.mul_im]
  refine ⟨?_,?_,?_⟩ <;> ring

lemma turn_energy (hr : IsUnitary R) (hs : ∀ j, Spins R j) (U : ℝ) (x z : State L) :
    excess U x (R z) = excess U x z := by
  simp only [excess, grand, LinearMap.sub_apply, LinearMap.smul_apply, dr_sub, dotR_rmul,
    ham_energy, spin_energy hr hs, spin_number hr hs]

def phaseMap (t : ℂ) : Op L where
  toFun := phaseDown t
  map_add' u v := by
    funext S
    simp only [phaseDown, Pi.add_apply, mul_add]
  map_smul' c u := by
    funext S
    simp only [phaseDown, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]

lemma phase_unitary (ht : ‖t‖ = 1) : IsUnitary (phaseMap (L:=L) t) := phaseDown_ov ht

lemma phase_energy (ht : ‖t‖ = 1) (U : ℝ) (x z : State L) :
    excess U x (phaseMap t z) = excess U x z := by
  unfold excess
  congr 1
  simp only [grand, LinearMap.sub_apply, LinearMap.smul_apply, dr_sub, dotR_rmul, ham_energy]
  exact (phaseDown_equiv ht z).2 U (U/2)

lemma phase_acts (t : ℂ) (m : ℕ) (i : Site L) : Phases (phaseMap t) m i t := by
  have h (x : State L) (a : Mode L) :
      ann a (phaseMap t x) = t ^ a.2.val • phaseMap t (ann a x) := phaseDown_ann t x a
  intro k y
  simp only [h, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, and_self]

/-! ## Pair amplitudes under one global rotation (Appendix G)

The same two-dimensional matrix notation applies to the spin and
particle–hole doublets. Products of rotations are handled before estimating
the amplitudes, so the factor two occurs only once. -/

namespace Rotation
open scoped Matrix

abbrev Doublet (L : Graph Δ) := Site L → Spin → Op L
def spin (L : Graph Δ) : Doublet L := fun i s => ann (i,s)
def particleHole (L : Graph Δ) : Doublet L :=
  fun i s => if s = 0 then ann (i,0) else hole i

def quarter : Mat Spin := !![halfRoot, halfRoot; -halfRoot, halfRoot]
def phase (t : ℂ) : Mat Spin := !![1, 0; 0, t]

structure Implements (C : Doublet L) (S : Mat Spin) (W : Op L) : Prop where
  columns : Sᴴ * S = 1
  unitary : IsUnitary W
  acts : ∀ i s z, C i s (W z) = ∑ t, S s t • W (C i t z)
  energy : ∀ U x z, excess U x (W z) = excess U x z

variable {S T : Mat Spin} {W Z : Op L} {C : Doublet L}

lemma columns_mul (hS : Sᴴ * S = 1) (hT : Tᴴ * T = 1) :
    (S*T)ᴴ * (S*T) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ, hS, one_mul, hT]

lemma Implements.mul (h : Implements C S W) (g : Implements C T Z) :
    Implements C (S*T) (W*Z) := by
  refine ⟨columns_mul h.columns g.columns, fun u v => (h.unitary _ _).trans (g.unitary u v),
    ?_, fun U x z => (h.energy U x _).trans (g.energy U x z)⟩
  intro i s z
  simp only [mul_apply_eq_comp, h.acts, g.acts, map_sum, map_smul, smul_sum,
    smul_smul, Matrix.mul_apply, sum_smul]
  rw [sum_comm]

lemma phase_columns (ht : ‖t‖ = 1) : (phase t)ᴴ * phase t = 1 := by
  have ht' : (starRingEnd ℂ) t * t = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ht]
    simp
  ext s u : 1
  fin_cases s <;> fin_cases u <;>
    simp [phase, Matrix.mul_apply, Fin.sum_univ_two, ht']

lemma quarter_columns : quarterᴴ * quarter = 1 := by
  have hh : (starRingEnd ℂ) halfRoot = halfRoot := by simp [halfRoot]
  ext s u : 1
  fin_cases s <;> fin_cases u <;>
    simp [quarter, Matrix.mul_apply, Fin.sum_univ_two,
      hh, ← pow_two, halfRoot_sq] <;> norm_num

lemma spin_phase (ht : ‖t‖ = 1) : Implements (spin L) (phase t) (phaseMap t) := by
  refine ⟨phase_columns ht, phase_unitary ht, ?_, phase_energy ht⟩
  intro i s z
  have h : ann (i,s) (phaseMap t z) = t ^ s.val • phaseMap t (ann (i,s) z) :=
    phaseDown_ann t z (i,s)
  fin_cases s <;> simpa [spin, phase, Fin.sum_univ_two] using h

lemma spin_quarter (hr : IsUnitary R) (hs : ∀ j, Spins R j) :
    Implements (spin L) quarter R := by
  refine ⟨quarter_columns, hr, ?_, turn_energy hr hs⟩
  intro i s z
  fin_cases s
  · simpa [spin, quarter, Fin.sum_univ_two, smul_add] using (hs i z).1
  · simpa [spin, quarter, Fin.sum_univ_two, smul_sub, sub_eq_neg_add] using (hs i z).2

def amplitudes (f : Family L) (m : ℕ) (i : Site L) (z : State L) : Mat Spin :=
  Matrix.of fun s t => amp f s t m i z

/-- Spin covariance of the entire matrix Φ. The right factor is a
transpose, since both fields are annihilation operators. -/
theorem covariance (h : Implements (spin L) S W) (f : Family L) (m : ℕ) (i : Site L)
    (z : State L) :
    amplitudes f m i (W z) = S * amplitudes f m i z * Sᵀ := by
  have a (k : Site L) (s : Spin) (y : State L) :
      ann (k,s) (W y) = ∑ t, S s t • W (ann (k,t) y) := h.acts k s y
  ext s t : 1
  simp only [amplitudes, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fin.sum_univ_two, amp_sum, pairOp, packet, mul_apply_eq_comp, LinearMap.sum_apply,
    LinearMap.smul_apply, a, map_add, map_smul, ov_sum, ov_smul, ov_add, h.unitary _ _,
    mul_sum, sum_mul, ← sum_add_distrib]
  apply Fintype.sum_congr
  intro k
  apply Fintype.sum_congr
  intro j
  ring

lemma column_sum (h : Sᴴ * S = 1) (s : Spin) : ∑ u, ‖S u s‖ ≤ Real.sqrt 2 := by
  have hh := reflection_row_sq Sᴴ s
  simp only [Matrix.conjTranspose_conjTranspose, h, Matrix.one_apply_eq,
    Matrix.conjTranspose_apply, norm_star] at hh
  have he : ∑ u, ‖S u s‖ ^ 2 = 1 := by exact_mod_cast hh.symm
  apply Real.le_sqrt_of_sq_le
  have hb := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun u => ‖S u s‖)
  simpa [he,Spin] using hb

def q (f : Family L) (m : ℕ) (i : Site L) (z : State L) : ℝ :=
  (univ : Finset (Spin × Spin)).sup' univ_nonempty (fun a => ‖amp f a.1 a.2 m i z‖)

lemma le_q (f : Family L) (m : ℕ) (i : Site L) (z : State L) (s t : Spin) :
    ‖amp f s t m i z‖ ≤ q f m i z :=
  le_sup' (fun a : Spin × Spin => ‖amp f a.1 a.2 m i z‖) (mem_univ (s,t))

/-- Equation (qrot). Each of the two column sums costs at most √2. -/
theorem qrot (h : Implements (spin L) S W) (f : Family L) (m : ℕ) (i : Site L)
    (z : State L) : q f m i z ≤ 2*q f m i (W z) := by
  let A := amplitudes f m i z
  let B := amplitudes f m i (W z)
  let p := q f m i (W z)
  have hp : 0 ≤ p := (norm_nonneg _).trans (le_q f m i (W z) 0 0)
  have ha : A = Sᴴ * B * Sᴴᵀ := by
    unfold B A
    rw [covariance h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.columns, one_mul,
      Matrix.mul_assoc, ← Matrix.transpose_mul, h.columns, Matrix.transpose_one, mul_one]
  refine sup'_le _ _ (fun ⟨s,t⟩ _ => ?_)
  change ‖A s t‖ ≤ 2*p
  rw [ha, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, sum_mul]
  calc
    _ ≤ ∑ v, ∑ u, ‖S u s‖ * p * ‖S v t‖ := by
      refine sum_le_sum (fun v _ => (norm_sum_le _ _).trans ?_)
      refine sum_le_sum (fun u _ => ?_)
      rw [norm_mul, norm_mul, norm_star, norm_star]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_q f m i (W z) u v) (norm_nonneg _)) (norm_nonneg _)
    _ = (∑ u, ‖S u s‖) * p * (∑ v, ‖S v t‖) := by rw [mul_sum]; simp only [sum_mul]
    _ ≤ Real.sqrt 2 * p * Real.sqrt 2 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (column_sum h.columns s) hp)
        (column_sum h.columns t) (by positivity) (by positivity)
    _ = 2*p := by rw [mul_right_comm, ← pow_two, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

lemma quarter_sq : quarter * quarter = !![0, 1; -1, 0] := by
  ext s u : 1
  fin_cases s <;> fin_cases u <;>
    simp [quarter, Matrix.mul_apply, Fin.sum_univ_two, ← pow_two, halfRoot_sq] <;> norm_num

lemma swap (hr : IsUnitary R) (ht : ∀ j, Spins R j) (f : Family L)
    (m : ℕ) (i : Site L) (z : State L) :
    amp f 0 1 m i (R (R z)) = -amp f 1 0 m i z ∧
    amp f 0 0 m i (R (R z)) = amp f 1 1 m i z := by
  have h := spin_quarter hr ht
  have he := covariance (h.mul h) f m i z
  rw [quarter_sq, mul_apply_eq_comp] at he
  change amplitudes f m i (R (R z)) 0 1 = _ ∧ amplitudes f m i (R (R z)) 0 0 = _
  rw [he]
  simp [amplitudes, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨rfl,rfl⟩

end Rotation

lemma perpendicular (a b : ℝ) :
    ∃ t : ℂ, ‖t‖ = 1 ∧ t.re*a + t.im*b = 0 := by
  let w : ℂ := ⟨-b,a⟩
  by_cases hw : w = 0
  · have ha : a = 0 := congrArg Complex.im hw
    exact ⟨1,norm_one,by simp [ha]⟩
  refine ⟨((‖w‖:ℂ)⁻¹) * w, ?_, ?_⟩
  · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  · rw [← Complex.ofReal_inv, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_im, Complex.ofReal_re, show w.re = -b from rfl, show w.im = a from rfl]
    ring

namespace Rotation
open scoped Matrix
variable {S T : Mat Spin} {W : Op L} {C : Doublet L}

/-- Polarizing the quadratic form gives commutation with G. -/
theorem Implements.commute (h : Implements C S W) (U : ℝ) : Commute (grand U) W := by
  have bilinear (v z : State L) : dotR (W v) (grand U (W z)) = dotR v (grand U z) := by
    have e (y : State L) := h.energy U z y
    have h₁ := e (v+z)
    have h₂ := e v
    have h₃ := e z
    simp only [excess, map_add, dr_add_left, dotR_add] at h₁ h₂ h₃
    linarith only [h₁,h₂,h₃,grand_symm U (W v) (W z),grand_symm U v z]
  show grand U * W = W * grand U
  apply LinearMap.ext
  intro z
  rw [mul_apply_eq_comp,mul_apply_eq_comp]
  by_contra hn
  have hp := dotR_pos (sub_ne_zero.mpr hn)
  obtain ⟨v,hv⟩ := h.unitary.onto (grand U (W z) - W (grand U z))
  rw [← hv] at hp
  have hvv : dotR (W v) (W v) = 0 := by
    calc
      _ = dotR (W v) (grand U (W z) - W (grand U z)) := congrArg (dotR (W v)) hv
      _ = 0 := by rw [dr_sub, bilinear, h.unitary.dot, sub_self]
  exact (ne_of_gt hp) hvv

lemma unit_norm {x : ℂ} (h : star x * x = 1) : ‖x‖ = 1 := by
  have e := congrArg norm h
  rw [norm_mul, norm_star, norm_one] at e
  nlinarith only [e,norm_nonneg x]

/-- Rotate a column so that its two entries have equal norm. -/
lemma balance (x y : ℂ) :
    ∃ d : ℂ, ‖d‖ = 1 ∧ ‖x + d*y‖ = ‖-x + d*y‖ := by
  let c := y * star x
  obtain ⟨d,hd,he⟩ := perpendicular c.re (-c.im)
  refine ⟨d,hd,?_⟩
  have hr : ((d*y) * star x).re = 0 := by
    rw [mul_assoc, Complex.mul_re]
    unfold c at he
    linarith only [he]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im]
  simp only [Complex.mul_re (d*y), Complex.star_def, Complex.conj_re, Complex.conj_im] at hr
  linear_combination 4 * hr

lemma match_phase {x y : ℂ} (h : ‖x‖ = ‖y‖) : ∃ t : ℂ, ‖t‖ = 1 ∧ t*y = x := by
  by_cases hy : y = 0
  · have hx : x = 0 := norm_eq_zero.mp (h.trans (by simp [hy]))
    exact ⟨1,norm_one,by simp [hx,hy]⟩
  exact ⟨x/y, by rw [norm_div,h,div_self (norm_ne_zero_iff.mpr hy)],div_mul_cancel₀ _ hy⟩

lemma diagonal (h : Sᴴ * S = 1) (hz : S 1 0 = 0) :
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ S = !![u, 0; 0, v] := by
  have h₀ := congrArg (fun A : Mat Spin => A 0 0) h
  have h₁ := congrArg (fun A : Mat Spin => A 0 1) h
  have h₂ := congrArg (fun A : Mat Spin => A 1 1) (mul_eq_one_comm.mp h)
  simp [Matrix.mul_apply, Fin.sum_univ_two, hz] at h₀ h₁ h₂
  have hu : ‖S 0 0‖ = 1 := unit_norm h₀
  have hv : ‖S 1 1‖ = 1 := unit_norm ((mul_comm _ _).trans h₂)
  have he : S 0 1 = 0 := h₁.resolve_left (by intro h'; simp [h'] at hu)
  refine ⟨_,_,hu,hv,?_⟩
  ext s t : 1
  fin_cases s <;> fin_cases t <;> simp [hz,he]

/-- A Givens elimination for U(2), using only two elementary Fock-space
rotations. Two phases and two quarter turns reduce the first column to a
multiple of the first basis vector. Unitarity makes the result diagonal. -/
theorem induction (P : Mat Spin → Prop) (q : P quarter)
    (p : ∀ t : ℂ, ‖t‖ = 1 → P (phase t)) (mul : ∀ {A B}, P A → P B → P (A*B))
    (h : Sᴴ * S = 1) : P S := by
  have adjQuarter : P quarterᴴ := by
    have e : quarterᴴ = phase (-1) * quarter * phase (-1) := by
      have hh : (starRingEnd ℂ) halfRoot = halfRoot := by simp [halfRoot]
      ext s t : 1
      fin_cases s <;> fin_cases t <;> simp [quarter,phase,Matrix.mul_apply,Fin.sum_univ_two,hh]
    rw [e]
    exact mul (mul (p _ (by simp)) q) (p _ (by simp))
  have adjPhase (t : ℂ) (ht : ‖t‖ = 1) : P (phase t)ᴴ := by
    have e : (phase t)ᴴ = phase (star t) := by
      ext s u : 1
      fin_cases s <;> fin_cases u <;> simp [phase]
    rw [e]
    exact p _ ((norm_star _).trans ht)
  obtain ⟨d,hd,he⟩ := balance (S 0 0) (S 1 0)
  let B := quarter * (phase d * S)
  have hb : ‖B 0 0‖ = ‖B 1 0‖ := by
    have bx : B 0 0 = halfRoot * (S 0 0 + d*S 1 0) := by
      simp only [B,Matrix.mul_apply,Fin.sum_univ_two]
      simp [quarter,phase,mul_add]
    have by' : B 1 0 = halfRoot * (-S 0 0 + d*S 1 0) := by
      simp only [B,Matrix.mul_apply,Fin.sum_univ_two]
      simp [quarter,phase,mul_add]
    rw [bx,by',norm_mul,norm_mul,he]
  obtain ⟨e,he',hy⟩ := match_phase hb
  let T := quarter * (phase e * (quarter * phase d))
  have ht : Tᴴ * T = 1 :=
    columns_mul quarter_columns (columns_mul (phase_columns he')
      (columns_mul quarter_columns (phase_columns hd)))
  have hz : (T*S) 1 0 = 0 := by
    change ((quarter * (phase e * (quarter * phase d))) * S) 1 0 = 0
    rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
    change (quarter * (phase e * B)) 1 0 = 0
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    simp [quarter,phase,hy]
  obtain ⟨u,v,hu,hv,hdiag⟩ := diagonal (columns_mul ht h) hz
  have hdg : !![u, 0; 0, v] =
      (quarter * quarter) * phase (-u) * (quarter * quarter) * phase (-v) := by
    rw [quarter_sq]
    ext s t : 1
    fin_cases s <;> fin_cases t <;> simp [phase, Matrix.mul_apply, Fin.sum_univ_two]
  have pt : P Tᴴ := by
    simp only [T,Matrix.conjTranspose_mul]
    exact mul (mul (mul (adjPhase d hd) adjQuarter) (adjPhase e he')) adjQuarter
  have pd : P (T*S) := by
    rw [hdiag,hdg]
    exact mul (mul (mul (mul q q) (p _ (by simpa using hu))) (mul q q)) (p _ (by simpa using hv))
  simpa only [← Matrix.mul_assoc, ht, one_mul] using mul pt pd

end Rotation

/-! ## Vacuum normalization of the two rotations

The elementary rotations determine the implementing unitary up to a
scalar phase. We fix this phase using the vacuum from Appendix G and
verify the map on every product of rotated creation operators.
-/

namespace Rotation
variable {S : Mat Spin} {W : Op L}

/-- The two choices of reference configuration are the empty lattice
and the state with every down-spin mode occupied. -/
def reference (holes : Bool) (L : Graph Δ) : Finset (Mode L) :=
  univ.filter (fun a => holes = true ∧ a.2 = 1)

def vacuum (holes : Bool) (L : Graph Δ) : State L := basisVector (reference holes L)

def fields (holes : Bool) (L : Graph Δ) : Doublet L :=
  if holes then particleHole L else spin L

def creators (holes : Bool) (L : Graph Δ) : Doublet L :=
  fun i s => if holes = true ∧ s = 1 then (checker i:ℂ) • ann (i,1) else cre (i,s)

lemma ann_zero (a : Mode L) (y : State L) :
    ann a y = 0 ↔ ∀ s, y s ≠ 0 → a ∉ s := by
  constructor
  · intro h s hy ha
    have e : number a y = 0 := by rw [number,mul_apply_eq_comp,h,map_zero]
    have hs := congrFun e s
    rw [number_diag, ite_eq_left ha] at hs
    exact hy hs
  · intro h
    funext s
    have e : y (insert a s) = 0 := by
      by_contra hn
      exact h _ hn (mem_insert_self _ _)
    simp [ann_apply,annihilate,e]

lemma cre_zero (a : Mode L) (y : State L) :
    cre a y = 0 ↔ ∀ s, y s ≠ 0 → a ∈ s := by
  constructor
  · intro h s hy
    by_contra ha
    have e : number a y = y := by
      have hh := DFunLike.congr_fun (car_same a) y
      simp only [LinearMap.add_apply,mul_apply_eq_comp,h,map_zero,zero_add,one_apply_eq_self] at hh
      exact hh
    have hs := congrFun e s
    rw [number_diag, ite_eq_right ha] at hs
    exact hy hs.symm
  · intro h
    funext s
    have e : y (s.erase a) = 0 := by
      by_contra hn
      exact notMem_erase _ _ (h _ hn)
    change (if a ∈ s then Hubbard.GraphPair.phase a s * y (s.erase a) else 0) = 0
    simp [e]

lemma zero_iff (holes : Bool) (i : Site L) (s : Spin) (y : State L) :
    fields holes L i s y = 0 ↔ ∀ A, y A ≠ 0 → ((i,s) ∈ A ↔ (i,s) ∈ reference holes L) := by
  have hn : checker i ≠ 0 := by
    intro h
    have he := checker_sq i
    simp [h] at he
  cases holes <;> fin_cases s <;>
    simp [fields,spin,particleHole,hole,reference,ann_zero,cre_zero,hn]

lemma unique_vacuum (holes : Bool) (y : State L) :
    (∀ i s, fields holes L i s y = 0) ↔ ∃ c : ℂ, y = c • vacuum holes L := by
  constructor
  · intro h
    refine ⟨y (reference holes L),?_⟩
    funext A
    by_cases ha : reference holes L = A
    · simp [vacuum,basisVector,ha]
    have hy : y A = 0 := by
      by_contra hn
      apply ha
      ext ⟨i,s⟩
      exact ((zero_iff holes i s y).mp (h i s) A hn).symm
    simp [vacuum,basisVector,ha,hy]
  · rintro ⟨c,rfl⟩ i s
    apply (zero_iff _ _ _ _).mpr
    intro A hn
    by_cases ha : reference holes L = A
    · rw [ha]
    simp [vacuum,basisVector,ha] at hn

lemma adj_fields (holes : Bool) (i : Site L) (s : Spin) (u v : State L) :
    overlap (fields holes L i s u) v = overlap u (creators holes L i s v) := by
  cases holes <;> fin_cases s <;>
    simp [fields,creators,spin,particleHole,hole,adj_ann]
  change overlap ((checker i:ℂ) • cre (i,1) u) v = overlap u ((checker i:ℂ) • ann (i,1) v)
  rw [ov_smul_left,ov_smul,adj_cre]
  simp

def rotatedCreators (holes : Bool) (S : Mat Spin) (L : Graph Δ) : Doublet L :=
  fun i s => ∑ t, star (S s t) • creators holes L i t

/-- Apply the specified list of creation operators to the reference state. -/
def generate (D : Doublet L) (v : State L) : List (Mode L) → State L
  | [] => v
  | a :: xs => D a.1 a.2 (generate D v xs)

def CarriesBasis (holes : Bool) (S : Mat Spin) (W : Op L) : Prop :=
  ∀ xs, W (generate (rotatedCreators holes S L) (vacuum holes L) xs) =
    generate (creators holes L) (vacuum holes L) xs

lemma carries {holes : Bool} (h : Implements (fields holes L) S W)
    (hv : W (vacuum holes L) = vacuum holes L) : CarriesBasis holes S W := by
  have he (i : Site L) (s : Spin) (v : State L) :
      W (rotatedCreators holes S L i s v) = creators holes L i s (W v) := by
    have e (y : State L) : overlap y (W (rotatedCreators holes S L i s v)) =
        overlap y (creators holes L i s (W v)) := by
      obtain ⟨u,rfl⟩ := h.unitary.onto y
      rw [h.unitary,← adj_fields,h.acts]
      simp only [rotatedCreators,LinearMap.sum_apply,LinearMap.smul_apply,ov_sum_left,
        ov_smul_left,h.unitary _ _,adj_fields,ov_sum,ov_smul]
    by_contra hn
    have ht := dotR_pos (sub_ne_zero.mpr hn)
    rw [dotR,ov_sub,e,sub_self] at ht
    exact lt_irrefl _ ht
  intro xs
  induction xs with
  | nil => exact hv
  | cons a xs ih => rw [generate, generate, he, ih]

lemma phase_overlap {d : ℂ} (hd : ‖d‖ = 1) (u v : State L) :
    overlap (d • u) (d • v) = overlap u v := by
  rw [ov_smul,ov_smul_left,← mul_assoc,Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,hd]
  simp

lemma normalize {holes : Bool} (h : Implements (fields holes L) S W) :
    ∃ d : ℂ, ‖d‖ = 1 ∧ Implements (fields holes L) S (d • W) ∧ CarriesBasis holes S (d • W) := by
  let v := vacuum holes L
  have hv : overlap v v = 1 := by simp [v,vacuum,basisVector,overlap]
  have hv₀ := (unique_vacuum holes v).mpr ⟨1,(one_smul _ _).symm⟩
  have he : ∀ i s, fields holes L i s (W v) = 0 := by
    intro i s
    simp only [h.acts,hv₀,map_zero,smul_zero,sum_const_zero]
  obtain ⟨c,hc⟩ := (unique_vacuum holes _).mp he
  change W v = c • v at hc
  have e := h.unitary v v
  rw [hc,ov_smul_left,ov_smul,hv,mul_one] at e
  have hd : ‖star c‖ = 1 := (norm_star _).trans (unit_norm e)
  have hg : Implements (fields holes L) S (star c • W) := by
    refine ⟨h.columns,fun u y => (phase_overlap hd _ _).trans (h.unitary u y),?_,?_⟩
    · intro i s y
      simp only [LinearMap.smul_apply, map_smul, h.acts, smul_sum, smul_comm (star c)]
    · intro U x z
      rw [← h.energy U x z]
      simp only [excess,dotR,LinearMap.smul_apply,map_smul,phase_overlap hd]
  refine ⟨_,hd,hg,carries hg ?_⟩
  change star c • W v = v
  rw [hc,smul_smul,e,one_smul]

end Rotation

namespace Rotation
open scoped Matrix
variable {S : Mat Spin} {W Z : Op L}

abbrev Matrix3 := Matrix (Fin 3) (Fin 3) ℝ

def coordinates (m : ℕ) (i : Site L) (u v : State L) : Fin 3 → ℝ :=
  ![dotR u (sx m i v),dotR u (sy m i v),dotR u (sz m i v)]

/-- Equation (Jrot) on all real matrix elements, hence on the operators. -/
structure Rotates (W : Op L) (O : Matrix3) : Prop where
  orthogonal : Oᵀ * O = 1
  orientation : O.det = 1
  action : ∀ (m : ℕ) (i : Site L) (u v : State L),
    coordinates m i (W u) (W v) = O *ᵥ coordinates m i u v

lemma Rotates.mul {O P : Matrix3} (hw : Rotates W O) (hz : Rotates Z P) :
    Rotates (W*Z) (O*P) := by
  refine ⟨?_,?_,?_⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ, hw.orthogonal,
      one_mul, hz.orthogonal]
  · rw [Matrix.det_mul,hw.orientation,hz.orientation,one_mul]
  · intro m i u v
    rw [mul_apply_eq_comp,mul_apply_eq_comp,hw.action,hz.action,Matrix.mulVec_mulVec]

lemma Rotates.variance {O : Matrix3} (ho : Rotates W O) (hw : IsUnitary W)
    (m : ℕ) (i : Site L) (z : State L) : totalVariance m i (W z) = totalVariance m i z := by
  apply totalVariance_rotate hw
  intro v
  have sq (x y : State L) :
      spinsq m i x y = coordinates m i x y ⬝ᵥ coordinates m i x y := by
    simp [coordinates,spinsq,dotProduct,Fin.sum_univ_three,pow_two]
  rw [sq,sq,ho.action,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec,ho.orthogonal,Matrix.one_mulVec]

def phase3 (t : ℂ) : Matrix3 := !![t.re, t.im, 0; -t.im, t.re, 0; 0, 0, 1]
def quarter3 : Matrix3 := !![0, 0, -1; 0, 1, 0; 1, 0, 0]

lemma phase_rotates (ht : ‖t‖ = 1) : Rotates (phaseMap (L:=L) t) (phase3 t) := by
  have h : t.re^2 + t.im^2 = 1 := by rw [← Complex.sq_norm_sub_sq_re, ht]; ring
  refine ⟨?_,?_,?_⟩
  · ext a b : 1
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three] <;>
      simp [phase3] <;> nlinarith only [h]
  · simp [Matrix.det_fin_three,phase3]
    nlinarith only [h]
  · intro m i u v
    obtain ⟨hx,hy,hz⟩ := phase_spin (phase_unitary ht) ht (phase_acts t m i) u v
    funext a
    fin_cases a <;> simp [coordinates, phase3, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      hx,hy,hz]
    ring

lemma quarter_rotates (hr : IsUnitary R) (hs : ∀ j, Spins R j) : Rotates R quarter3 := by
  refine ⟨?_,?_,?_⟩
  · ext a b : 1
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three] <;>
      simp [quarter3]
  · simp [Matrix.det_fin_three,quarter3]
  · intro m i u v
    obtain ⟨hx,hy,hz⟩ := turn_spin hr hs m i u v
    funext a
    fin_cases a <;> simp [coordinates, quarter3, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      hx,hy,hz]

lemma spin_raw (L : Graph Δ) (h : Sᴴ * S = 1) :
    ∃ (W : Op L) (O : Matrix3), Implements (spin L) S W ∧ Rotates W O := by
  refine Rotation.induction (fun A => ∃ (W : Op L) (O : Matrix3),
      Implements (spin L) A W ∧ Rotates W O) ?_ ?_ ?_ h
  · obtain ⟨R,hr,ht,_⟩ := SpinTurn.product (univ : Finset (Site L))
    have hs : ∀ j, Spins R j := fun j => ht j (mem_univ _)
    exact ⟨R,_,spin_quarter hr hs,quarter_rotates hr hs⟩
  · exact fun _ ht => ⟨_,_,spin_phase ht,phase_rotates ht⟩
  · rintro _ _ ⟨W,O,hw,ho⟩ ⟨Z,P,hz,hp⟩
    exact ⟨_,_,hw.mul hz,ho.mul hp⟩

lemma Rotates.phase {O : Matrix3} {d : ℂ} (h : Rotates W O) (hd : ‖d‖ = 1) :
    Rotates (d • W) O := by
  refine ⟨h.orthogonal,h.orientation,?_⟩
  intro m i u v
  rw [← h.action]
  simp only [coordinates,dotR,LinearMap.smul_apply,map_smul,phase_overlap hd]

/-- Every U(2) matrix acts on the spin doublet by a Fock-space unitary.
It sends the basis built from rotated creators on the vacuum to the
original basis and induces an SO(3) action on spin components. -/
theorem spin_rotation (L : Graph Δ) (h : Sᴴ * S = 1) :
    ∃ (W : Op L) (O : Matrix3),
      Implements (spin L) S W ∧ Rotates W O ∧ CarriesBasis false S W ∧
      ∀ U, Commute (grand U) W := by
  obtain ⟨W,O,hw,ho⟩ := spin_raw L h
  obtain ⟨d,hd,hu,hv⟩ := normalize (holes:=false) hw
  exact ⟨_,O,hu,ho.phase hd,hv,hu.commute⟩

lemma spins_of_quarter (h : Implements (spin L) quarter R) : ∀ j, Spins R j := by
  intro j u
  constructor
  · simpa [spin,quarter,Fin.sum_univ_two,smul_add] using h.acts j 0 u
  · simpa [spin,quarter,Fin.sum_univ_two,smul_sub,sub_eq_neg_add] using h.acts j 1 u

end Rotation

/-- Two phase shifts and two quarter turns put the mean spin on the z axis. -/
theorem center (hr : IsUnitary R) (hs : ∀ j, Spins R j) (m : ℕ) (i : Site L) (z : State L) :
    ∃ t u : ℂ, ‖t‖ = 1 ∧ ‖u‖ = 1 ∧
      Centered m i (R (phaseMap u (R (phaseMap t z)))) := by
  obtain ⟨t,ht,htx⟩ := perpendicular (dotR z (sx m i z)) (dotR z (sy m i z))
  let v := phaseMap t z
  let w := R v
  obtain ⟨u,hu,huy⟩ := perpendicular (dotR w (sy m i w)) (-dotR w (sx m i w))
  refine ⟨t,u,ht,hu,?_⟩
  have hx : dotR v (sx m i v) = 0 :=
    (phase_spin (phase_unitary ht) ht (phase_acts t m i) z z).1.trans htx
  have hw : dotR w (sz m i w) = 0 := (turn_spin hr hs m i v v).2.2.trans hx
  obtain ⟨_,hy,hz⟩ := phase_spin (phase_unitary hu) hu (phase_acts u m i) w w
  obtain ⟨ha,hb,_⟩ := turn_spin hr hs m i (phaseMap u w) (phaseMap u w)
  rw [hz,hw,neg_zero] at ha
  rw [hy] at hb
  exact ⟨ha,hb.trans (by linarith only [huy])⟩

namespace Rotation
open scoped Matrix

/-- A single SU(2) matrix and its SO(3) action put the mean spin on the
z axis. The final phase fixes the determinant and preserves centering. -/
theorem center_spin (hr : IsUnitary R) (hs : ∀ j, Spins R j) (m : ℕ) (i : Site L) (z : State L) :
    ∃ (S : Mat Spin) (W : Op L) (O : Matrix3),
      S.det = 1 ∧ Implements (spin L) S W ∧ Rotates W O ∧ Centered m i (W z) := by
  obtain ⟨d,e,hd,he,hc⟩ := center hr hs m i z
  let T := quarter * (phase e * (quarter * phase d))
  let V := R * (phaseMap e * (R * phaseMap d))
  have hq := spin_quarter hr hs
  have hV : Implements (spin L) T V :=
    hq.mul ((spin_phase he).mul (hq.mul (spin_phase hd)))
  have ht : star T.det * T.det = 1 := by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, hV.columns, Matrix.det_one]
  have hu : ‖star T.det‖ = 1 := (norm_star _).trans (unit_norm ht)
  have ho := quarter_rotates hr hs
  refine ⟨_,_,_,?_,(spin_phase hu).mul hV,
    (phase_rotates hu).mul (ho.mul ((phase_rotates he).mul (ho.mul (phase_rotates hd)))),?_⟩
  · rw [Matrix.det_mul]
    simpa [phase,Matrix.det_fin_two] using ht
  · have hc' : Centered m i (V z) := hc
    obtain ⟨hx,hy,_⟩ := phase_spin (phase_unitary hu) hu (phase_acts _ m i) (V z) (V z)
    exact ⟨hx.trans (by rw [hc'.1,hc'.2]; ring), hy.trans (by rw [hc'.1,hc'.2]; ring)⟩

end Rotation

lemma Centered.twice (hc : Centered m i z) (hr : IsUnitary R)
    (hs : ∀ j, Spins R j) : Centered m i (R (R z)) := by
  obtain ⟨_,hy,hz⟩ := turn_spin hr hs m i z z
  obtain ⟨ha,hb,_⟩ := turn_spin hr hs m i (R z) (R z)
  exact ⟨ha.trans (by rw [hz,hc.1,neg_zero]), hb.trans (hy.trans hc.2)⟩

end Hubbard.GraphPair

namespace Hubbard.GraphPair
open Reflect Finset SpinTurn Pseudospin
variable {L : Graph Δ} {m : ℕ} {R : Op L} {f : Family L} {i : Site L} {z : State L} {p : ℝ}

lemma recover_bound {a w : ℂ} (ha : 2*a = w) (hw : ‖w‖ ≤ (p+p)+(p+p)) :
    ‖a‖ ≤ 2*p := by
  rw [← ha, norm_mul, Complex.norm_ofNat] at hw
  linarith

end Hubbard.GraphPair

/-! ## Recovering equal-spin pairs by a global particle–hole rotation

A rotation mixing up particles and down holes preserves each transverse
spin operator. Preceding this rotation with four choices of down-spin
phase isolates the up-up amplitude by a finite Fourier average.
-/

namespace Hubbard.GraphPair
open Reflect SpinTurn Finset Pseudospin
variable {U b p : ℝ} {L : Graph Δ} {m : ℕ} {x z : State L} {i : Site L} {R : Op L}

lemma rotated_hole (h : Factors R i) :
    hole i * R = R * (halfRoot • (hole i - ann (i,0))) := by
  change (sign i • cre (i,1)) * R =
    R * (halfRoot • (sign i • cre (i,1) - ann (i,0)))
  rw [smul_mul_assoc, h.down_cre, ← mul_smul_comm, smul_comm, smul_add, smul_smul,
    mul_neg, ← pow_two, sign_sq, neg_smul, one_smul, sub_eq_add_neg]

lemma pseudo_energy (hr : IsUnitary R) (h : ∀ i, Factors R i) (he : L.Bipartite)
    (U : ℝ) (x z : State L) : excess U x (R z) = excess U x z := by
  have hh : grand U (R z) = R (grand U z) :=
    DFunLike.congr_fun (global_comm h U he).symm.eq z
  rw [excess, hh, hr.dot, excess]

lemma hole_phase {t : ℂ} (ht : ‖t‖ = 1) (j : Site L) (y : State L) :
    hole j (phaseMap t y) = star t • phaseMap t (hole j y) := by
  have hh (w : State L) : overlap w (hole j (phaseMap t y)) =
      overlap w (star t • phaseMap t (hole j y)) := by
    obtain ⟨v,rfl⟩ := (phase_unitary ht).onto w
    simp only [hole, LinearMap.smul_apply, ov_smul, phase_unitary ht _ _, ← adj_ann]
    have ha : ann (j,1) (phaseMap t v) = t • phaseMap t (ann (j,1) v) := by
      exact phaseDown_ann t v (j,1) |>.trans (by rw [Fin.val_one, pow_one]; rfl)
    rw [ha, ov_smul_left, phase_unitary ht _ _]
    ring
  by_contra hn
  have h := dotR_pos (sub_ne_zero.mpr hn)
  rw [dotR, ov_sub, hh, sub_self] at h
  exact lt_irrefl _ h

lemma up_phase (t : ℂ) (j : Site L) (y : State L) :
    ann (j,0) (phaseMap t y) = phaseMap t (ann (j,0) y) := by
  exact phaseDown_ann t y (j,0) |>.trans (by rw [Fin.val_zero, pow_zero, one_smul]; rfl)

namespace Rotation
open scoped Matrix

lemma particleHole_quarter (hr : IsUnitary R) (h : ∀ i, Factors R i) (he : L.Bipartite) :
    Implements (particleHole L) quarter R := by
  refine ⟨quarter_columns,hr,?_,pseudo_energy hr h he⟩
  intro j s y
  fin_cases s
  · have e : ann (j,0) (R y) = R ((halfRoot • (ann (j,0) + hole j) : Op L) y) :=
      DFunLike.congr_fun (h j).up_ann y
    simpa [particleHole, quarter, Fin.sum_univ_two, smul_add] using e
  · have e := DFunLike.congr_fun (rotated_hole (h j)) y
    simpa [particleHole, quarter, Fin.sum_univ_two, mul_apply_eq_comp, smul_sub,
      sub_eq_neg_add] using e

lemma particleHole_phase {t : ℂ} (ht : ‖t‖ = 1) :
    Implements (particleHole L) (phase t) (phaseMap (star t)) := by
  have hc : ‖star t‖ = 1 := (norm_star _).trans ht
  refine ⟨phase_columns ht, phase_unitary hc, ?_, phase_energy hc⟩
  intro j s y
  fin_cases s
  · simpa [particleHole, phase, Fin.sum_univ_two] using up_phase (star t) j y
  · simpa [particleHole, phase, Fin.sum_univ_two] using hole_phase hc j y

/-- Global particle–hole rotations Z for arbitrary U(2) matrices. -/
lemma particleHole_raw (he : L.Bipartite) {S : Mat Spin} (h : Sᴴ * S = 1) :
    ∃ Z : Op L, Implements (particleHole L) S Z := by
  refine Rotation.induction (fun A => ∃ Z, Implements (particleHole L) A Z) ?_ ?_ ?_ h
  · obtain ⟨Z,hz,hs⟩ := Pseudospin.global_turn L
    exact ⟨Z,particleHole_quarter hz hs he⟩
  · exact fun _ ht => ⟨_,particleHole_phase ht⟩
  · rintro _ _ ⟨W,hw⟩ ⟨Z,hz⟩
    exact ⟨_,hw.mul hz⟩

/-- For the particle–hole doublet the reference state has all down-spin
modes occupied. Its phase is fixed in the same way as for spin rotations. -/
theorem particleHole_rotation (he : L.Bipartite) {S : Mat Spin} (h : Sᴴ * S = 1) :
    ∃ Z : Op L, Implements (particleHole L) S Z ∧ CarriesBasis true S Z ∧
      ∀ U, Commute (grand U) Z := by
  obtain ⟨Z,hz⟩ := particleHole_raw he h
  obtain ⟨d,_,hu,hv⟩ := normalize (holes:=true) hz
  exact ⟨_,hu,hv,hu.commute⟩

/-- Θω is the rotation with rows (1,ω*)/√2 and (−1,ω*)/√2. -/
abbrev Theta (t : ℂ) (R : Op L) :=
  Implements (particleHole L) (quarter * phase (star t)) R

lemma theta (he : L.Bipartite) :
    ∃ T : ℂ → Op L, ∀ t : ℂ, ‖t‖ = 1 → Theta t (T t) := by
  have ht (t : ℂ) : ∃ Z : Op L, ‖t‖ = 1 → Theta t Z := by
    by_cases h : ‖t‖ = 1
    · obtain ⟨Z,hZ,_⟩ := particleHole_rotation he
        (columns_mul quarter_columns (phase_columns ((norm_star t).trans h)))
      exact ⟨Z,fun _ => hZ⟩
    exact ⟨1,fun h' => (h h').elim⟩
  choose T hT using ht
  exact ⟨T,hT⟩

variable {t : ℂ}

lemma theta_acts (h : Theta t R) (j : Site L) :
    ann (j,0) * R = R * (halfRoot • (ann (j,0) + star t • hole j)) ∧
    hole j * R = R * (halfRoot • (star t • hole j - ann (j,0))) := by
  constructor
  · apply LinearMap.ext
    intro z
    simpa [particleHole,quarter,phase,Matrix.mul_apply,Fin.sum_univ_two,mul_apply_eq_comp,
      smul_add,smul_smul] using h.acts j 0 z
  · apply LinearMap.ext
    intro z
    simpa [particleHole,quarter,phase,Matrix.mul_apply,Fin.sum_univ_two,mul_apply_eq_comp,
      smul_sub,sub_eq_neg_add,smul_smul] using h.acts j 1 z

/-- Equation (fourphase), before taking matrix elements. -/
lemma theta_pair (h : Theta t R) (j k : Site L) :
    (2:ℂ) • (hole j * ann (k,0) * R) =
      R * (star t • (hole j * ann (k,0) - ann (j,0) * hole k) +
        (star t)^2 • (hole j * hole k) - ann (j,0) * ann (k,0)) := by
  rw [mul_assoc, (theta_acts h k).1, ← mul_assoc, (theta_acts h j).2, mul_assoc]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_two halfRoot, halfRoot_sq]
  simp only [sub_mul,mul_add,mul_sub,smul_mul_assoc,mul_smul_comm]
  module

lemma theta_site (h : Theta t R) (k : Site L) :
    magOp k * R = star t • (R * magOp k) := by
  have h₁ : hole k * hole k = 0 := by
    rw [hole, smul_mul_assoc, mul_smul_comm, cre_nil, smul_zero, smul_zero]
  have h₂ : ann (k,0) * hole k = -(hole k * ann (k,0)) := by
    rw [hole, mul_smul_comm, smul_mul_assoc, ann_cre _ _ (by simp), smul_neg]
  have h₃ : magOp k = hole k * ann (k,0) := (smul_mul_assoc _ _ _).symm
  have e := theta_pair h k k
  rw [h₁,ann_nil,h₂,smul_zero,add_zero,sub_zero,sub_neg_eq_add,smul_add,mul_add,mul_smul_comm] at e
  rw [h₃,← inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0) (hole k * ann (k,0) * R),e]
  module

lemma theta_line (h : Theta t R) (m : ℕ) (i : Site L) (z : State L) :
    lineB m i (R z) = star t • R (lineB m i z) := by
  have e (k : Site L) : magOp k (R z) = star t • R (magOp k z) :=
    DFunLike.congr_fun (theta_site h k) z
  simp only [lineB, lineOp, LinearMap.smul_apply, LinearMap.sum_apply, e, map_sum, map_smul,
    smul_sum, smul_comm _ (star t)]

lemma theta_weight (h : Theta t R) (ht : ‖t‖ = 1) (m : ℕ) (i : Site L) (z : State L) :
    dotR (lineB m i (R z)) (lineB m i (R z)) = dotR (lineB m i z) (lineB m i z) := by
  have h₀ : t * star t = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ht]
    simp
  rw [theta_line h, dotR, ov_smul_left, ov_smul, star_star, h.unitary,
    ← mul_assoc, h₀, one_mul, dotR]

end Rotation

lemma rotated_entry {t : ℂ} (h : Rotation.Theta t R) (j k : Site L) (y : State L) :
    2 * overlap (R y) (hole j (ann (k,0) (R y))) =
      star t * (overlap y (hole j (ann (k,0) y)) - overlap y (ann (j,0) (hole k y))) +
      (star t)^2 * overlap y (hole j (hole k y)) - overlap y (ann (j,0) (ann (k,0) y)) := by
  have hh := DFunLike.congr_fun (Rotation.theta_pair h j k) y
  simp only [LinearMap.smul_apply, mul_apply_eq_comp] at hh
  rw [← ov_smul, hh, h.unitary]
  simp only [LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply,
    ov_smul, ov_sub, ov_add]

def weighted (f : Family L) (m : ℕ) (i : Site L) (g : Site L → Site L → ℂ) : ℂ :=
  (m:ℂ)⁻¹ * ∑ k : Fin m, ∑ j, f (lineSite i k) j * g (lineSite i k) j

/-- After summing over the partner and averaging over the segment,
the first two coefficients are independent of the phase. -/
lemma fourphaseavg {t : ℂ} (h : Rotation.Theta t R)
    (f : Family L) (m : ℕ) (i : Site L) (y : State L) :
    let A := weighted f m i (fun k j =>
      overlap y (hole j (ann (k,0) y)) - overlap y (ann (j,0) (hole k y)))
    let B := weighted f m i (fun k j => overlap y (hole j (hole k y)))
    2 * holeAmp f m i (R y) = star t * A + (star t)^2 * B - amp f 0 0 m i y := by
  simp only [weighted,amp_sum,pairOp,packet,holeAmp,holePair,mul_apply_eq_comp,
    LinearMap.sum_apply,LinearMap.smul_apply,ov_sum,ov_smul,mul_sum,← sum_add_distrib,
    ← sum_sub_distrib]
  apply Fintype.sum_congr
  intro k
  apply Fintype.sum_congr
  intro j
  linear_combination ((m:ℂ)⁻¹ * f (lineSite i k) j) * rotated_entry h j (lineSite i k) y

lemma four_phases (a b c : ℂ) (X : ℂ → ℂ)
    (h : ∀ t : ℂ, ‖t‖ = 1 → 2 * X t = star t * a + (star t)^2 * b - c) :
    2 * c = -(X 1 + X (-1) + (X Complex.I + X (-Complex.I))) := by
  have h₁ := h 1 (by simp)
  have h₂ := h (-1) (by simp)
  have h₃ := h Complex.I (by simp)
  have h₄ := h (-Complex.I) (by simp)
  simp only [star_neg, star_one, Complex.star_def, Complex.conj_I, neg_neg, neg_sq,
    Complex.I_sq] at h₁ h₂ h₃ h₄
  linear_combination (h₁ + h₂ + h₃ + h₄) / 2

/-- Summing four phase choices cancels all terms with one or two down holes. -/
lemma recover_same {T : ℂ → Op L} (h : ∀ t : ℂ, ‖t‖ = 1 → Rotation.Theta t (T t))
    (f : Family L) (m : ℕ) (i : Site L) (y : State L) :
    let X := fun t => holeAmp f m i (T t y)
    2 * amp f 0 0 m i y = -(X 1 + X (-1) + (X Complex.I + X (-Complex.I))) :=
  four_phases _ _ _ _ (fun t ht => fourphaseavg (h t ht) f m i y)

lemma equal_spin_bound {T : ℂ → Op L} (h : ∀ t : ℂ, ‖t‖ = 1 → Rotation.Theta t (T t))
    (f : Family L) (m : ℕ) (i : Site L) (y : State L)
    (hx : ∀ t : ℂ, ‖t‖ = 1 → ‖holeAmp f m i (T t y)‖ ≤ p) :
    ‖amp f 0 0 m i y‖ ≤ 2*p := by
  refine recover_bound (recover_same h f m i y) ?_

  rw [norm_neg]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (hx 1 (by simp)) (hx (-1) (by simp))))
    ((norm_add_le _ _).trans (add_le_add (hx Complex.I (by simp)) (hx (-Complex.I) (by simp)))))

end Hubbard.GraphPair

namespace Hubbard.GraphPair
open Reflect SpinTurn Finset
variable {U b p : ℝ} {L : Graph Δ} {m : ℕ} {x z : State L} {i : Site L} {R : Op L}

structure Ready (U b : ℝ) (x : State L) (m : ℕ) (ε : ℝ) (i : Site L) (z : State L) : Prop where
  unit : overlap z z = 1
  low : excess U x z ≤ ε
  small : Quiet m i b z

variable {ε : ℝ}

lemma Ready.rotate (h : Ready U b x m ε i z) {S : Mat Spin} {O : Rotation.Matrix3}
    (hw : Rotation.Implements (Rotation.spin L) S R) (ho : Rotation.Rotates R O) :
    Ready U b x m ε i (R z) := by
  refine ⟨(hw.unitary z z).trans h.unit,(hw.energy U x z).trans_le h.low,?_⟩
  unfold Quiet
  rw [ho.variance hw.unitary]
  exact h.small

lemma centered_bound (Δ : ℕ) (hu : 0 < U) (hp : 0 < p) (hb : b = p^4/26) (hm : 0 < m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {L : Graph Δ} (x z : State L) (i : Site L) (f : Family L) (R : Op L),
      IsUnitary R → (∀ j, Spins R j) → m ≤ L.n → L.Bipartite → GroundState U x →
      Ready U b x m ε i z → (∀ j : Fin m, ∑ k, ‖f (lineSite i j) k‖^2 ≤ 1) → Centered m i z →
      ∀ s t, ‖amp f s t m i z‖ ≤ 2*p := by
  have hb' : 0 < b := by rw [hb]; positivity
  obtain ⟨ε,hε,hK⟩ := one_sided_uniform Δ hu hm hb'
  refine ⟨ε,hε,?_⟩
  intro L x z i f R hr hs hl he hg hz hf hc
  have mixed (w : State L) (hw : Ready U b x m ε i w) (hcw : Centered m i w) :
      ‖amp f 0 1 m i w‖ ≤ 2*p := by
    have hh := (hK x w i f hl he hg hw.unit hw.low hf).1
    have hlw := hw.small.transverse hcw hw.unit
    have h₀ : ‖amp f 0 1 m i w‖ ≤ p := by
      apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hp.le
      linarith only [hh,hlw,hb]
    linarith only [h₀,hp]
  have same (w : State L) (hw : Ready U b x m ε i w) (hcw : Centered m i w) :
      ‖amp f 0 0 m i w‖ ≤ 2*p := by
    obtain ⟨T,ht⟩ := Rotation.theta he
    apply equal_spin_bound ht
    intro t hphase
    have hθ := ht t hphase
    have h₁ := (hK x (T t w) i f hl he hg ((hθ.unitary _ _).trans hw.unit)
      ((hθ.energy U x _).trans_le hw.low) hf).2
    rw [Rotation.theta_weight hθ hphase] at h₁
    have h₂ := hw.small.transverse hcw hw.unit
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hp.le
    linarith only [h₁,h₂,hb]
  have hR := Rotation.spin_quarter hr hs
  have hO := Rotation.quarter_rotates hr hs
  have hz' := hz.rotate (hR.mul hR) (hO.mul hO)
  have hc' := hc.twice hr hs
  obtain ⟨h₁,h₂⟩ := Rotation.swap hr hs f m i z
  intro s t
  fin_cases s <;> fin_cases t
  · exact same z hz hc
  · exact mixed z hz hc
  · simpa only [mul_apply_eq_comp,h₁,norm_neg] using! mixed _ hz' hc'
  · simpa only [mul_apply_eq_comp,h₂] using! same _ hz' hc'

/-- Appendix G, with the exact constants and volume threshold Vₘ = m.
The positive energy threshold may depend on the segment length. -/
theorem forces_variance_uniform (Δ : ℕ) (hu : 0 < U) {c : ℝ} (hc : 0 < c) (hm : 0 < m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {L : Graph Δ} (x z : State L) (i : Site L) (f : Family L) (s t : Spin),
      m ≤ L.n → L.Bipartite → GroundState U x → overlap z z = 1 →
      excess U x z ≤ ε → (∀ j : Fin m, ∑ k, ‖f (lineSite i j) k‖^2 ≤ 1) → c ≤ signal f s t m i z →
      ∃ j : Option Bool, (c/16)^4/26 ≤ axisVar (component j m i) z := by
  let p := c / 16
  let b := p^4 / 26
  have hp : 0 < p := by unfold p; positivity
  obtain ⟨ε,hε,hM⟩ := centered_bound Δ (b:=b) hu hp rfl hm
  refine ⟨ε,hε,?_⟩
  intro L x z i f s t hl he hg hz hx hf ha
  by_contra! h
  have ready : Ready U b x m ε i z := ⟨hz,hx,quiet_of_small h⟩
  obtain ⟨R,_,hR,_⟩ := Rotation.spin_rotation L Rotation.quarter_columns
  have hs := Rotation.spins_of_quarter hR
  obtain ⟨S,W,O,_,hW,hO,hcenter⟩ := Rotation.center_spin hR.unitary hs m i z
  have hcentered := hM x _ i f R hR.unitary hs hl he hg (ready.rotate hW hO) hf hcenter
  have hq : Rotation.q f m i (W z) ≤ 2*p :=
    sup'_le _ _ (fun j _ => hcentered j.1 j.2)
  have heq : c ≤ c/4 := calc
    c ≤ ‖amp f s t m i z‖ := ha.trans (Complex.re_le_norm _)
    _ ≤ Rotation.q f m i z := Rotation.le_q f m i z s t
    _ ≤ 2 * Rotation.q f m i (W z) :=
      Rotation.qrot hW f m i z
    _ ≤ 4*p := by linarith only [hq]
    _ = c/4 := by unfold p; ring
  linarith only [hc,heq]

/-- Lemma 2. A single variance threshold works for every segment length. -/
theorem forces_variance (Δ : ℕ) (hu : 0 < U) : ForcesVariance Δ U := by
  intro c hc
  exact ⟨(c/16)^4/26, by positivity, fun _ hm => forces_variance_uniform Δ hu hc hm⟩

end Hubbard.GraphPair
