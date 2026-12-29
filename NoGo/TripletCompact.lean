module
public import NoGo.TripletTensor
@[expose] public section

/-!
# PR 110 §8. Compactness gap and noncommuting product factorization

A symmetric complex 2×2 matrix with vanishing determinant has rank at most one
and can be rotated by SU(2) into its single `(0, 0)` entry. On the compact set
of bounded `(d, r)` pairs obeying the polar inequality across all spin frames,
`max ‖Bpoly d‖ ‖Cpoly d r‖` therefore has a strictly positive minimum.
Simultaneous small quadrature variances yield noncommuting telescoping bounds
comparing `expect (detOp D) z` and `expect (cop D R) z` to `Bpoly` and `Cpoly`.
-/

noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound
open scoped ComplexOrder
variable {Δ : ℕ} {G : Graph Δ}

def Bpoly (d : Index → ℂ) : ℂ := d (0, 0) * d (1, 1) - d (0, 1) * d (1, 0)

def Cpoly (d : Index → ℂ) (r : Quad → ℂ) : ℂ :=
  ∑ q : Quad, d q.1 * d q.2 * star (r q)

lemma act_U4_prod (S : Frame) (d : Index → ℂ) (q : Quad) :
    act (U2 S) d q.1 * act (U2 S) d q.2 = act (U4 S) (fun p => d p.1 * d p.2) q := by
  unfold act U4 prodCoeff
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine sum_congr rfl (fun (a : Index) _ => ?_)
  rw [Finset.mul_sum]
  exact sum_congr rfl (fun (b : Index) _ => by ring)

lemma Cpoly_invariant (S : Frame) (d : Index → ℂ) (r : Quad → ℂ) :
    Cpoly (act (U2 S) d) (act (U4 S) r) = Cpoly d r := by
  unfold Cpoly
  simp only [act_U4_prod]
  exact (ColUnit.U4 S).act_inner (fun p => d p.1 * d p.2) r

/-- Any symmetric 2×2 complex tensor of determinant zero rotates into its
`(0, 0)` entry under a single SU(2) frame. -/
theorem rank_one_rotate (d : Index → ℂ) (hsym : d (0, 1) = d (1, 0)) (hdet : Bpoly d = 0) :
    ∃ (S : Frame) (lam : ℂ), ‖lam‖^2 = ∑ i, ‖d i‖^2 ∧
      ∀ i, act (U2 S) d i = if i = (0, 0) then lam else 0 := by
  by_cases h00 : d (0, 0) = 0
  · have h10 : d (1, 0) = 0 := by
      have h : d (1, 0) * d (1, 0) = 0 := by
        unfold Bpoly at hdet
        rw [h00, hsym, zero_mul, zero_sub, neg_eq_zero] at hdet
        exact hdet
      exact mul_self_eq_zero.mp h
    have h01 : d (0, 1) = 0 := hsym.trans h10
    let S : Frame := ⟨0, 1, by norm_num⟩
    have hact (i : Index) : act (U2 S) d i = if i = (0, 0) then d (1, 1) else 0 := by
      rcases i with ⟨a, b⟩
      unfold act U2 prodCoeff
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, h00, h01, h10, mul_zero, zero_add]
      fin_cases a <;> fin_cases b <;> simp [S, Frame.entry]
    refine ⟨S, d (1, 1), ?_, hact⟩
    rw [← (ColUnit.U2 S).act_norm_sq d, sum_eq_single (0, 0)]
    · simp [hact]
    · intro j _ hj; simp [hact, hj]
    · simp
  · let u := d (0, 0)
    let v := d (1, 0)
    let n : ℝ := ‖u‖^2 + ‖v‖^2
    have hn : 0 < n := by
      unfold n u
      have hu : 0 < ‖d (0, 0)‖ := norm_pos_iff.mpr h00
      positivity
    let s : ℝ := Real.sqrt n
    have hs : 0 < s := Real.sqrt_pos.mpr hn
    have hss : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hs2 : ((s : ℂ) ^ 2) = (n : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hn.le]
    let w : Spin → ℂ := fun a => if a = 0 then u / (s : ℂ) else v / (s : ℂ)
    have hwnorm : ‖w 0‖^2 + ‖w 1‖^2 = 1 := by
      simp only [w, ↓reduceIte, show (1 : Spin) ≠ 0 by decide, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hs, div_pow, ← add_div]
      change n / s ^ 2 = 1
      rw [Real.sq_sqrt hn.le, div_self hn.ne']
    let S : Frame := ⟨star (w 0), star (w 1), by
      simpa only [norm_star] using hwnorm⟩
    let lam : ℂ := (n : ℂ) / u
    have hd11 : d (1, 1) = v * v / u := by
      unfold Bpoly at hdet
      have h : u * d (1, 1) = v * v := by
        unfold u v
        rw [hsym] at hdet
        exact sub_eq_zero.mp hdet
      rw [← h, mul_div_cancel_left₀ _ h00]
    have hfact (a b : Spin) : d (a, b) = lam * w a * w b := by
      fin_cases a <;> fin_cases b
      · change u = ((n : ℂ) / u) * (u / (s : ℂ)) * (u / (s : ℂ))
        have hu : u ≠ 0 := h00
        calc
          u = u * ((n : ℂ) / (s : ℂ)^2) := by rw [hs2, div_self (by exact_mod_cast hn.ne'), mul_one]
          _ = ((n : ℂ) / u) * (u / (s : ℂ)) * (u / (s : ℂ)) := by field_simp
      · change d (0, 1) = ((n : ℂ) / u) * (u / (s : ℂ)) * (v / (s : ℂ))
        rw [hsym]
        change v = _
        have hu : u ≠ 0 := h00
        calc
          v = v * ((n : ℂ) / (s : ℂ)^2) := by rw [hs2, div_self (by exact_mod_cast hn.ne'), mul_one]
          _ = ((n : ℂ) / u) * (u / (s : ℂ)) * (v / (s : ℂ)) := by field_simp
      · change v = ((n : ℂ) / u) * (v / (s : ℂ)) * (u / (s : ℂ))
        have hu : u ≠ 0 := h00
        calc
          v = v * ((n : ℂ) / (s : ℂ)^2) := by rw [hs2, div_self (by exact_mod_cast hn.ne'), mul_one]
          _ = ((n : ℂ) / u) * (v / (s : ℂ)) * (u / (s : ℂ)) := by field_simp
      · change d (1, 1) = ((n : ℂ) / u) * (v / (s : ℂ)) * (v / (s : ℂ))
        rw [hd11]
        have hu : u ≠ 0 := h00
        calc
          v * v / u = (v * v / u) * ((n : ℂ) / (s : ℂ)^2) := by
            rw [hs2, div_self (by exact_mod_cast hn.ne'), mul_one]
          _ = ((n : ℂ) / u) * (v / (s : ℂ)) * (v / (s : ℂ)) := by field_simp
    have hSw (a : Spin) : (∑ t : Spin, S.entry a t * w t) = if a = 0 then 1 else 0 := by
      have hw1 : star (w 0) * w 0 + star (w 1) * w 1 = 1 := by
        simp only [Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, ← Complex.ofReal_add, hwnorm, Complex.ofReal_one]
      fin_cases a
      · simp only [Fin.sum_univ_two, S, Frame.entry, ↓reduceIte, show (1 : Spin) ≠ 0 by decide,
          Fin.zero_eta]
        exact hw1
      · simp [Fin.sum_univ_two, S, Frame.entry]
        ring
    have hact (i : Index) : act (U2 S) d i = if i = (0, 0) then lam else 0 := by
      rcases i with ⟨a, b⟩
      unfold act U2 prodCoeff
      rw [Fintype.sum_prod_type]
      have hsep : (∑ x : Spin, ∑ y : Spin, S.entry a x * S.entry b y * d (x, y)) =
          lam * (∑ x : Spin, S.entry a x * w x) * (∑ y : Spin, S.entry b y * w y) := by
        rw [Finset.mul_sum (a := lam), Finset.sum_mul]
        refine sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]
        refine sum_congr rfl (fun y _ => ?_)
        rw [hfact x y]
        ring
      rw [hsep, hSw a, hSw b]
      fin_cases a <;> fin_cases b <;> simp
    refine ⟨S, lam, ?_, hact⟩
    rw [← (ColUnit.U2 S).act_norm_sq d, sum_eq_single (0, 0)]
    · simp [hact]
    · intro j _ hj; simp [hact, hj]
    · simp

def Kset (d0 : ℝ) : Set ((Index → ℂ) × (Quad → ℂ)) :=
  { p | p.1 (0, 1) = p.1 (1, 0) ∧
        (∀ i, ‖p.1 i‖ ≤ 1) ∧ (∀ q, ‖p.2 q‖ ≤ 1) ∧
        d0^2 ≤ ∑ i, ‖p.1 i‖^2 ∧
        ∀ S : Frame, ‖act (U2 S) p.1 (0, 0)‖^4 ≤
          2 * ‖act (U4 S) p.2 ((0, 0), (0, 0))‖^2 + d0^4 / 2 }

lemma continuous_act {J : Type} [Fintype J] (U : J → J → ℂ) (i : J) :
    Continuous (fun v : J → ℂ => act U v i) := by
  unfold act
  refine continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))

lemma isCompact_Kset (d0 : ℝ) : IsCompact (Kset d0) := by
  let B1 : Set (Index → ℂ) := Set.univ.pi (fun _ => Metric.closedBall 0 1)
  let B2 : Set (Quad → ℂ) := Set.univ.pi (fun _ => Metric.closedBall 0 1)
  have hB : IsCompact (B1 ×ˢ B2) :=
    (isCompact_univ_pi (fun _ => isCompact_closedBall (0 : ℂ) 1)).prod
      (isCompact_univ_pi (fun _ => isCompact_closedBall (0 : ℂ) 1))
  have hsub : Kset d0 ⊆ B1 ×ˢ B2 := by
    rintro ⟨d, r⟩ ⟨_, hd, hr, _, _⟩
    exact ⟨fun i _ => by simpa [Metric.mem_closedBall, dist_zero_right] using hd i,
      fun q _ => by simpa [Metric.mem_closedBall, dist_zero_right] using hr q⟩
  have hcl : IsClosed (Kset d0) := by
    have h1 : IsClosed { p : (Index → ℂ) × (Quad → ℂ) | p.1 (0, 1) = p.1 (1, 0) } :=
      isClosed_eq ((continuous_apply (0, 1)).comp continuous_fst)
        ((continuous_apply (1, 0)).comp continuous_fst)
    have h2 : IsClosed { p : (Index → ℂ) × (Quad → ℂ) | ∀ i, ‖p.1 i‖ ≤ 1 } := by
      have heq : { p : (Index → ℂ) × (Quad → ℂ) | ∀ i, ‖p.1 i‖ ≤ 1 } =
          ⋂ i : Index, { p : (Index → ℂ) × (Quad → ℂ) | ‖p.1 i‖ ≤ 1 } := by ext p; simp
      rw [heq]
      exact isClosed_iInter (fun i => isClosed_le
        (((continuous_apply i).comp continuous_fst).norm) continuous_const)
    have h3 : IsClosed { p : (Index → ℂ) × (Quad → ℂ) | ∀ q, ‖p.2 q‖ ≤ 1 } := by
      have heq : { p : (Index → ℂ) × (Quad → ℂ) | ∀ q, ‖p.2 q‖ ≤ 1 } =
          ⋂ q : Quad, { p : (Index → ℂ) × (Quad → ℂ) | ‖p.2 q‖ ≤ 1 } := by ext p; simp
      rw [heq]
      exact isClosed_iInter (fun q => isClosed_le
        (((continuous_apply q).comp continuous_snd).norm) continuous_const)
    have h4 : IsClosed { p : (Index → ℂ) × (Quad → ℂ) | d0^2 ≤ ∑ i, ‖p.1 i‖^2 } :=
      isClosed_le continuous_const (continuous_finsetSum _ (fun i _ =>
        (((continuous_apply i).comp continuous_fst).norm).pow 2))
    have h5 : IsClosed { p : (Index → ℂ) × (Quad → ℂ) | ∀ S : Frame,
        ‖act (U2 S) p.1 (0, 0)‖^4 ≤ 2 * ‖act (U4 S) p.2 ((0, 0), (0, 0))‖^2 + d0^4 / 2 } := by
      have heq : { p : (Index → ℂ) × (Quad → ℂ) | ∀ S : Frame,
          ‖act (U2 S) p.1 (0, 0)‖^4 ≤ 2 * ‖act (U4 S) p.2 ((0, 0), (0, 0))‖^2 + d0^4 / 2 } =
          ⋂ S : Frame, { p : (Index → ℂ) × (Quad → ℂ) |
            ‖act (U2 S) p.1 (0, 0)‖^4 ≤ 2 * ‖act (U4 S) p.2 ((0, 0), (0, 0))‖^2 + d0^4 / 2 } := by
        ext p; simp
      rw [heq]
      exact isClosed_iInter (fun S => isClosed_le
        ((((continuous_act (U2 S) (0, 0)).comp continuous_fst).norm).pow 4)
        ((continuous_const.mul
          ((((continuous_act (U4 S) ((0, 0), (0, 0))).comp continuous_snd).norm).pow 2)).add
          continuous_const))
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  exact hB.of_isClosed_subset hcl hsub

/-- Uniform compactness gap on `Kset d0`: either `Bpoly d` or `Cpoly d r` is
bounded below by a strictly positive constant depending only on `d0`. -/
theorem compact_gap {d0 : ℝ} (hd0 : 0 < d0) :
    ∃ c1 : ℝ, 0 < c1 ∧ ∀ (d : Index → ℂ) (r : Quad → ℂ), (d, r) ∈ Kset d0 →
      c1 ≤ ‖Bpoly d‖ ∨ c1 ≤ ‖Cpoly d r‖ := by
  let φ : (Index → ℂ) × (Quad → ℂ) → ℝ := fun p => max ‖Bpoly p.1‖ ‖Cpoly p.1 p.2‖
  have hcont : Continuous φ := by
    have hB : Continuous (fun p : (Index → ℂ) × (Quad → ℂ) => Bpoly p.1) := by
      unfold Bpoly
      exact (((continuous_apply (0, 0)).comp continuous_fst).mul
        ((continuous_apply (1, 1)).comp continuous_fst)).sub
        (((continuous_apply (0, 1)).comp continuous_fst).mul
        ((continuous_apply (1, 0)).comp continuous_fst))
    have hC : Continuous (fun p : (Index → ℂ) × (Quad → ℂ) => Cpoly p.1 p.2) := by
      unfold Cpoly
      refine continuous_finsetSum _ (fun q _ => ?_)
      exact (((continuous_apply q.1).comp continuous_fst).mul
        ((continuous_apply q.2).comp continuous_fst)).mul
        (((continuous_apply q).comp continuous_snd).star)
    exact hB.norm.max hC.norm
  have hpos : ∀ p ∈ Kset d0, 0 < φ p := by
    rintro ⟨d, r⟩ ⟨hsym, _, _, hnorm, hpol⟩
    by_cases hB : Bpoly d = 0
    · obtain ⟨S, lam, hlam, hact⟩ := rank_one_rotate d hsym hB
      have hlam_ge : d0^2 ≤ ‖lam‖^2 := hnorm.trans_eq hlam.symm
      have hlam4 : d0^4 ≤ ‖lam‖^4 := by
        have h := pow_le_pow_left₀ (by positivity) hlam_ge 2
        simpa only [← pow_mul] using h
      have hpS := hpol S
      rw [hact (0, 0), ite_eq_left rfl] at hpS
      have hrpos : 0 < ‖act (U4 S) r ((0, 0), (0, 0))‖ := by
        by_contra hle
        have hle' : ‖act (U4 S) r ((0, 0), (0, 0))‖ ≤ 0 := le_of_not_gt hle
        have h0 : ‖act (U4 S) r ((0, 0), (0, 0))‖ = 0 := le_antisymm hle' (norm_nonneg _)
        rw [h0] at hpS
        have hd4 : 0 < d0^4 := by positivity
        linarith only [hlam4, hpS, hd4]
      have hlam_pos : 0 < ‖lam‖ := by
        by_contra hle
        have hle' : ‖lam‖ ≤ 0 := le_of_not_gt hle
        have h0 : ‖lam‖ = 0 := le_antisymm hle' (norm_nonneg _)
        rw [h0] at hlam_ge
        have hd2 : 0 < d0^2 := by positivity
        linarith only [hlam_ge, hd2]
      have hCeq : Cpoly d r = lam * lam * star (act (U4 S) r ((0, 0), (0, 0))) := by
        rw [← Cpoly_invariant S d r]
        unfold Cpoly
        rw [sum_eq_single ((0, 0), (0, 0))]
        · simp [hact]
        · intro q _ hq
          by_cases h1 : q.1 = (0, 0)
          · have h2 : q.2 ≠ (0, 0) := fun h2 => hq (Prod.ext h1 h2)
            simp [hact, h2]
          · simp [hact, h1]
        · simp
      have hCpos : 0 < ‖Cpoly d r‖ := by
        rw [hCeq, norm_mul, norm_mul, norm_star]
        positivity
      exact lt_max_of_lt_right hCpos
    · exact lt_max_of_lt_left (norm_pos_iff.mpr hB)
  by_cases hne : (Kset d0).Nonempty
  · obtain ⟨p0, hp0, hmin⟩ := (isCompact_Kset d0).exists_isMinOn hne hcont.continuousOn
    refine ⟨φ p0, hpos p0 hp0, fun d r hdr => ?_⟩
    exact le_max_iff.mp (hmin hdr)
  · refine ⟨1, zero_lt_one, fun d r hdr => False.elim (hne ⟨(d, r), hdr⟩)⟩

/-! ### Noncommuting fluctuation and telescoping product bounds -/

lemma herm_var_sq {X : Op G} {z : State G} (hz : overlap z z = 1) :
    dotR (X z - (dotR z (X z) : ℂ) • z) (X z - (dotR z (X z) : ℂ) • z) = axisVar X z := by
  let c := dotR z (X z)
  have h1 : dotR z z = 1 := normalized_dot hz
  have h2 : dotR ((c : ℂ) • z) (X z) = c * c := by
    rw [dotR_comm, dotR_rmul, dotR_comm]
  have h3 : dotR (X z) ((c : ℂ) • z) = c * c := by
    rw [dotR_rmul, dotR_comm]
  have h4 : dotR ((c : ℂ) • z) ((c : ℂ) • z) = c * c := by
    rw [dotR_rmul, dotR_comm, dotR_rmul, h1, mul_one]
  rw [dot_sub_l, dr_sub, dr_sub, h2, h3, h4]
  unfold axisVar
  ring

lemma quad_decomp (A : Op G) :
    A = quadrature false A + Complex.I • quadrature true A ∧
    dag A = quadrature false A - Complex.I • quadrature true A := by
  constructor
  · simp only [quadrature, ite_true, ite_false, Bool.false_eq_true, smul_smul]
    rw [← mul_div_assoc, mul_neg, Complex.I_mul_I, neg_neg]
    module
  · simp only [quadrature, ite_true, ite_false, Bool.false_eq_true, smul_smul]
    rw [← mul_div_assoc, mul_neg, Complex.I_mul_I, neg_neg]
    module

lemma dotR_add_le (u v : State G) : dotR (u + v) (u + v) ≤ 2 * (dotR u u + dotR v v) := by
  have h := dot_nonneg (u - v)
  simp only [dr_add_left, dotR_add, dr_sub, dot_sub_l] at h ⊢
  linarith

lemma dotR_sub_le (u v : State G) : dotR (u - v) (u - v) ≤ 2 * (dotR u u + dotR v v) := by
  have h := dot_nonneg (u + v)
  simp only [dr_add_left, dotR_add, dr_sub, dot_sub_l] at h ⊢
  linarith

lemma dotR_I_smul (u : State G) : dotR (Complex.I • u) (Complex.I • u) = dotR u u := by
  rw [dotR, ov_smul_left, ov_smul, ← mul_assoc, Complex.star_def, Complex.conj_I, neg_mul,
    Complex.I_mul_I, neg_neg, one_mul]
  rfl

lemma fluct_sq_le (A : Op G) {z : State G} (hz : overlap z z = 1) :
    dotR (A z - expect A z • z) (A z - expect A z • z) ≤
      2 * (axisVar (quadrature false A) z + axisVar (quadrature true A) z) ∧
    dotR (dag A z - star (expect A z) • z) (dag A z - star (expect A z) • z) ≤
      2 * (axisVar (quadrature false A) z + axisVar (quadrature true A) z) := by
  let X := quadrature false A
  let Y := quadrature true A
  let μ := expect A z
  have hX : dotR z (X z) = μ.re := quadrature_mean false A z
  have hY : dotR z (Y z) = μ.im := quadrature_mean true A z
  let u := X z - (μ.re : ℂ) • z
  let v := Y z - (μ.im : ℂ) • z
  have hu : dotR u u = axisVar X z := by
    unfold u; rw [← hX]; exact herm_var_sq hz
  have hv : dotR v v = axisVar Y z := by
    unfold v; rw [← hY]; exact herm_var_sq hz
  have hμ : μ = (μ.re : ℂ) + Complex.I * (μ.im : ℂ) := by
    apply Complex.ext <;> simp
  have hμs : star μ = (μ.re : ℂ) - Complex.I * (μ.im : ℂ) := by
    apply Complex.ext <;> simp
  have h1 : A z - μ • z = u + Complex.I • v := by
    have hd := congrArg (fun T : Op G => T z) (quad_decomp A).1
    simp only [LinearMap.add_apply, LinearMap.smul_apply] at hd
    rw [hd, hμ]
    unfold u v
    module
  have h2 : dag A z - star μ • z = u - Complex.I • v := by
    have hd := congrArg (fun T : Op G => T z) (quad_decomp A).2
    simp only [LinearMap.sub_apply, LinearMap.smul_apply] at hd
    rw [hd, hμs]
    unfold u v
    module
  constructor
  · rw [h1]
    exact (dotR_add_le u (Complex.I • v)).trans_eq (by rw [dotR_I_smul, hu, hv])
  · rw [h2]
    exact (dotR_sub_le u (Complex.I • v)).trans_eq (by rw [dotR_I_smul, hu, hv])

lemma second_moment_le (A : Op G) {z : State G} (hz : overlap z z = 1) :
    dotR (A z) (A z) ≤ ‖expect A z‖^2 +
      2 * (axisVar (quadrature false A) z + axisVar (quadrature true A) z) := by
  let μ := expect A z
  have hsplit : dotR (A z - μ • z) (A z - μ • z) = dotR (A z) (A z) - ‖μ‖^2 := by
    have ho : overlap (A z - μ • z) (A z - μ • z) = overlap (A z) (A z) - ((‖μ‖^2 : ℝ) : ℂ) := by
      rw [minus_left, ov_sub, ov_sub, ov_smul_left, ov_smul, ov_smul_left, ov_smul, hz,
        mul_one, ← ov_flip z (A z)]
      have hmul : star μ * μ = ((‖μ‖^2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      have hmul' : μ * star μ = ((‖μ‖^2 : ℝ) : ℂ) := by
        rw [mul_comm, hmul]
      change overlap (A z) (A z) - μ * star μ - (star μ * μ - star μ * μ) = _
      rw [hmul']
      ring
    have hre := congrArg Complex.re ho
    simpa only [dotR, Complex.sub_re, Complex.ofReal_re] using hre
  have hfl := (fluct_sq_le A hz).1
  linarith only [hsplit, hfl]

lemma norm_overlap_le (u v : State G) :
    ‖overlap u v‖ ≤ stateLength u * stateLength v := by
  obtain ⟨c, hc, hc'⟩ := magnetic_phase (overlap u v)
  have h1 : ‖overlap u v‖ = dotR (c • u) v := by
    rw [← hc', dotR, ov_smul_left]
  have h2 : stateLength (c • u) = stateLength u := by
    have hdot : dotR (c • u) (c • u) = dotR u u := by
      rw [dotR, ov_smul_left, ov_smul, ← mul_assoc, Complex.star_def, Complex.conj_mul', hc]
      simp [dotR]
    have hsq : stateLength (c • u)^2 = stateLength u^2 := by
      rw [length_sq, length_sq, hdot]
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (length_nonneg _), Real.sqrt_sq (length_nonneg _)] at h
  rw [h1, ← h2]
  exact dot_le_length (c • u) v

lemma expect_mul_approx {A B : Op G} {z : State G} (hB : OpBound B 1)
    (hz : overlap z z = 1) {v : ℝ} (hv : 0 ≤ v)
    (hAf : axisVar (quadrature false A) z ≤ v) (hAt : axisVar (quadrature true A) z ≤ v) :
    ‖expect (A * B) z - expect A z * expect B z‖ ≤ 2 * Real.sqrt v := by
  have hdiff : expect (A * B) z - expect A z * expect B z =
      overlap (dag A z - star (expect A z) • z) (B z) := by
    rw [minus_left, ov_smul_left, star_star, expect, expect, expect, mul_apply_eq_comp]
    have hdag : overlap z (A (B z)) = overlap (dag A z) (B z) := by
      rw [dag_ov (dag A), dag_dag]
    rw [hdag]
  rw [hdiff]
  have hlenA : stateLength (dag A z - star (expect A z) • z) ≤ 2 * Real.sqrt v := by
    have hsq : dotR (dag A z - star (expect A z) • z)
        (dag A z - star (expect A z) • z) ≤ (2 * Real.sqrt v)^2 := by
      rw [mul_pow, Real.sq_sqrt hv]
      linarith only [(fluct_sq_le A hz).2, hAf, hAt]
    rw [← length_sq] at hsq
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (length_nonneg _), Real.sqrt_sq (by positivity)] at h
  have hlenB : stateLength (B z) ≤ 1 := by
    simpa only [length_one hz, mul_one] using hB z
  exact (norm_overlap_le _ _).trans
    ((mul_le_mul hlenA hlenB (length_nonneg _) (by positivity)).trans_eq (mul_one _))

lemma expect_norm_le {A : Op G} {z : State G} (hA : OpBound A 1) (hz : overlap z z = 1) :
    ‖expect A z‖ ≤ 1 := by
  have h := norm_overlap_le z (A z)
  rw [length_one hz, one_mul] at h
  exact h.trans (by simpa only [length_one hz, mul_one] using hA z)

lemma expect_mul3_approx {A B C : Op G} {z : State G}
    (hA : OpBound A 1) (hB : OpBound B 1) (hC : OpBound C 1) (hz : overlap z z = 1)
    {v : ℝ} (hv : 0 ≤ v)
    (hAf : axisVar (quadrature false A) z ≤ v) (hAt : axisVar (quadrature true A) z ≤ v)
    (hBf : axisVar (quadrature false B) z ≤ v) (hBt : axisVar (quadrature true B) z ≤ v) :
    ‖expect (A * B * C) z - expect A z * expect B z * expect C z‖ ≤ 4 * Real.sqrt v := by
  have hBC : OpBound (B * C) 1 := (hB.mul hC zero_le_one).mono (by norm_num)
  have h1 := expect_mul_approx hBC hz hv hAf hAt
  have h2 := expect_mul_approx hC hz hv hBf hBt
  have hsplit : expect (A * B * C) z - expect A z * expect B z * expect C z =
      (expect (A * (B * C)) z - expect A z * expect (B * C) z) +
      expect A z * (expect (B * C) z - expect B z * expect C z) := by
    rw [mul_assoc]; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have h3 : ‖expect A z‖ * ‖expect (B * C) z - expect B z * expect C z‖ ≤ 2 * Real.sqrt v :=
    (mul_le_of_le_one_left (norm_nonneg _) (expect_norm_le hA hz)).trans h2
  linarith only [h1, h3]

lemma detOp_approx {D : Index → Op G} {z : State G}
    (hD : ∀ i, OpBound (D i) 1) (hz : overlap z z = 1)
    {v : ℝ} (hv : 0 ≤ v) (hvar : ∀ i q, axisVar (quadrature q (D i)) z ≤ v) :
    ‖expect (detOp D) z - Bpoly (fun i => expect (D i) z)‖ ≤ 4 * Real.sqrt v := by
  let d := fun i => expect (D i) z
  have hterm (i j : Index) : ‖expect (D i * D j) z - d i * d j‖ ≤ 2 * Real.sqrt v :=
    expect_mul_approx (hD j) hz hv (hvar i false) (hvar i true)
  have heq : expect (detOp D) z - Bpoly d =
      (2 : ℂ)⁻¹ * ((expect (D (0, 0) * D (1, 1)) z - d (0, 0) * d (1, 1)) +
        (expect (D (1, 1) * D (0, 0)) z - d (1, 1) * d (0, 0)) -
        (expect (D (0, 1) * D (1, 0)) z - d (0, 1) * d (1, 0)) -
        (expect (D (1, 0) * D (0, 1)) z - d (1, 0) * d (0, 1))) := by
    rw [detOp_expand]
    simp only [expect, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      ov_smul, ov_add, ov_sub, Bpoly, d]
    ring
  rw [heq, norm_mul]
  have hhalf : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
  rw [hhalf]
  have h4 : ‖(expect (D (0, 0) * D (1, 1)) z - d (0, 0) * d (1, 1)) +
      (expect (D (1, 1) * D (0, 0)) z - d (1, 1) * d (0, 0)) -
      (expect (D (0, 1) * D (1, 0)) z - d (0, 1) * d (1, 0)) -
      (expect (D (1, 0) * D (0, 1)) z - d (1, 0) * d (0, 1))‖ ≤ 8 * Real.sqrt v := by
    have ha := norm_sub_le
      ((expect (D (0, 0) * D (1, 1)) z - d (0, 0) * d (1, 1)) +
        (expect (D (1, 1) * D (0, 0)) z - d (1, 1) * d (0, 0)) -
        (expect (D (0, 1) * D (1, 0)) z - d (0, 1) * d (1, 0)))
      (expect (D (1, 0) * D (0, 1)) z - d (1, 0) * d (0, 1))
    have hb := norm_sub_le
      ((expect (D (0, 0) * D (1, 1)) z - d (0, 0) * d (1, 1)) +
        (expect (D (1, 1) * D (0, 0)) z - d (1, 1) * d (0, 0)))
      (expect (D (0, 1) * D (1, 0)) z - d (0, 1) * d (1, 0))
    have hc := norm_add_le
      (expect (D (0, 0) * D (1, 1)) z - d (0, 0) * d (1, 1))
      (expect (D (1, 1) * D (0, 0)) z - d (1, 1) * d (0, 0))
    linarith only [ha, hb, hc, hterm (0, 0) (1, 1), hterm (1, 1) (0, 0),
      hterm (0, 1) (1, 0), hterm (1, 0) (0, 1)]
  linarith only [h4]

lemma expect_dag (A : Op G) (z : State G) : expect (dag A) z = star (expect A z) := by
  rw [expect, expect, ov_flip, dag_ov]

lemma cop_approx {D : Index → Op G} {R : Quad → Op G} {z : State G}
    (hD : ∀ i, OpBound (D i) 1) (hR : ∀ q, OpBound (R q) 1) (hz : overlap z z = 1)
    {v : ℝ} (hv : 0 ≤ v) (hvar : ∀ i q, axisVar (quadrature q (D i)) z ≤ v) :
    ‖expect (cop D R) z - Cpoly (fun i => expect (D i) z) (fun q => expect (R q) z)‖ ≤
      64 * Real.sqrt v := by
  have heq : expect (cop D R) z - Cpoly (fun i => expect (D i) z) (fun q => expect (R q) z) =
      ∑ q : Quad, (expect (D q.1 * D q.2 * dag (R q)) z -
        expect (D q.1) z * expect (D q.2) z * expect (dag (R q)) z) := by
    simp only [cop, Cpoly, expect, LinearMap.sum_apply, ov_sum, ← sum_sub_distrib]
    refine sum_congr rfl (fun q _ => ?_)
    rw [show overlap z (dag (R q) z) = star (overlap z (R q z)) from expect_dag (R q) z]
  rw [heq]
  refine (norm_sum_le _ _).trans ?_
  have hterm (q : Quad) :
      ‖expect (D q.1 * D q.2 * dag (R q)) z -
        expect (D q.1) z * expect (D q.2) z * expect (dag (R q)) z‖ ≤ 4 * Real.sqrt v :=
    expect_mul3_approx (hD q.1) (hD q.2) (dag_bound (hR q) zero_le_one) hz hv
      (hvar q.1 false) (hvar q.1 true) (hvar q.2 false) (hvar q.2 true)
  refine (sum_le_sum (fun q _ => hterm q)).trans ?_
  simp only [sum_const, card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card Quad : ℝ) = 16 := by simp [Quad, Index, Spin]
  rw [hcard]
  linarith

#print axioms rank_one_rotate
#print axioms compact_gap
#print axioms detOp_approx
#print axioms cop_approx
end Hubbard.GraphPair.Reflect.Extended.Triplet
