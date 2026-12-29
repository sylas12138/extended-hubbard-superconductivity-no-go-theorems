module

public import NoGo.LocalityLR
public import NoGo.WardSylvester
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Exact QBP real-time kernel, Fourier identity, Sylvester bridge, and 0th-order truncation

We construct the explicit QBP filter kernel
`qbpKernel(t) = (4/π) ∑_{n ≥ 0} exp(-(2n+1)π|t|)/(2n+1)` (zero at the null point `t = 0`),
prove its exponential moments up to rate `π/2`, prove its exact Fourier transform equals
`Spectral.filter`, identify the Sylvester QBP field `TraceJet.phi H u x` with the
real-time integral `qbpInt (H x) (δ u H x)`, and establish the volume-independent
0th-order QBP truncation bound.
-/

noncomputable section
namespace Hubbard.Ward.Locality

open MeasureTheory Filter Topology Matrix NormedSpace
open scoped ContDiff Matrix.Norms.L2Operator

section Kernel

/-- The `n`-th odd-frequency exponential term of the QBP filter kernel. -/
def qbpTerm (n : ℕ) (t : ℝ) : ℝ :=
  (4 / Real.pi) * Real.exp (-((2 * n + 1 : ℕ) : ℝ) * Real.pi * |t|) / ((2 * n + 1 : ℕ) : ℝ)

/-- The exact real-time QBP filter kernel `f(t)` (zero at `t = 0`, a null set). -/
def qbpKernel (t : ℝ) : ℝ :=
  if t = 0 then 0 else ∑' n : ℕ, qbpTerm n t

theorem qbpTerm_nonneg (n : ℕ) (t : ℝ) : 0 ≤ qbpTerm n t := by
  unfold qbpTerm
  have := Real.pi_pos
  positivity

theorem qbpKernel_nonneg (t : ℝ) : 0 ≤ qbpKernel t := by
  unfold qbpKernel
  split_ifs
  · exact le_rfl
  · exact tsum_nonneg fun n => qbpTerm_nonneg n t

theorem qbpKernel_neg (t : ℝ) : qbpKernel (-t) = qbpKernel t := by
  unfold qbpKernel qbpTerm
  simp [abs_neg]

theorem qbpTerm_summable {t : ℝ} (ht : t ≠ 0) : Summable (fun n : ℕ => qbpTerm n t) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs : 0 < |t| := abs_pos.mpr ht
  let r := Real.exp (-(2 * Real.pi * |t|))
  have hr_nonneg : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hgeom : Summable (fun n : ℕ => (4 / Real.pi) * r ^ n) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left (4 / Real.pi)
  refine Summable.of_nonneg_of_le (fun n => qbpTerm_nonneg n t) (fun n => ?_) hgeom
  unfold qbpTerm
  have hden : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hexp : Real.exp (-((2 * n + 1 : ℕ) : ℝ) * Real.pi * |t|) ≤ r ^ n := by
    rw [show r ^ n = Real.exp (-(2 * (n : ℝ) * Real.pi * |t|)) by
      rw [← Real.exp_natCast_mul]; congr 1; ring]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  calc (4 / Real.pi) * Real.exp (-((2 * n + 1 : ℕ) : ℝ) * Real.pi * |t|) / ((2 * n + 1 : ℕ) : ℝ)
      ≤ (4 / Real.pi) * Real.exp (-((2 * n + 1 : ℕ) : ℝ) * Real.pi * |t|) / 1 :=
        div_le_div_of_nonneg_left (by positivity) zero_lt_one hden
    _ = (4 / Real.pi) * Real.exp (-((2 * n + 1 : ℕ) : ℝ) * Real.pi * |t|) := div_one _
    _ ≤ (4 / Real.pi) * r ^ n := mul_le_mul_of_nonneg_left hexp (by positivity)

theorem integrable_exp_neg_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => Real.exp (-c * |t|)) := by
  have hIic : IntegrableOn (fun t : ℝ => Real.exp (-c * |t|)) (Set.Iic 0) := by
    refine (integrableOn_exp_mul_Iic hc 0).congr_fun (fun t ht => ?_) measurableSet_Iic
    rw [abs_of_nonpos ht]
    congr 1; ring
  have hIoi : IntegrableOn (fun t : ℝ => Real.exp (-c * |t|)) (Set.Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun (fun t ht => ?_) measurableSet_Ioi
    rw [abs_of_pos ht]
  have hunion : (Set.Iic (0 : ℝ)) ∪ (Set.Ioi (0 : ℝ)) = Set.univ := Set.Iic_union_Ioi
  rw [← integrableOn_univ, ← hunion]
  exact hIic.union hIoi

theorem integral_exp_neg_abs {c : ℝ} (hc : 0 < c) :
    ∫ t : ℝ, Real.exp (-c * |t|) = 2 / c := by
  have hIic : IntegrableOn (fun t : ℝ => Real.exp (-c * |t|)) (Set.Iic 0) := by
    refine (integrableOn_exp_mul_Iic hc 0).congr_fun (fun t ht => ?_) measurableSet_Iic
    rw [abs_of_nonpos ht]; congr 1; ring
  have hIoi : IntegrableOn (fun t : ℝ => Real.exp (-c * |t|)) (Set.Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun (fun t ht => ?_) measurableSet_Ioi
    rw [abs_of_pos ht]
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hIic hIoi]
  have h1 : ∫ t in Set.Iic (0 : ℝ), Real.exp (-c * |t|) = 1 / c := by
    have heq : Set.EqOn (fun t : ℝ => Real.exp (-c * |t|)) (fun t : ℝ => Real.exp (c * t)) (Set.Iic 0) :=
      fun t ht => by dsimp only; rw [abs_of_nonpos ht]; congr 1; ring
    rw [setIntegral_congr_fun measurableSet_Iic heq, integral_exp_mul_Iic hc 0, mul_zero, Real.exp_zero]
  have h2 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * |t|) = 1 / c := by
    have heq : Set.EqOn (fun t : ℝ => Real.exp (-c * |t|)) (fun t : ℝ => Real.exp (-c * t)) (Set.Ioi 0) :=
      fun t ht => by dsimp only; rw [abs_of_pos ht]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_exp_mul_Ioi (neg_lt_zero.mpr hc) 0,
      mul_zero, Real.exp_zero]
    ring
  rw [h1, h2]
  ring

theorem integral_exp_neg_abs_mul_cexp {c : ℝ} (hc : 0 < c) (s : ℝ) :
    ∫ t : ℝ, (Real.exp (-c * |t|) : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (t : ℂ)) =
      (2 * (c : ℂ)) / ((c : ℂ) ^ 2 + (s : ℂ) ^ 2) := by
  let a₁ : ℂ := (c : ℂ) + Complex.I * (s : ℂ)
  let a₂ : ℂ := -(c : ℂ) + Complex.I * (s : ℂ)
  have ha₁ : 0 < a₁.re := by simp [a₁, hc]
  have ha₂ : a₂.re < 0 := by simp [a₂, hc]
  have hIic : IntegrableOn
      (fun t : ℝ => (Real.exp (-c * |t|) : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (t : ℂ)))
      (Set.Iic 0) := by
    refine (integrableOn_exp_mul_complex_Iic ha₁ 0).congr_fun (fun t ht => ?_) measurableSet_Iic
    rw [abs_of_nonpos ht, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; simp [a₁]; ring
  have hIoi : IntegrableOn
      (fun t : ℝ => (Real.exp (-c * |t|) : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (t : ℂ)))
      (Set.Ioi 0) := by
    refine (integrableOn_exp_mul_complex_Ioi ha₂ 0).congr_fun (fun t ht => ?_) measurableSet_Ioi
    rw [abs_of_pos ht, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; simp [a₂]; ring
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hIic hIoi]
  have h1 : ∫ t in Set.Iic (0 : ℝ),
      (Real.exp (-c * |t|) : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (t : ℂ)) = 1 / a₁ := by
    have heq : Set.EqOn
        (fun t : ℝ => (Real.exp (-c * |t|) : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (t : ℂ)))
        (fun t : ℝ => Complex.exp (a₁ * (t : ℂ))) (Set.Iic 0) := by
      intro t ht
      dsimp only
      rw [abs_of_nonpos ht, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; simp [a₁]; ring
    rw [setIntegral_congr_fun measurableSet_Iic heq, integral_exp_mul_complex_Iic ha₁ 0]
    simp
  have h2 : ∫ t in Set.Ioi (0 : ℝ),
      (Real.exp (-c * |t|) : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (t : ℂ)) = -1 / a₂ := by
    have heq : Set.EqOn
        (fun t : ℝ => (Real.exp (-c * |t|) : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (t : ℂ)))
        (fun t : ℝ => Complex.exp (a₂ * (t : ℂ))) (Set.Ioi 0) := by
      intro t ht
      dsimp only
      rw [abs_of_pos ht, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; simp [a₂]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_exp_mul_complex_Ioi ha₂ 0]
    simp
  rw [h1, h2]
  have hne1 : a₁ ≠ 0 := fun h => by rw [h] at ha₁; simp at ha₁
  have hne2 : a₂ ≠ 0 := fun h => by rw [h] at ha₂; simp at ha₂
  have hne3 : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 ≠ 0 := by
    have : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = -a₁ * a₂ := by
      simp only [a₁, a₂]
      ring_nf
      simp [Complex.I_sq]
    rw [this]
    exact mul_ne_zero (neg_ne_zero.mpr hne1) hne2
  field_simp [hne1, hne2, hne3]
  simp only [a₁, a₂]
  ring_nf
  simp [Complex.I_sq]

theorem summable_inv_odd_sq : Summable (fun n : ℕ => (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 2) := by
  have h1 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have h0 := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective
    refine h0.congr fun n => ?_
    simp [one_div]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h1
  apply one_div_le_one_div_of_le (by positivity)
  have hle : ((n : ℝ) + 1) ≤ ((2 * n + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact pow_le_pow_left₀ (by positivity) hle 2

theorem qbpTerm_mul_exp_integrable (n : ℕ) {a : ℝ} (ha : a < Real.pi) :
    Integrable (fun t : ℝ => qbpTerm n t * Real.exp (a * |t|)) := by
  have hc : 0 < ((2 * n + 1 : ℕ) : ℝ) * Real.pi - a := by
    have h1 : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    nlinarith [Real.pi_pos]
  have heq : (fun t : ℝ => qbpTerm n t * Real.exp (a * |t|)) =
      fun t : ℝ => ((4 / Real.pi) / ((2 * n + 1 : ℕ) : ℝ)) *
        Real.exp (-(((2 * n + 1 : ℕ) : ℝ) * Real.pi - a) * |t|) := by
    funext t
    unfold qbpTerm
    rw [mul_div_right_comm, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq]
  exact (integrable_exp_neg_abs hc).const_mul _

theorem integral_qbpTerm_mul_exp (n : ℕ) {a : ℝ} (ha : a < Real.pi) :
    ∫ t : ℝ, qbpTerm n t * Real.exp (a * |t|) =
      (8 / Real.pi) / (((2 * n + 1 : ℕ) : ℝ) * (((2 * n + 1 : ℕ) : ℝ) * Real.pi - a)) := by
  have hc : 0 < ((2 * n + 1 : ℕ) : ℝ) * Real.pi - a := by
    have h1 : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    nlinarith [Real.pi_pos]
  have heq : (fun t : ℝ => qbpTerm n t * Real.exp (a * |t|)) =
      fun t : ℝ => ((4 / Real.pi) / ((2 * n + 1 : ℕ) : ℝ)) *
        Real.exp (-(((2 * n + 1 : ℕ) : ℝ) * Real.pi - a) * |t|) := by
    funext t
    unfold qbpTerm
    rw [mul_div_right_comm, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq, integral_const_mul, integral_exp_neg_abs hc]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hodd : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hpi, hodd, hc.ne']
  ring

theorem summable_integral_qbpTerm_mul_exp {a : ℝ} (ha0 : 0 ≤ a) (ha : a < Real.pi) :
    Summable (fun n : ℕ => ∫ t : ℝ, qbpTerm n t * Real.exp (a * |t|)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpa : 0 < Real.pi - a := sub_pos.mpr ha
  refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun t =>
    mul_nonneg (qbpTerm_nonneg n t) (Real.exp_pos _).le) (fun n => ?_)
    (summable_inv_odd_sq.mul_left ((8 / Real.pi) / (Real.pi - a)))
  rw [integral_qbpTerm_mul_exp n ha]
  have h1 : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hden : ((2 * n + 1 : ℕ) : ℝ) * (Real.pi - a) ≤ ((2 * n + 1 : ℕ) : ℝ) * Real.pi - a := by
    nlinarith
  have hden2 : ((2 * n + 1 : ℕ) : ℝ) ^ 2 * (Real.pi - a) ≤
      ((2 * n + 1 : ℕ) : ℝ) * (((2 * n + 1 : ℕ) : ℝ) * Real.pi - a) := by
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hden (by positivity)
  have hpos1 : 0 < ((2 * n + 1 : ℕ) : ℝ) ^ 2 * (Real.pi - a) := by positivity
  have hodd : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc (8 / Real.pi) / (((2 * n + 1 : ℕ) : ℝ) * (((2 * n + 1 : ℕ) : ℝ) * Real.pi - a))
      ≤ (8 / Real.pi) / (((2 * n + 1 : ℕ) : ℝ) ^ 2 * (Real.pi - a)) :=
        div_le_div_of_nonneg_left (by positivity) hpos1 hden2
    _ = ((8 / Real.pi) / (Real.pi - a)) * (1 / ((2 * n + 1 : ℕ) : ℝ) ^ 2) := by
        field_simp [Real.pi_ne_zero, hpa.ne', hodd]

theorem qbpKernel_ae_eq_tsum :
    qbpKernel =ᵐ[volume] fun t : ℝ => ∑' n : ℕ, qbpTerm n t := by
  have h0 : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]
    exact measure_singleton 0
  filter_upwards [h0] with t ht
  have hne : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
  simp [qbpKernel, hne]

theorem qbpKernel_measurable : Measurable qbpKernel := by
  unfold qbpKernel
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  refine Measurable.tsum fun n => ?_
  unfold qbpTerm
  fun_prop

theorem qbpKernel_mul_exp_integrable {a : ℝ} (ha0 : 0 ≤ a) (ha : a < Real.pi) :
    Integrable (fun t : ℝ => qbpKernel t * Real.exp (a * |t|)) := by
  let f : ℕ → ℝ → ℝ := fun n t => if t = 0 then 0 else qbpTerm n t * Real.exp (a * |t|)
  have hf_nn : ∀ n t, 0 ≤ f n t := fun n t => by
    dsimp [f]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (qbpTerm_nonneg n t) (Real.exp_pos _).le
  have hf_meas : ∀ n, Measurable (f n) := fun n => by
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    unfold qbpTerm; fun_prop
  have hsum_eq : ∀ t : ℝ, qbpKernel t * Real.exp (a * |t|) = ∑' n : ℕ, f n t := by
    intro t
    by_cases ht : t = 0
    · simp [qbpKernel, f, ht]
    · simp only [qbpKernel, f, ht, ite_false]
      rw [tsum_mul_right]
  have hf_summable : ∀ t : ℝ, Summable (fun n : ℕ => f n t) := by
    intro t
    by_cases ht : t = 0
    · simp [f, ht, summable_zero]
    · simp only [f, ht, ite_false]
      exact (qbpTerm_summable ht).mul_right _
  have hf_int : ∀ n, Integrable (f n) := fun n => by
    refine (qbpTerm_mul_exp_integrable n ha).congr ?_
    have h0 : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
    filter_upwards [h0] with t ht
    simp [f, Set.mem_compl_singleton_iff.mp ht]
  have hf_int_eq : ∀ n, ∫ t : ℝ, f n t = ∫ t : ℝ, qbpTerm n t * Real.exp (a * |t|) := fun n => by
    refine integral_congr_ae ?_
    have h0 : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
    filter_upwards [h0] with t ht
    simp [f, Set.mem_compl_singleton_iff.mp ht]
  refine ⟨(qbpKernel_measurable.mul (by fun_prop)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have henorm : (fun t : ℝ => ‖qbpKernel t * Real.exp (a * |t|)‖ₑ) =
      fun t : ℝ => ∑' n : ℕ, ENNReal.ofReal (f n t) := by
    funext t
    rw [Real.eNorm_eq_ofReal (mul_nonneg (qbpKernel_nonneg t) (Real.exp_pos _).le),
      hsum_eq t, ENNReal.ofReal_tsum_of_nonneg (fun n => hf_nn n t) (hf_summable t)]
  rw [henorm, lintegral_tsum fun n => (hf_meas n).ennreal_ofReal.aemeasurable]
  have hterm : ∀ n, ∫⁻ t : ℝ, ENNReal.ofReal (f n t) =
      ENNReal.ofReal (∫ t : ℝ, qbpTerm n t * Real.exp (a * |t|)) := fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hf_int n) (Filter.Eventually.of_forall (hf_nn n)),
      hf_int_eq n]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n => integral_nonneg fun t => mul_nonneg (qbpTerm_nonneg n t) (Real.exp_pos _).le)
    (summable_integral_qbpTerm_mul_exp ha0 ha)]
  exact ENNReal.ofReal_lt_top

theorem qbpKernel_integrable : Integrable qbpKernel := by
  simpa using qbpKernel_mul_exp_integrable (a := 0) le_rfl Real.pi_pos

/-- Finite exponential moment `I_{π/2} = ∫ qbpKernel(t) exp((π/2)|t|) dt`. -/
def qbpExpMoment : ℝ := ∫ t : ℝ, qbpKernel t * Real.exp ((Real.pi / 2) * |t|)

theorem qbpExpMoment_nonneg : 0 ≤ qbpExpMoment :=
  integral_nonneg fun t => mul_nonneg (qbpKernel_nonneg t) (Real.exp_pos _).le

/-- Exponential tail bound for the QBP kernel via Markov's inequality at rate `π/2`. -/
theorem qbpKernel_tail_le {T : ℝ} (_hT : 0 ≤ T) :
    ∫ t in {t : ℝ | T ≤ |t|}, qbpKernel t ≤ qbpExpMoment * Real.exp (-(Real.pi / 2) * T) := by
  have hpi2 : Real.pi / 2 < Real.pi := half_lt_self Real.pi_pos
  have hpi2_nn : 0 ≤ Real.pi / 2 := (half_pos Real.pi_pos).le
  have hint1 : IntegrableOn qbpKernel {t : ℝ | T ≤ |t|} := qbpKernel_integrable.integrableOn
  have hint2 : IntegrableOn (fun t : ℝ => (qbpKernel t * Real.exp ((Real.pi / 2) * |t|)) *
      Real.exp (-(Real.pi / 2) * T)) {t : ℝ | T ≤ |t|} :=
    ((qbpKernel_mul_exp_integrable hpi2_nn hpi2).mul_const _).integrableOn
  have hmono : ∫ t in {t : ℝ | T ≤ |t|}, qbpKernel t ≤
      ∫ t in {t : ℝ | T ≤ |t|}, (qbpKernel t * Real.exp ((Real.pi / 2) * |t|)) *
        Real.exp (-(Real.pi / 2) * T) := by
    refine setIntegral_mono_on hint1 hint2 (isClosed_le continuous_const continuous_abs).measurableSet ?_
    intro t ht
    have h1 : 1 ≤ Real.exp ((Real.pi / 2) * |t|) * Real.exp (-(Real.pi / 2) * T) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [Real.pi_pos, Set.mem_ofPred.mp ht])
    calc qbpKernel t = qbpKernel t * 1 := (mul_one _).symm
      _ ≤ qbpKernel t * (Real.exp ((Real.pi / 2) * |t|) * Real.exp (-(Real.pi / 2) * T)) :=
          mul_le_mul_of_nonneg_left h1 (qbpKernel_nonneg t)
      _ = (qbpKernel t * Real.exp ((Real.pi / 2) * |t|)) * Real.exp (-(Real.pi / 2) * T) := by ring
  refine hmono.trans ?_
  rw [integral_mul_const]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact setIntegral_le_integral (qbpKernel_mul_exp_integrable hpi2_nn hpi2)
    (Filter.Eventually.of_forall fun t => mul_nonneg (qbpKernel_nonneg t) (Real.exp_pos _).le)

end Kernel

section FourierIdentity

private theorem integral_qbpKernel_cexp_eq_tsum (s : ℝ) :
    ∫ t : ℝ, (qbpKernel t : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (t : ℂ)) =
      ∑' n : ℕ, (8 : ℂ) / ((((2 * n + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) ^ 2 + (s : ℂ) ^ 2) := by
  let F : ℕ → ℝ → ℂ := fun n t =>
    (qbpTerm n t : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (t : ℂ))
  have hnorm : ∀ n t, ‖F n t‖ = qbpTerm n t := fun n t => by
    simp only [F, norm_mul, Complex.norm_real, Real.norm_of_nonneg (qbpTerm_nonneg n t)]
    have hexp : ‖Complex.exp (Complex.I * (s : ℂ) * (t : ℂ))‖ = 1 := by
      rw [show Complex.I * (s : ℂ) * (t : ℂ) = ((s * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (s * t)
    rw [hexp, mul_one]
  have hF_int : ∀ n, Integrable (F n) := fun n => by
    have hmeas : AEStronglyMeasurable (F n) volume := by
      have : Continuous (F n) := by unfold F qbpTerm; fun_prop
      exact this.aestronglyMeasurable
    refine (qbpTerm_mul_exp_integrable n (a := 0) Real.pi_pos).mono' hmeas ?_
    filter_upwards with t
    simp [hnorm n t]
  have hF_sum : Summable (fun n : ℕ => ∫ t : ℝ, ‖F n t‖) := by
    have := summable_integral_qbpTerm_mul_exp (a := 0) le_rfl Real.pi_pos
    simpa [hnorm] using this
  have hae : (fun t : ℝ => (qbpKernel t : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (t : ℂ))) =ᵐ[volume]
      fun t : ℝ => ∑' n : ℕ, F n t := by
    filter_upwards [qbpKernel_ae_eq_tsum] with t ht
    rw [ht, Complex.ofReal_tsum, tsum_mul_right]
  rw [integral_congr_ae hae, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  refine tsum_congr fun n => ?_
  have hc : 0 < ((2 * n + 1 : ℕ) : ℝ) * Real.pi := by
    have := Real.pi_pos
    have : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
    positivity
  have hrew : F n = fun t : ℝ =>
      (((4 / Real.pi) / ((2 * n + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
        ((Real.exp (-(((2 * n + 1 : ℕ) : ℝ) * Real.pi) * |t|) : ℂ) *
          Complex.exp (Complex.I * (s : ℂ) * (t : ℂ))) := by
    funext t
    simp only [F, qbpTerm]
    push_cast
    ring
  rw [hrew, integral_const_mul, integral_exp_neg_abs_mul_cexp hc s]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hodd : (((2 * n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hden : ((((2 * n + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) ^ 2 + (s : ℂ) ^ 2) ≠ 0 := by
    have hcast : ((((2 * n + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) ^ 2 + (s : ℂ) ^ 2) =
        ((((((2 * n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 + s ^ 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hden2 : ((((2 * n + 1 : ℕ) : ℝ) * Real.pi : ℂ) ^ 2 + (s : ℂ) ^ 2) =
      (((2 * n + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) ^ 2 + (s : ℂ) ^ 2 := by push_cast; rfl
  rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_mul, hden2]
  field_simp [hpi, hodd, hden]
  ring

private theorem half_add_I_mem_compl (y : ℝ) :
    ((1 / 2 : ℂ) + Complex.I * (y : ℂ)) ∈ Complex.integerComplement := by
  intro ⟨m, hm⟩
  have hre := congrArg Complex.re hm
  have h12 : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  simp only [Complex.intCast_re, Complex.add_re, h12, Complex.mul_re,
    Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im, Complex.ofReal_im,
    mul_zero, sub_zero, add_zero] at hre
  have h2 : (2 * m : ℤ) = 1 := by
    exact_mod_cast (show ((2 * m : ℤ) : ℝ) = 1 by push_cast; linarith)
  omega

private theorem partial_sum_regroup (x : ℂ) (N : ℕ) :
    1 / x + ∑ j ∈ Finset.range N, (1 / (x - (j + 1)) + 1 / (x + (j + 1))) =
      (∑ j ∈ Finset.range N, (1 / (x + j) + 1 / (x - (j + 1)))) + 1 / (x + N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ih]
    push_cast
    ring

private theorem tsum_odd_pi_sq_ne_zero {s : ℝ} (hs : s ≠ 0) :
    (∑' n : ℕ, (8 : ℂ) / ((((2 * n + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) ^ 2 + (s : ℂ) ^ 2)) =
      ((Hubbard.Ward.Spectral.filter 0 s : ℝ) : ℂ) := by
  let y : ℝ := s / (2 * Real.pi)
  let x : ℂ := (1 / 2 : ℂ) + Complex.I * (y : ℂ)
  have hx : x ∈ Complex.integerComplement := half_add_I_mem_compl y
  have hcot := tendsto_logDeriv_euler_cot_sub hx
  have hadd : Tendsto (fun N : ℕ =>
      1 / x + ∑ j ∈ Finset.range N, (1 / (x - (j + 1)) + 1 / (x + (j + 1))))
      atTop (𝓝 ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * x))) := by
    have h1 := hcot.const_add (1 / x)
    have hlim : 1 / x + ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * x) - 1 / x) =
        (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * x) := by ring
    rw [hlim] at h1
    simpa [cotTerm, one_div] using h1
  have hrem : Tendsto (fun N : ℕ => (1 : ℂ) / (x + (N : ℂ))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    refine ⟨M, fun N hN => ?_⟩
    rw [dist_zero_right, norm_div, norm_one]
    have hre : (N : ℝ) ≤ (x + (N : ℂ)).re := by
      have h12 : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
      simp only [x, Complex.add_re, h12, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
        zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.natCast_re]
      linarith
    have hnorm : (N : ℝ) ≤ ‖x + (N : ℂ)‖ := hre.trans (Complex.re_le_norm _)
    have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (lt_trans (by positivity) hM) (by exact_mod_cast hN)
    have h1 : 1 / ‖x + (N : ℂ)‖ ≤ 1 / (N : ℝ) :=
      one_div_le_one_div_of_le hNpos hnorm
    have h2 : 1 / (N : ℝ) < ε := by
      rw [div_lt_iff₀ hNpos]
      have hMle : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hM hMle)
      linarith
    exact lt_of_le_of_lt h1 h2
  have hpair_lim : Tendsto (fun N : ℕ =>
      ∑ j ∈ Finset.range N, (1 / (x + (j : ℂ)) + 1 / (x - ((j : ℂ) + 1))))
      atTop (𝓝 ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * x))) := by
    have hsub := hadd.sub hrem
    rw [sub_zero] at hsub
    refine hsub.congr fun N => ?_
    rw [partial_sum_regroup]
    ring
  have hterm_eq : ∀ j : ℕ,
      1 / (x + (j : ℂ)) + 1 / (x - ((j : ℂ) + 1)) =
        -(Complex.I * (s : ℂ) * (Real.pi : ℂ) / 2) *
          ((8 : ℂ) / ((((2 * j + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) ^ 2 + (s : ℂ) ^ 2)) := by
    intro j
    have h1 : x + (j : ℂ) = (((2 * j + 1 : ℕ) : ℂ) * (Real.pi : ℂ) + Complex.I * (s : ℂ)) /
        (2 * (Real.pi : ℂ)) := by
      simp only [x, y]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp [hpi]
      ring
    have h2 : x - ((j : ℂ) + 1) = (-(((2 * j + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) + Complex.I * (s : ℂ)) /
        (2 * (Real.pi : ℂ)) := by
      simp only [x, y]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp [hpi]
      ring
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have ha_pos : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) * Real.pi := by
      have := Real.pi_pos; positivity
    have hne1 : (((2 * j + 1 : ℕ) : ℂ) * (Real.pi : ℂ) + Complex.I * (s : ℂ)) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.ofReal_re,
        Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero, Complex.I_re, zero_mul,
        Complex.I_im, add_zero, Complex.zero_re] at hre
      linarith
    have hne2 : (-(((2 * j + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) + Complex.I * (s : ℂ)) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.natCast_re,
        Complex.ofReal_re, Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.I_re, zero_mul, Complex.I_im, add_zero, Complex.zero_re] at hre
      linarith
    have hne3 : ((((2 * j + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) ^ 2 + (s : ℂ) ^ 2) ≠ 0 := by
      have hre : 0 < (((((2 * j + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) ^ 2 + (s : ℂ) ^ 2)).re := by
        have hcast : ((((2 * j + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) ^ 2 + (s : ℂ) ^ 2) =
            ((((((2 * j + 1 : ℕ) : ℝ) * Real.pi) ^ 2 + s ^ 2 : ℝ) : ℂ)) := by
          push_cast; ring
        rw [hcast, Complex.ofReal_re]
        positivity
      intro h0; rw [h0] at hre; simp at hre
    rw [h1, h2]
    have hprod : ((((2 * j + 1 : ℕ) : ℂ) * (Real.pi : ℂ) + Complex.I * (s : ℂ)) *
        (-(((2 * j + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) + Complex.I * (s : ℂ))) =
        -((((2 * j + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) ^ 2 + (s : ℂ) ^ 2) := by
      ring_nf; simp [Complex.I_sq]; ring
    have hsum2 : (1 : ℂ) / ((((2 * j + 1 : ℕ) : ℂ) * (Real.pi : ℂ) + Complex.I * (s : ℂ)) / (2 * (Real.pi : ℂ))) +
        1 / ((-(((2 * j + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) + Complex.I * (s : ℂ)) / (2 * (Real.pi : ℂ))) =
        (4 * (Real.pi : ℂ) * Complex.I * (s : ℂ)) /
          ((((2 * j + 1 : ℕ) : ℂ) * (Real.pi : ℂ) + Complex.I * (s : ℂ)) *
            (-(((2 * j + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) + Complex.I * (s : ℂ))) := by
      field_simp [hpi, hne1, hne2]
      ring
    rw [hsum2, hprod]
    field_simp [hne3]
    ring
  have htsum_summable : Summable (fun j : ℕ =>
      (8 : ℂ) / ((((2 * j + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) ^ 2 + (s : ℂ) ^ 2)) := by
    refine Summable.of_norm_bounded (g := fun j : ℕ => (8 / Real.pi ^ 2) * (1 / ((2 * j + 1 : ℕ) : ℝ) ^ 2))
      (summable_inv_odd_sq.mul_left _) fun j => ?_
    have hcast : ((((2 * j + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) ^ 2 + (s : ℂ) ^ 2) =
        ((((((2 * j + 1 : ℕ) : ℝ) * Real.pi) ^ 2 + s ^ 2 : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hcast, norm_div, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hden : (((2 * j + 1 : ℕ) : ℝ) * Real.pi) ^ 2 ≤
        (((2 * j + 1 : ℕ) : ℝ) * Real.pi) ^ 2 + s ^ 2 := by nlinarith [sq_nonneg s]
    have hpos : 0 < (((2 * j + 1 : ℕ) : ℝ) * Real.pi) ^ 2 := by
      have := Real.pi_pos; positivity
    calc (8 : ℝ) / ((((2 * j + 1 : ℕ) : ℝ) * Real.pi) ^ 2 + s ^ 2)
        ≤ 8 / (((2 * j + 1 : ℕ) : ℝ) * Real.pi) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) hpos hden
      _ = (8 / Real.pi ^ 2) * (1 / ((2 * j + 1 : ℕ) : ℝ) ^ 2) := by ring
  have hsum_eq : -(Complex.I * (s : ℂ) * (Real.pi : ℂ) / 2) *
      (∑' j : ℕ, (8 : ℂ) / ((((2 * j + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) ^ 2 + (s : ℂ) ^ 2)) =
      (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * x) := by
    have h1 := (htsum_summable.hasSum.tendsto_sum_nat).const_mul (-(Complex.I * (s : ℂ) * (Real.pi : ℂ) / 2))
    have h2 : Tendsto (fun N : ℕ =>
        ∑ j ∈ Finset.range N, (1 / (x + (j : ℂ)) + 1 / (x - ((j : ℂ) + 1))))
        atTop (𝓝 (-(Complex.I * (s : ℂ) * (Real.pi : ℂ) / 2) *
          ∑' j : ℕ, (8 : ℂ) / ((((2 * j + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) ^ 2 + (s : ℂ) ^ 2))) := by
      refine h1.congr fun N => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (hterm_eq j).symm
    exact tendsto_nhds_unique h2 hpair_lim
  have hcot_val : (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * x) =
      -(Complex.I * (Real.pi : ℂ)) * (((Real.exp s - 1) / (1 + Real.exp s) : ℝ) : ℂ) := by
    have harg : (Real.pi : ℂ) * x = Complex.I * ((s : ℂ) / 2) + (Real.pi : ℂ) / 2 := by
      simp only [x, y]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi]; ring
    rw [harg, Complex.cot, Complex.cos_add_pi_div_two, Complex.sin_add_pi_div_two]
    rw [show Complex.I * ((s : ℂ) / 2) = ((s / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.sin_mul_I, Complex.cos_mul_I, Complex.sinh, Complex.cosh]
    have hexp_pos : (0 : ℝ) < 1 + Real.exp s := by positivity
    have hcsum : Complex.exp ((s / 2 : ℝ) : ℂ) + Complex.exp (-((s / 2 : ℝ) : ℂ)) ≠ 0 := by
      have h1 : Complex.exp ((s / 2 : ℝ) : ℂ) + Complex.exp (-((s / 2 : ℝ) : ℂ)) =
          ((Real.exp (s / 2) + Real.exp (-(s / 2)) : ℝ) : ℂ) := by push_cast [Complex.ofReal_exp]; rfl
      rw [h1]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    have h1s : (1 : ℂ) + Complex.exp (s : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr hexp_pos.ne'
    have hexp_mul : Complex.exp ((s : ℂ) / 2) * Complex.exp ((s : ℂ) / 2) =
        Complex.exp (s : ℂ) := by
      rw [← Complex.exp_add]
      congr 1; ring
    have hexp_inv : Complex.exp ((s : ℂ) / 2) * Complex.exp (-((s : ℂ) / 2)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hcsum' : Complex.exp ((s : ℂ) / 2) + Complex.exp (-((s : ℂ) / 2)) ≠ 0 := by
      simpa [Complex.ofReal_div, Complex.ofReal_ofNat] using hcsum
    have hne : Complex.exp ((s : ℂ) / 2) ≠ 0 := Complex.exp_ne_zero _
    have hratio : (Complex.exp ((s : ℂ) / 2) - Complex.exp (-((s : ℂ) / 2))) /
        (Complex.exp ((s : ℂ) / 2) + Complex.exp (-((s : ℂ) / 2))) =
        (Complex.exp (s : ℂ) - 1) / (1 + Complex.exp (s : ℂ)) := by
      have h1 : Complex.exp ((s : ℂ) / 2) * (Complex.exp ((s : ℂ) / 2) - Complex.exp (-((s : ℂ) / 2))) =
          Complex.exp (s : ℂ) - 1 := by rw [mul_sub, hexp_mul, hexp_inv]
      have h2 : Complex.exp ((s : ℂ) / 2) * (Complex.exp ((s : ℂ) / 2) + Complex.exp (-((s : ℂ) / 2))) =
          1 + Complex.exp (s : ℂ) := by rw [mul_add, hexp_mul, hexp_inv, add_comm]
      rw [div_eq_div_iff hcsum' h1s]
      apply mul_left_cancel₀ hne
      calc Complex.exp ((s : ℂ) / 2) * ((Complex.exp ((s : ℂ) / 2) - Complex.exp (-((s : ℂ) / 2))) *
              (1 + Complex.exp (s : ℂ)))
          = (Complex.exp ((s : ℂ) / 2) * (Complex.exp ((s : ℂ) / 2) - Complex.exp (-((s : ℂ) / 2)))) *
              (1 + Complex.exp (s : ℂ)) := by ring
        _ = (Complex.exp (s : ℂ) - 1) *
              (Complex.exp ((s : ℂ) / 2) * (Complex.exp ((s : ℂ) / 2) + Complex.exp (-((s : ℂ) / 2)))) := by
            rw [h1, h2]
        _ = Complex.exp ((s : ℂ) / 2) * ((Complex.exp (s : ℂ) - 1) *
              (Complex.exp ((s : ℂ) / 2) + Complex.exp (-((s : ℂ) / 2)))) := by ring
    push_cast [Complex.ofReal_exp]
    have hdiv2 : ((Complex.exp ((s : ℂ) / 2) - Complex.exp (-((s : ℂ) / 2))) / 2 * Complex.I) /
        ((Complex.exp ((s : ℂ) / 2) + Complex.exp (-((s : ℂ) / 2))) / 2) =
        Complex.I * ((Complex.exp ((s : ℂ) / 2) - Complex.exp (-((s : ℂ) / 2))) /
          (Complex.exp ((s : ℂ) / 2) + Complex.exp (-((s : ℂ) / 2)))) := by
      field_simp [hcsum']
    rw [neg_div, hdiv2, hratio]
    ring
  have hfilter : Hubbard.Ward.Spectral.filter 0 s =
      2 * ((Real.exp s - 1) / (s * (1 + Real.exp s))) := by
    simp only [Hubbard.Ward.Spectral.filter, Hubbard.Ward.Spectral.quotientExp,
      ite_eq_right hs.symm, Real.exp_zero, sub_zero]
    have h1s : (1 : ℝ) + Real.exp s ≠ 0 := by positivity
    field_simp [hs, h1s]
  have hc_ne : -(Complex.I * (s : ℂ) * (Real.pi : ℂ) / 2) ≠ 0 := by
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hsC) hpi)
      (by norm_num))
  apply mul_left_cancel₀ hc_ne
  rw [hsum_eq, hcot_val, hfilter]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have h1s : (1 : ℂ) + (Real.exp s : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  push_cast
  field_simp [hsC, h1s]

private theorem filter_shift (x y : ℝ) :
    Hubbard.Ward.Spectral.filter x y = Hubbard.Ward.Spectral.filter 0 (y - x) := by
  by_cases h : x = y
  · subst h
    simp only [Hubbard.Ward.Spectral.filter, Hubbard.Ward.Spectral.quotientExp,
      ite_true, sub_self, Real.exp_zero]
    field_simp [(Real.exp_pos x).ne']
  · have hsub : (0 : ℝ) ≠ y - x := fun h0 => h (by linarith)
    simp only [Hubbard.Ward.Spectral.filter, Hubbard.Ward.Spectral.quotientExp,
      ite_eq_right h, ite_eq_right hsub, Real.exp_zero, sub_zero]
    have hx : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    have hxy : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hden1 : Real.exp x + Real.exp y ≠ 0 := by positivity
    have hden2 : 1 + Real.exp (y - x) ≠ 0 := by positivity
    rw [Real.exp_sub]
    field_simp [hx, hxy, hden1, hden2]

private theorem tendsto_filter_zero :
    Tendsto (fun s : ℝ => (Hubbard.Ward.Spectral.filter 0 s : ℂ)) (𝓝[≠] 0)
      (𝓝 (Hubbard.Ward.Spectral.filter 0 0 : ℂ)) := by
  have hreal : Tendsto (fun s : ℝ => Hubbard.Ward.Spectral.filter 0 s) (𝓝[≠] 0) (𝓝 1) := by
    have hexp : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
    have hslope : Tendsto (fun s : ℝ => (Real.exp s - 1) / s) (𝓝[≠] 0) (𝓝 1) := by
      have h0 := hasDerivAt_iff_tendsto_slope_zero.mp hexp
      refine h0.congr fun s => ?_
      simp [smul_eq_mul, div_eq_inv_mul]
    have hden : Tendsto (fun s : ℝ => 1 + Real.exp s) (𝓝[≠] 0) (𝓝 2) := by
      have hc : ContinuousAt (fun s : ℝ => 1 + Real.exp s) 0 := by fun_prop
      have h1 : (1 : ℝ) + Real.exp 0 = 2 := by norm_num
      rw [← h1]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hcomb := (hslope.const_mul 2).div hden (by norm_num)
    rw [mul_one, div_self (by norm_num : (2 : ℝ) ≠ 0)] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : (0 : ℝ) ≠ s := Ne.symm hs
    simp only [Hubbard.Ward.Spectral.filter, Hubbard.Ward.Spectral.quotientExp,
      ite_eq_right hne, Real.exp_zero, sub_zero, Pi.div_apply]
  have h0 : Hubbard.Ward.Spectral.filter 0 0 = 1 := by
    simp only [Hubbard.Ward.Spectral.filter, Hubbard.Ward.Spectral.quotientExp,
      ite_true, Real.exp_zero]
    norm_num
  rw [h0]
  exact (Complex.continuous_ofReal.tendsto 1).comp hreal

/-- Exact Fourier transform identity of the real-time QBP filter kernel for ALL `x, y : ℝ`. -/
theorem integral_qbpKernel_cexp_eq_filter (x y : ℝ) :
    ∫ t : ℝ, (qbpKernel t : ℂ) * Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) * (t : ℂ)) =
      (Hubbard.Ward.Spectral.filter x y : ℂ) := by
  suffices h0 : ∀ s : ℝ,
      ∫ t : ℝ, (qbpKernel t : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (t : ℂ)) =
        (Hubbard.Ward.Spectral.filter 0 s : ℂ) by
    rw [Hubbard.Ward.Spectral.filter_symm x y, filter_shift y x]
    exact h0 (x - y)
  intro s
  by_cases hs : s = 0
  · subst hs
    have hcont : Continuous (fun r : ℝ =>
        ∫ t : ℝ, (qbpKernel t : ℂ) * Complex.exp (Complex.I * (r : ℂ) * (t : ℂ))) := by
      refine continuous_of_dominated (bound := qbpKernel) ?_ ?_ qbpKernel_integrable ?_
      · intro r
        refine ((Complex.continuous_ofReal.measurable.comp qbpKernel_measurable).mul ?_).aestronglyMeasurable
        fun_prop
      · intro r
        filter_upwards with t
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (qbpKernel_nonneg t),
          show Complex.I * (r : ℂ) * (t : ℂ) = ((r * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      · filter_upwards with t
        fun_prop
    have hlim1 : Tendsto (fun r : ℝ =>
        ∫ t : ℝ, (qbpKernel t : ℂ) * Complex.exp (Complex.I * (r : ℂ) * (t : ℂ)))
        (𝓝[≠] 0) (𝓝 (∫ t : ℝ, (qbpKernel t : ℂ) * Complex.exp (Complex.I * (0 : ℂ) * (t : ℂ)))) :=
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (fun r : ℝ =>
        ∫ t : ℝ, (qbpKernel t : ℂ) * Complex.exp (Complex.I * (r : ℂ) * (t : ℂ)))
        (𝓝[≠] 0) (𝓝 (Hubbard.Ward.Spectral.filter 0 0 : ℂ)) := by
      refine tendsto_filter_zero.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [integral_qbpKernel_cexp_eq_tsum r, tsum_odd_pi_sq_ne_zero hr]
    exact tendsto_nhds_unique hlim1 hlim2
  · rw [integral_qbpKernel_cexp_eq_tsum s, tsum_odd_pi_sq_ne_zero hs]

end FourierIdentity

section OperatorQBP

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Real-time QBP integral operator `Φ_K(B) = ∫ f(t) τ_t^K(B) dt`. -/
def qbpInt (K B : Op ι) : Op ι :=
  ∫ t : ℝ, (qbpKernel t : ℂ) • heis K t B

theorem qbpInt_integrable {K : Op ι} (hK : K.IsHermitian) (B : Op ι) :
    Integrable (fun t : ℝ => (qbpKernel t : ℂ) • heis K t B) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (qbpKernel t : ℂ) • heis K t B) volume :=
    ((Complex.continuous_ofReal.measurable.comp qbpKernel_measurable).aestronglyMeasurable).smul
      (heis_continuous K B).aestronglyMeasurable
  refine (qbpKernel_integrable.mul_const ‖B‖).mono' hmeas ?_
  filter_upwards with t
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (qbpKernel_nonneg t), heis_norm hK]

theorem qbpInt_diag (k : ι → ℝ) (B : Op ι) :
    qbpInt (Hubbard.Ward.Spectral.diag k) B = Hubbard.Ward.Spectral.dress k B := by
  ext i j
  let evalIJ : Op ι →L[ℂ] ℂ :=
    ({ toFun := fun M : Op ι => M i j
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Op ι →ₗ[ℂ] ℂ).toContinuousLinearMap
  have hdiag_herm : (Hubbard.Ward.Spectral.diag k).IsHermitian := by
    ext a b
    by_cases h : a = b
    · subst h; simp [Hubbard.Ward.Spectral.diag, Matrix.conjTranspose_apply]
    · simp [Hubbard.Ward.Spectral.diag, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hcomm := evalIJ.integral_comp_comm (qbpInt_integrable hdiag_herm B)
  change evalIJ (qbpInt (Hubbard.Ward.Spectral.diag k) B) =
    (Hubbard.Ward.Spectral.filter (k i) (k j) : ℂ) * B i j
  rw [qbpInt, ← hcomm]
  have hentry : ∀ t : ℝ, evalIJ ((qbpKernel t : ℂ) • heis (Hubbard.Ward.Spectral.diag k) t B) =
      ((qbpKernel t : ℂ) * Complex.exp (Complex.I * ((k i - k j : ℝ) : ℂ) * (t : ℂ))) * B i j := by
    intro t
    change (qbpKernel t : ℂ) * (heis (Hubbard.Ward.Spectral.diag k) t B i j) = _
    have h1 : t • (Complex.I • Hubbard.Ward.Spectral.diag k) =
        Matrix.diagonal (fun a => Complex.I * (k a : ℂ) * (t : ℂ)) := by
      ext a b
      by_cases h : a = b
      · subst h
        simp [Hubbard.Ward.Spectral.diag, Complex.real_smul]
        ring
      · simp [Hubbard.Ward.Spectral.diag, h]
    have h2 : -(t • (Complex.I • Hubbard.Ward.Spectral.diag k)) =
        Matrix.diagonal (fun a => -(Complex.I * (k a : ℂ) * (t : ℂ))) := by
      rw [h1]
      ext a b
      by_cases h : a = b <;> simp [h]
    have hexp1 : exp (t • (Complex.I • Hubbard.Ward.Spectral.diag k)) =
        Matrix.diagonal (fun a => Complex.exp (Complex.I * (k a : ℂ) * (t : ℂ))) := by
      let +nondep : NormedAlgebra ℚ (Op ι) := NormedAlgebra.restrictScalars ℚ ℝ (Op ι)
      rw [h1, Matrix.exp_diagonal]
      ext a b
      by_cases h : a = b <;> simp [Pi.exp_def, ← Complex.exp_eq_exp_ℂ, h]
    have hexp2 : exp (-(t • (Complex.I • Hubbard.Ward.Spectral.diag k))) =
        Matrix.diagonal (fun a => Complex.exp (-(Complex.I * (k a : ℂ) * (t : ℂ)))) := by
      let +nondep : NormedAlgebra ℚ (Op ι) := NormedAlgebra.restrictScalars ℚ ℝ (Op ι)
      rw [h2, Matrix.exp_diagonal]
      ext a b
      by_cases h : a = b <;> simp [Pi.exp_def, ← Complex.exp_eq_exp_ℂ, h]
    rw [heis, hexp1, hexp2, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hcexp : Complex.exp (Complex.I * (k i : ℂ) * (t : ℂ)) *
        Complex.exp (-(Complex.I * (k j : ℂ) * (t : ℂ))) =
        Complex.exp (Complex.I * ((k i - k j : ℝ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    calc (qbpKernel t : ℂ) * (Complex.exp (Complex.I * (k i : ℂ) * (t : ℂ)) * B i j *
            Complex.exp (-(Complex.I * (k j : ℂ) * (t : ℂ))))
        = (qbpKernel t : ℂ) * (Complex.exp (Complex.I * (k i : ℂ) * (t : ℂ)) *
            Complex.exp (-(Complex.I * (k j : ℂ) * (t : ℂ)))) * B i j := by ring
      _ = (qbpKernel t : ℂ) * Complex.exp (Complex.I * ((k i - k j : ℝ) : ℂ) * (t : ℂ)) * B i j := by
          rw [hcexp]
  simp_rw [hentry]
  rw [integral_mul_const, integral_qbpKernel_cexp_eq_filter]

/-- Exact Sylvester equation for the real-time QBP integral on ANY Hermitian matrix `K`. -/
theorem qbpInt_syl {K : Op ι} (hK : K.IsHermitian) (B : Op ι) :
    J (qbpInt K B) (exp K) = (2 : ℕ) • fderiv ℝ exp K B := by
  let +nondep : NormedAlgebra ℚ (Op ι) := NormedAlgebra.restrictScalars ℚ ℝ (Op ι)
  let e := Unitary.conjStarAlgAut ℂ (Op ι) hK.eigenvectorUnitary
  let eL : Op ι →L[ℂ] Op ι := e.toAlgEquiv.toLinearEquiv.toLinearMap.toContinuousLinearMap
  let eSymmL : Op ι →L[ℂ] Op ι := e.symm.toAlgEquiv.toLinearEquiv.toLinearMap.toContinuousLinearMap
  let k : ι → ℝ := hK.eigenvalues
  have hdiag : K = e (Hubbard.Ward.Spectral.diag k) := hK.spectral_theorem
  have hdiag_herm : (Hubbard.Ward.Spectral.diag k).IsHermitian := by
    ext a b
    by_cases h : a = b
    · subst h; simp [Hubbard.Ward.Spectral.diag, Matrix.conjTranspose_apply]
    · simp [Hubbard.Ward.Spectral.diag, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hheis_e : ∀ t : ℝ,
      heis K t B = e (heis (Hubbard.Ward.Spectral.diag k) t (e.symm B)) := by
    intro t
    have hsm : ∀ X : Op ι, t • (Complex.I • X) = ((t : ℂ) * Complex.I) • X := fun X => by
      rw [mul_smul, Complex.coe_smul]
    unfold heis
    rw [hdiag, hsm, hsm, map_mul, map_mul, map_exp e eL.continuous, map_exp e eL.continuous]
    simp only [map_neg, map_smul, e.apply_symm_apply]
  have hqbp_e : qbpInt K B = e (Hubbard.Ward.Spectral.dress k (e.symm B)) := by
    rw [← qbpInt_diag k (e.symm B)]
    unfold qbpInt
    have := eL.integral_comp_comm (qbpInt_integrable hdiag_herm (e.symm B))
    change _ = eL _
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    change (qbpKernel t : ℂ) • heis K t B = e ((qbpKernel t : ℂ) • heis _ t (e.symm B))
    rw [map_smul, hheis_e t]
  have hfderiv_e : fderiv ℝ exp K B =
      e (fderiv ℝ exp (Hubbard.Ward.Spectral.diag k) (e.symm B)) := by
    let eR : Op ι →L[ℝ] Op ι := eL.restrictScalars ℝ
    let eSymmR : Op ι →L[ℝ] Op ι := eSymmL.restrictScalars ℝ
    have hcomp : (fun X : Op ι => exp X) = fun X => eR (exp (eSymmR X)) := by
      funext X
      change exp X = e (exp (e.symm X))
      rw [map_exp e eL.continuous, e.apply_symm_apply]
    have hd1 : HasFDerivAt (fun X : Op ι => eR (exp (eSymmR X)))
        (eR.comp ((fderiv ℝ exp (eSymmR K)).comp eSymmR)) K := by
      exact eR.hasFDerivAt.comp K ((Hubbard.Ward.Spectral.exp_differentiable _).comp K eSymmR.hasFDerivAt)
    rw [← hcomp] at hd1
    have hEq := hd1.fderiv
    have hKsymm : eSymmR K = Hubbard.Ward.Spectral.diag k := by
      change e.symm K = Hubbard.Ward.Spectral.diag k
      rw [hdiag, e.symm_apply_apply]
    rw [hEq, hKsymm]
    rfl
  rw [hqbp_e, hfderiv_e, hdiag, ← map_exp e eL.continuous, ← map_nsmul]
  have hJ : J (e (Hubbard.Ward.Spectral.dress k (e.symm B)))
      (e (exp (Hubbard.Ward.Spectral.diag k))) =
      e (J (Hubbard.Ward.Spectral.dress k (e.symm B))
        (exp (Hubbard.Ward.Spectral.diag k))) := by
    simp [J, map_add, map_mul]
  rw [hJ, Hubbard.Ward.Spectral.qbp]

/-- Exact identity connecting the Sylvester QBP field `TraceJet.phi` to the real-time
QBP integral `qbpInt` for ANY smooth family of Hermitian matrices. -/
theorem phi_eq_qbpInt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {H : X → Op ι} (hd : ContDiff ℝ ∞ H) (hH : ∀ x, (H x).IsHermitian)
    (u x : X) :
    Hubbard.Ward.TraceJet.phi H u x = qbpInt (H x) (Hubbard.Ward.TraceJet.δ u H x) := by
  apply (Hubbard.Ward.TraceJet.syl_inv (hH x)).injective
  have ha : Hubbard.Ward.TraceJet.δ u (Hubbard.Ward.TraceJet.rho H) x =
      fderiv ℝ exp (H x) (Hubbard.Ward.TraceJet.δ u H x) := by
    rw [Hubbard.Ward.TraceJet.δ, Hubbard.Ward.TraceJet.rho,
      ((Hubbard.Ward.Spectral.exp_differentiable (H x)).comp x
        (hd.differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl
  change Hubbard.Ward.TraceJet.syl (Hubbard.Ward.TraceJet.rho H x) _ =
    Hubbard.Ward.TraceJet.syl (Hubbard.Ward.TraceJet.rho H x) _
  rw [Hubbard.Ward.TraceJet.syl_apply, Hubbard.Ward.TraceJet.syl_apply,
    ← Hubbard.Ward.TraceJet.law hH u x, ha, Hubbard.Ward.TraceJet.rho,
    Function.comp_apply, ← two_smul ℕ, qbpInt_syl (hH x)]

/-- Membership in any finite-dimensional complex subalgebra is preserved by Bochner integration. -/
theorem integral_mem_subalgebra (S : Subalgebra ℂ (Op ι)) {f : ℝ → Op ι}
    (hf_int : Integrable f) (hf_mem : ∀ t, f t ∈ S) : (∫ t : ℝ, f t) ∈ S := by
  let b := Module.finBasis ℂ (Op ι ⧸ S.toSubmodule)
  let π : Op ι →L[ℂ] (Fin (Module.finrank ℂ (Op ι ⧸ S.toSubmodule)) → ℂ) :=
    (b.equivFun.toLinearMap.comp S.toSubmodule.mkQ).toContinuousLinearMap
  have hπ_zero : ∀ x : Op ι, x ∈ S → π x = 0 := fun x hx => by
    change b.equivFun (S.toSubmodule.mkQ x) = 0
    have hq : S.toSubmodule.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero S.toSubmodule).mpr hx
    rw [hq, map_zero]
  have hzero : π (∫ t : ℝ, f t) = 0 := by
    rw [← π.integral_comp_comm hf_int]
    simp [hπ_zero _ (hf_mem _)]
  have hq0 : S.toSubmodule.mkQ (∫ t : ℝ, f t) = 0 :=
    b.equivFun.injective (by simpa [π] using hzero)
  exact (Submodule.Quotient.mk_eq_zero S.toSubmodule).mp hq0

theorem qbpInt_mem_subalgebra (S : Subalgebra ℂ (Op ι)) {K B : Op ι}
    (hKherm : K.IsHermitian) (hK : K ∈ S) (hB : B ∈ S) :
    qbpInt K B ∈ S :=
  integral_mem_subalgebra S (qbpInt_integrable hKherm B) fun t =>
    S.smul_mem (heis_mem_subalgebra S hK hB t) _

theorem qbpInt_isHermitian {K B : Op ι} (hK : K.IsHermitian) (hB : B.IsHermitian) :
    (qbpInt K B).IsHermitian := by
  let adjL : Op ι →L[ℝ] Op ι :=
    ({ toFun := fun M : Op ι => star M
       map_add' := fun _ _ => star_add _ _
       map_smul' := fun r M => by simp } : Op ι →ₗ[ℝ] Op ι).toContinuousLinearMap
  have hcomm := adjL.integral_comp_comm (qbpInt_integrable hK B)
  change adjL (qbpInt K B) = qbpInt K B
  unfold qbpInt
  rw [← hcomm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  change star ((qbpKernel t : ℂ) • heis K t B) = (qbpKernel t : ℂ) • heis K t B
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, heis_star hK,
    Matrix.star_eq_conjTranspose, hB.eq]

theorem qbpInt_norm_le {K : Op ι} (hK : K.IsHermitian) (B : Op ι) :
    ‖qbpInt K B‖ ≤ ‖B‖ * ∫ t : ℝ, qbpKernel t := by
  calc ‖qbpInt K B‖
      ≤ ∫ t : ℝ, ‖(qbpKernel t : ℂ) • heis K t B‖ := norm_integral_le_integral_norm _
    _ = ∫ t : ℝ, qbpKernel t * ‖B‖ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (qbpKernel_nonneg t), heis_norm hK]
    _ = ‖B‖ * ∫ t : ℝ, qbpKernel t := by rw [integral_mul_const, mul_comm]

theorem integral_qbpKernel_eq_one : ∫ t : ℝ, qbpKernel t = 1 := by
  have h := integral_qbpKernel_cexp_eq_filter 0 0
  simp only [sub_self, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    Hubbard.Ward.Spectral.filter, Hubbard.Ward.Spectral.quotientExp, ite_true, Real.exp_zero] at h
  have hreal : ∫ t : ℝ, (qbpKernel t : ℂ) = ((∫ t : ℝ, qbpKernel t : ℝ) : ℂ) :=
    integral_ofReal
  rw [hreal] at h
  have h1 : (2 * 1 / (1 + 1) : ℝ) = 1 := by norm_num
  have h2 := Complex.ofReal_injective h
  linarith

end OperatorQBP

section QBPTruncation

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
variable {G : MetricGraph V} {LA : LocalAlgebra V ι}

/-- Volume-independent constant for 0th-order QBP restricted-ball truncation. -/
def qbpTruncConst (R K d : ℕ) (J C_vol μ : ℝ) (S_card : ℕ) : ℝ :=
  LocalHam.truncConst R K d J C_vol μ S_card + 2 * qbpExpMoment

/-- Volume-independent exponential decay rate for 0th-order QBP truncation (positive for ALL `β`). -/
def qbpDecayRate (R K : ℕ) (J μ : ℝ) : ℝ :=
  min (μ / 4) ((Real.pi / 2) * (μ / (4 * (LocalHam.lrVel R K J μ + 1))))

theorem qbpDecayRate_pos {R K : ℕ} {J μ : ℝ} (hJ : 0 ≤ J) (hμ : 0 < μ) :
    0 < qbpDecayRate R K J μ := by
  unfold qbpDecayRate
  have hv : 0 < LocalHam.lrVel R K J μ + 1 := by linarith [LocalHam.lrVel_nonneg (R := R) (K := K) (μ := μ) hJ]
  have hpi := Real.pi_pos
  exact lt_min (by positivity) (by positivity)

/-- Genuinely volume-independent 0th-order QBP restricted-ball truncation bound.
Valid for arbitrarily large `β` (no assumption `π > v_β`). -/
theorem qbpInt_truncation {L : LocalHam LA} {R K d : ℕ} {J C_vol μ : ℝ}
    (hb : L.UniformBound G R K J) (hpg : G.PolyGrowth C_vol d) (hμ : 0 < μ)
    {X S : Finset V} (hX : X.Nonempty) (hXS : X ⊆ S) (r : ℕ)
    {A : Op ι} (hA : A ∈ LA.alg X) :
    ‖qbpInt L.HFull A - qbpInt (L.HRegion (G.ballSet S r)) A‖ ≤
      qbpTruncConst R K d J C_vol μ S.card * ‖A‖ *
        Real.exp (-qbpDecayRate R K J μ * (r : ℝ)) := by
  let U := G.ballSet S r
  let H := L.HFull
  let HU := L.HRegion U
  let v := LocalHam.lrVel R K J μ
  have hv_pos : 0 < v + 1 := by linarith [LocalHam.lrVel_nonneg (R := R) (K := K) (μ := μ) hb.posJ]
  let T : ℝ := (μ / (4 * (v + 1))) * (r : ℝ)
  have hT_nonneg : 0 ≤ T := by positivity
  let diff : ℝ → Op ι := fun t => (qbpKernel t : ℂ) • (heis H t A - heis HU t A)
  have hdiff_int : Integrable diff := by
    have h1 := qbpInt_integrable L.HFull_herm A
    have h2 := qbpInt_integrable (L.HRegion_herm U) A
    refine (h1.sub h2).congr (Filter.Eventually.of_forall fun t => ?_)
    change (qbpKernel t : ℂ) • heis H t A - (qbpKernel t : ℂ) • heis HU t A = diff t
    exact (smul_sub (qbpKernel t : ℂ) (heis H t A) (heis HU t A)).symm
  have hsub_eq : qbpInt H A - qbpInt HU A = ∫ t : ℝ, diff t := by
    unfold qbpInt
    rw [← integral_sub (qbpInt_integrable L.HFull_herm A) (qbpInt_integrable (L.HRegion_herm U) A)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    exact (smul_sub (qbpKernel t : ℂ) (heis H t A) (heis HU t A)).symm
  rw [hsub_eq]
  have hnorm_le : ‖∫ t : ℝ, diff t‖ ≤ ∫ t : ℝ, ‖diff t‖ := norm_integral_le_integral_norm _
  let S_in : Set ℝ := {t : ℝ | |t| < T}
  let S_out : Set ℝ := {t : ℝ | T ≤ |t|}
  have hmeas_out : MeasurableSet S_out := (isClosed_le continuous_const continuous_abs).measurableSet
  have hdisj : Disjoint S_in S_out := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    exact not_le_of_gt (Set.mem_ofPred.mp ht1) (Set.mem_ofPred.mp ht2)
  have hunion : S_in ∪ S_out = Set.univ := by
    ext t; simp [S_in, S_out, lt_or_ge]
  have hsplit : ∫ t : ℝ, ‖diff t‖ =
      (∫ t in S_in, ‖diff t‖) + ∫ t in S_out, ‖diff t‖ := by
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union hdisj hmeas_out hdiff_int.norm.integrableOn hdiff_int.norm.integrableOn]
  have h_in : ∫ t in S_in, ‖diff t‖ ≤
      LocalHam.truncConst R K d J C_vol μ S.card * ‖A‖ * Real.exp (-(μ / 4) * (r : ℝ)) := by
    have hpt : ∀ t ∈ S_in, ‖diff t‖ ≤
        qbpKernel t * (LocalHam.truncConst R K d J C_vol μ S.card * ‖A‖ *
          Real.exp (-(μ / 4) * (r : ℝ))) := by
      intro t ht
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (qbpKernel_nonneg t)]
      refine mul_le_mul_of_nonneg_left ?_ (qbpKernel_nonneg t)
      have hlr := LocalHam.ball_truncation hb hpg hμ hX hXS r hA t
      refine hlr.trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (mul_nonneg (LocalHam.truncConst_nonneg hb.posJ hpg.posC hμ) (norm_nonneg A))
      have hlt : |t| < T := ht
      have hmul : (v + 1) * |t| ≤ (μ / 4) * (r : ℝ) := by
        have h1 : (v + 1) * |t| ≤ (v + 1) * T :=
          mul_le_mul_of_nonneg_left hlt.le hv_pos.le
        have h2 : (v + 1) * T = (μ / 4) * (r : ℝ) := by
          unfold T
          field_simp [hv_pos.ne']
        linarith
      linarith
    have h1 : ∫ t in S_in, ‖diff t‖ ≤
        ∫ t in S_in, qbpKernel t * (LocalHam.truncConst R K d J C_vol μ S.card * ‖A‖ *
          Real.exp (-(μ / 4) * (r : ℝ))) :=
      setIntegral_mono_on hdiff_int.norm.integrableOn
        (qbpKernel_integrable.mul_const _).integrableOn
        (isOpen_lt continuous_abs continuous_const).measurableSet hpt
    refine h1.trans ?_
    rw [integral_mul_const]
    have hle1 : ∫ t in S_in, qbpKernel t ≤ 1 := by
      rw [← integral_qbpKernel_eq_one]
      exact setIntegral_le_integral qbpKernel_integrable (Filter.Eventually.of_forall qbpKernel_nonneg)
    have hCnn : 0 ≤ LocalHam.truncConst R K d J C_vol μ S.card * ‖A‖ *
        Real.exp (-(μ / 4) * (r : ℝ)) :=
      mul_nonneg (mul_nonneg (LocalHam.truncConst_nonneg hb.posJ hpg.posC hμ) (norm_nonneg A))
        (Real.exp_pos _).le
    calc (∫ t in S_in, qbpKernel t) *
          (LocalHam.truncConst R K d J C_vol μ S.card * ‖A‖ * Real.exp (-(μ / 4) * (r : ℝ)))
        ≤ 1 * (LocalHam.truncConst R K d J C_vol μ S.card * ‖A‖ * Real.exp (-(μ / 4) * (r : ℝ))) :=
          mul_le_mul_of_nonneg_right hle1 hCnn
      _ = LocalHam.truncConst R K d J C_vol μ S.card * ‖A‖ * Real.exp (-(μ / 4) * (r : ℝ)) :=
          one_mul _
  have h_out : ∫ t in S_out, ‖diff t‖ ≤
      2 * qbpExpMoment * ‖A‖ * Real.exp (-(Real.pi / 2) * T) := by
    have hpt : ∀ t ∈ S_out, ‖diff t‖ ≤ qbpKernel t * (2 * ‖A‖) := by
      intro t _
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (qbpKernel_nonneg t)]
      refine mul_le_mul_of_nonneg_left ?_ (qbpKernel_nonneg t)
      calc ‖heis H t A - heis HU t A‖
          ≤ ‖heis H t A‖ + ‖heis HU t A‖ := norm_sub_le _ _
        _ = ‖A‖ + ‖A‖ := by rw [heis_norm L.HFull_herm, heis_norm (L.HRegion_herm U)]
        _ = 2 * ‖A‖ := by ring
    have h1 : ∫ t in S_out, ‖diff t‖ ≤ ∫ t in S_out, qbpKernel t * (2 * ‖A‖) :=
      setIntegral_mono_on hdiff_int.norm.integrableOn
        (qbpKernel_integrable.mul_const _).integrableOn hmeas_out hpt
    refine h1.trans ?_
    rw [integral_mul_const]
    have htail := qbpKernel_tail_le hT_nonneg
    calc (∫ t in S_out, qbpKernel t) * (2 * ‖A‖)
        ≤ (qbpExpMoment * Real.exp (-(Real.pi / 2) * T)) * (2 * ‖A‖) :=
          mul_le_mul_of_nonneg_right htail (by positivity)
      _ = 2 * qbpExpMoment * ‖A‖ * Real.exp (-(Real.pi / 2) * T) := by ring
  have hexp1 : Real.exp (-(μ / 4) * (r : ℝ)) ≤ Real.exp (-qbpDecayRate R K J μ * (r : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have : qbpDecayRate R K J μ ≤ μ / 4 := min_le_left _ _
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  have hexp2 : Real.exp (-(Real.pi / 2) * T) ≤ Real.exp (-qbpDecayRate R K J μ * (r : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have : qbpDecayRate R K J μ ≤ (Real.pi / 2) * (μ / (4 * (v + 1))) := min_le_right _ _
    unfold T
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  calc ‖∫ t : ℝ, diff t‖
      ≤ (∫ t in S_in, ‖diff t‖) + ∫ t in S_out, ‖diff t‖ := by rw [← hsplit]; exact hnorm_le
    _ ≤ LocalHam.truncConst R K d J C_vol μ S.card * ‖A‖ * Real.exp (-(μ / 4) * (r : ℝ)) +
          2 * qbpExpMoment * ‖A‖ * Real.exp (-(Real.pi / 2) * T) := add_le_add h_in h_out
    _ ≤ LocalHam.truncConst R K d J C_vol μ S.card * ‖A‖ *
          Real.exp (-qbpDecayRate R K J μ * (r : ℝ)) +
          2 * qbpExpMoment * ‖A‖ * Real.exp (-qbpDecayRate R K J μ * (r : ℝ)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hexp1 (mul_nonneg (LocalHam.truncConst_nonneg hb.posJ hpg.posC hμ) (norm_nonneg A)))
          (mul_le_mul_of_nonneg_left hexp2 (mul_nonneg (mul_nonneg (by norm_num) qbpExpMoment_nonneg) (norm_nonneg A)))
    _ = qbpTruncConst R K d J C_vol μ S.card * ‖A‖ *
          Real.exp (-qbpDecayRate R K J μ * (r : ℝ)) := by
        unfold qbpTruncConst; ring

end QBPTruncation

#print axioms integral_qbpKernel_cexp_eq_filter
#print axioms phi_eq_qbpInt
#print axioms qbpInt_truncation

end Hubbard.Ward.Locality
