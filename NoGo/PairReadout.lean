module
public import NoGo.PairSpin

@[expose] public section
noncomputable section
namespace Hubbard.GraphPair.Singlet
open Matrix Finset Reflect Reflect.SpinBound Reflect.Extended Cost Rotation SpinBasis
open scoped ComplexOrder
variable {Δ R : ℕ} {t₀ u₀ b₀ w₀ : ℝ} {L : Graph Δ}
variable {x z : State L} {m M : ℕ} {f : Family L}

open Reflect.Measurement

def readout (f : Family L) (m : ℕ) (i : Site L) : Op L :=
  (2:ℂ)⁻¹ • (realOp f 0 1 m i + - realOp f 1 0 m i)

lemma readout_symm (f : Family L) (m : ℕ) (i : Site L) (x y : State L) :
    dotR x (readout f m i y) = dotR y (readout f m i x) := by
  simp only [readout, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.neg_apply,
    show (2:ℂ)⁻¹ = ((2:ℝ)⁻¹:ℝ) by norm_num, dotR_rmul, dotR_add, neg_dot, realOp_symm f 0 1 m i x y,
    realOp_symm f 1 0 m i x y]

lemma readout_mean (f : Family L) (m : ℕ) (i : Site L) (x : State L) :
    dotR x (readout f m i x) = sig f m i x := by
  simp only [readout, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.neg_apply,
    show (2:ℂ)⁻¹ = ((2:ℝ)⁻¹:ℝ) by norm_num, dotR_rmul, dotR_add, neg_dot, realOp_mean, sig]
  ring

lemma readout_double (hm : 0 < m) (hmL : m ≤ L.n) (b : Option Bool) (i : Site L)
    (hf : ∀ j : Fin m, ∑ k, ‖f (lineSite i j) k‖^2 ≤ 1) :
    OpBound (bracket (component b m i) (bracket (component b m i) (readout f m i))) (1/m) := by
  change OpBound (left (component b m i) (left (component b m i) (readout f m i))) _
  rw [readout, map_smul, map_add, map_neg, map_smul, map_add, map_neg]
  exact half (realOp_double hm hmL b i 0 1 hf) (minus (realOp_double hm hmL b i 1 0 hf))

lemma readout_averages (f : Family L) : Averages (readout f) := by
  intro r q hr hq i z
  have h (s t : Spin) := pair_averages f s t hr hq i z
  simp only [readout_mean, sig, ← sum_div, sum_sub_distrib, ← mul_div_assoc, mul_sub]
  simpa only [realOp_mean] using congrArg (fun x : ℝ => x / 2) (congrArg₂ (· - ·) (h 0 1) (h 1 0))

lemma sig_le (hm : 0 < m) (i : Site L)
    (hf : ∀ j : Fin m, ∑ k, ‖f (lineSite i j) k‖^2 ≤ 1)
    {z : State L} (hz : overlap z z = 1) : sig f m i z ≤ 1 := by
  have hb : OpBound (signalOp f 1 0 m i) 1 :=
    line_on (F := LinearMap.id) (T := pairOp f 1 0) hm i fun j =>
      unit ((packet_contract (hf j) 0).mul (ann_contract _))
  have h : -signal f 1 0 m i z ≤ 1 := by
    rw [signal, ← neg_dot, ← LinearMap.neg_apply]
    refine (dot_le_length _ _).trans ?_
    rw [length_one hz, one_mul]
    exact (minus hb z).trans_eq (by rw [length_one hz, mul_one])
  unfold sig
  linarith only [h,signal_le hm i 0 1 hf hz]

end Hubbard.GraphPair.Singlet
