module
public import NoGo.Compressibility

@[expose] public section
noncomputable section
namespace Hubbard.Ward.Compressibility
open Matrix Finset Hubbard.Ward.Spectral
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {M : Type} [Fintype M]

theorem balanceSum_charge (k : ι → ℝ) (a : M → Op ι) (N : Op ι) (q : ℂ)
    (hN : Commute N (halfWeight k))
    (hA : ∀ m, N * filt k (a m) = filt k (a m) * N + q • filt k (a m))
    (hD : ∀ m, N * filt k (star (a m)) = filt k (star (a m)) * N - q • filt k (star (a m))) :
    state k (balanceSum k a * N) = -q * ∑ m, state k (star (filt k (a m)) * filt k (a m)) := by
  rw [balanceSum,Finset.sum_mul,map_sum,Finset.mul_sum]
  exact sum_congr rfl fun m _ => balance_charge k (a m) N q hN (hA m) (hD m)

/-- The positive KMS form controls the ordinary variance of the sum of the
balanced probes. This estimate is linear in the summed commutator norms,
with no factor proportional to the square of the number of probes. -/
theorem balanceSum_variance_bound [Nonempty ι] (k : ι → ℝ) (a : M → Op ι) :
    ‖state k (balanceSum k a * balanceSum k a)‖ ≤
      ∑ m,
        (‖filt k (star (a m))‖ *
          ‖balanceSum k a * filt k (star (a m)) - filt k (star (a m)) * balanceSum k a‖ +
        ‖filt k (a m)‖ *
          ‖balanceSum k a * filt k (a m) - filt k (a m) * balanceSum k a‖) := by
  let B := balanceSum k a
  have hB : star B = B := balanceSum_star k a
  have hpos : 0 ≤ state k (B*B) := by
    simpa only [hB] using (state k).map_nonneg (star_mul_self_nonneg B)
  have hk := kms_nonneg k B hB
  calc
    ‖state k (B*B)‖ ≤ ‖kms k B B + state k (B*B)‖ :=
      CStarAlgebra.norm_le_norm_of_le_of_nonneg (le_add_of_nonneg_left hk) hpos
    _ = ‖∑ m, state k (star (filt k (star (a m))) *
          (B * filt k (star (a m)) - filt k (star (a m)) * B) -
        star (filt k (a m)) * (B * filt k (a m) - filt k (a m) * B))‖ := by
          rw [balanceSum_identity]
    _ ≤ _ := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro m _
      apply (Thermal.contract (state k) (state_one k) _).trans
      apply (norm_sub_le _ _).trans
      simpa only [norm_star] using add_le_add
        (norm_mul_le (star (filt k (star (a m))))
          (B * filt k (star (a m)) - filt k (star (a m)) * B))
        (norm_mul_le (star (filt k (a m)))
          (B * filt k (a m) - filt k (a m) * B))

/-- Cauchy–Schwarz converts the extensive nonzero charge covariance into a
lower variance bound once the commutator row-sum has been supplied by LR. -/
theorem balanceSum_charge_CS [Nonempty ι] (k : ι → ℝ) (a : M → Op ι)
    (N : Op ι) (q m : ℂ)
    (hN : Commute N (halfWeight k))
    (hA : ∀ m, N * filt k (a m) = filt k (a m) * N + q • filt k (a m))
    (hD : ∀ m, N * filt k (star (a m)) = filt k (star (a m)) * N - q • filt k (star (a m))) :
    ‖q * ∑ m, state k (star (filt k (a m)) * filt k (a m))‖ ≤
      Real.sqrt ‖state k (balanceSum k a * balanceSum k a)‖ *
        Thermal.rnorm (state k) (N-m • 1) := by
  have h := balanceSum_charge k a N q hN hA hD
  have hz := balanceSum_state_zero k a
  have hc : state k (balanceSum k a * (N-m • 1)) =
      -q * ∑ m, state k (star (filt k (a m)) * filt k (a m)) := by
    rw [mul_sub,mul_smul_comm,mul_one,map_sub,map_smul,h,hz,smul_zero,sub_zero]
  have hcs := Thermal.CS (state k) (balanceSum k a) (N-m • 1)
  rw [hc,neg_mul,norm_neg,Thermal.lnorm,balanceSum_star] at hcs
  exact hcs

#print axioms partner_mul_half
#print axioms kms_nonneg
#print axioms balanceSum_variance_bound
#print axioms balanceSum_charge_CS

end Hubbard.Ward.Compressibility

