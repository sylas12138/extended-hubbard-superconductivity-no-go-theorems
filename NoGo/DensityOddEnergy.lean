module
public import NoGo.DensityOddLocal
@[expose] public section
noncomputable section
namespace Hubbard.Density

open Matrix Finset Hubbard.Ward Hubbard.Ward.Spectral Hubbard.Ward.Torus
open Hubbard.Ward.Locality
open scoped Matrix.Norms.L2Operator

variable {L : ℕ} [NeZero L]

/-- A strictly volume-independent local energy commutator bound for the
actual physical creation/annihilation operator. The commuting off-support
terms vanish exactly by the CAR and local even algebra, not by an
approximation or a Lieb–Robinson estimate. -/
theorem densityOdd_energy_bound (t U μ : ℝ) (d : Bool) (a : Mode L) :
    ‖(hubbardH0 L t U - μ • totalCharge L) * densityOdd d a -
      densityOdd d a * (hubbardH0 L t U - μ • totalCharge L)‖ ≤
      32 * |t| + 9 * |U| + 6 * |μ| := by
  let M := densityLocalHam (L := L) t U μ
  let B := densityOdd d a
  rw [← densityLocalHam_full]
  change ‖Cmt M.HFull B‖ ≤ _
  have hs : Cmt M.HFull B = ∑ α : M.Λ, Cmt (M.h α) B := by
    simp only [Cmt, LocalHam.HFull, LocalHam.HSub, Finset.sum_mul,
      Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hs]
  have hB : ‖B‖ ≤ 1 := densityOdd_norm_le d a
  calc
    ‖∑ α : M.Λ, Cmt (M.h α) B‖ ≤ ∑ α : M.Λ, ‖Cmt (M.h α) B‖ :=
      norm_sum_le _ _
    _ ≤ ∑ α : M.Λ, if a.1 ∈ M.supp α then 2 * ‖M.h α‖ else 0 := by
      refine Finset.sum_le_sum fun α _ => ?_
      by_cases h : a.1 ∈ M.supp α
      · rw [if_pos h]
        calc _ ≤ 2 * ‖M.h α‖ * ‖B‖ := Locality.norm_cmt_le _ _
             _ ≤ 2 * ‖M.h α‖ := by
               simpa only [mul_one] using
                 mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 2 * ‖M.h α‖)
      · rw [if_neg h]
        have hc : Commute B (M.h α) :=
          densityOdd_commute_local d a h (M.local_mem α) (M.herm α)
        rw [Locality.cmt_commute hc.symm, norm_zero]
    _ = ∑ α ∈ Finset.univ.filter (fun α : M.Λ => a.1 ∈ M.supp α),
          2 * ‖M.h α‖ := by rw [Finset.sum_filter]
    _ ≤ _ := (densityLocalHam_uniform (L := L) t U μ).site_strength a.1

#print axioms densityOdd_energy_bound
end Hubbard.Density
