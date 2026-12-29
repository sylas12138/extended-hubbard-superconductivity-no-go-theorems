module
public import NoGo.PairExclude

@[expose] public section
noncomputable section
namespace Hubbard.GraphPair.Singlet
open Matrix Finset Reflect Reflect.SpinBound Reflect.Extended Cost Rotation SpinBasis
open scoped ComplexOrder
variable {Δ R : ℕ} {t₀ u₀ b₀ w₀ : ℝ} {L : Graph Δ}
variable {x z : State L} {m M : ℕ} {f : Family L}

variable {v : State L}

/-- Yang pair seen in the spin singlet sector. Both endpoint labels run over
the full lattice, including i = j. -/
def weight (x v : State L) (i j : Site L) := overlap v (singletBond i j x)

def orbit (x v : State L) : Family L := fun i j => star (weight x v i j)

lemma bond_sym (i j : Site L) : singletBond j i = singletBond i j := by
  unfold singletBond
  rw [swap_ann_ann (i,1) (j,0),swap_ann_ann (i,0) (j,1),neg_sub_neg]

lemma sym_orbit (x v : State L) : Sym (orbit x v) := by
  intro i j
  simp only [orbit,weight,bond_sym i j]

lemma weight_eq (x v : State L) (i j : Site L) :
    weight x v i j = (amplitude x v 0 1 i j - amplitude x v 1 0 i j) / 2 := by
  simp only [weight,singletBond,LinearMap.smul_apply,LinearMap.sub_apply,mul_apply_eq_comp,
    ov_smul, ov_sub,amplitude]
  ring

lemma balanced_orbit (hx : dotR x x ≤ 1) (hv : dotR v v ≤ 1) : Balanced (orbit x v) := by
  have hr (i : Site L) : ∑ j, ‖orbit x v i j‖ ^ 2 ≤ 1 := by
    simp only [orbit,norm_star,weight_eq]
    have hb (a b : ℂ) : ‖(a-b)/2‖^2 ≤ (‖a‖^2+‖b‖^2)/2 := by
      rw [norm_div,Complex.norm_ofNat]
      have h := pow_le_pow_left₀ (norm_nonneg (a-b)) (norm_sub_le a b) 2
      linarith only [h,sq_nonneg (‖a‖ - ‖b‖)]
    refine (sum_le_sum fun j _ => hb (amplitude x v 0 1 i j) (amplitude x v 1 0 i j)).trans ?_
    rw [← sum_div,sum_add_distrib]
    linarith only [row hx hv 0 1 i, row hx hv 1 0 i]
  refine ⟨hr,fun j => ?_⟩
  simpa only [show ∀ i,orbit x v i j = orbit x v j i from fun i => sym_orbit x v j i] using hr j

lemma avg_weight (x v : State L) :
    dotR v (average (orbit x v) 0 1 x) =
      (L.n:ℝ)⁻¹ * (∑ i, ∑ j, ‖weight x v i j‖^2) := by
  let f := orbit x v
  have h : dotR v (average f 1 0 x) = -dotR v (average f 0 1 x) := by
    rw [avg_flip (sym_orbit x v),LinearMap.neg_apply,Measurement.neg_dot]
  calc
    _ = (dotR v (average f 0 1 x) - dotR v (average f 1 0 x))/2 := by rw [h]; unfold f; ring
    _ = _ := by
      simp only [average_dot,pairOp,mul_apply_eq_comp,packet,LinearMap.sum_apply,dotR_sum,
        ← mul_sub, mul_div_assoc, ← sum_sub_distrib,sum_div]
      congr 1
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp only [LinearMap.smul_apply,dotR,ov_smul]
      have hvw : ((star (weight x v i j)) * weight x v i j).re = ‖weight x v i j‖^2 := by
        rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      rw [← hvw]
      change ((star (weight x v i j) * amplitude x v 0 1 i j).re -
          (star (weight x v i j) * amplitude x v 1 0 i j).re) / 2 = _
      rw [← Complex.sub_re,← mul_sub,weight_eq]
      rw [← mul_div_assoc, Complex.div_ofNat_re]

end Hubbard.GraphPair.Singlet
