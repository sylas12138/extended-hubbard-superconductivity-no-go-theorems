module
public import NoGo.CompressibilityBounds

@[expose] public section
noncomputable section
namespace Hubbard.Ward.Compressibility
open Matrix Finset Hubbard.Ward.Spectral
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {M : Type} [Fintype M]

def anti (X Y : Op ι) := X*Y+Y*X
def comm (X Y : Op ι) := X*Y-Y*X

theorem comm_prod_eq_anti (X Y Z : Op ι) :
    comm (X*Y) Z = X*anti Y Z - anti X Z*Y := by
  unfold comm anti
  noncomm_ring

theorem comm_prod_bound {X Y Z : Op ι} {P w : ℝ}
    (hX : ‖X‖ ≤ P) (hY : ‖Y‖ ≤ P)
    (hXZ : ‖anti X Z‖ ≤ w) (hYZ : ‖anti Y Z‖ ≤ w) :
    ‖comm (X*Y) Z‖ ≤ 2*P*w := by
  rw [comm_prod_eq_anti]
  calc
    _ ≤ ‖X*anti Y Z‖ + ‖anti X Z*Y‖ := norm_sub_le _ _
    _ ≤ ‖X‖*‖anti Y Z‖ + ‖anti X Z‖*‖Y‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ P*w+w*P := add_le_add
      (mul_le_mul hX hYZ (norm_nonneg _) ((norm_nonneg X).trans hX))
      (mul_le_mul hXZ hY (norm_nonneg _) ((norm_nonneg _).trans hXZ))
    _ = _ := by ring

def member (k : ι → ℝ) (a : M → Op ι) (dag : Bool) (m : M) : Op ι :=
  if dag then filt k (star (a m)) else filt k (a m)

def endpoint (k : ι → ℝ) (a : M → Op ι) (dag s : Bool) (m : M) : Op ι :=
  if s then star (member k a dag m) else member k a dag m

/-- A spatial row bound on all filtered odd operators gives a row bound on
the even balance operator by the exact graded product rule. -/
theorem balance_comm_bound (k : ι → ℝ) (a : M → Op ι) {P w : ℝ}
    (i : M) (Z : Op ι)
    (hn : ∀ d : Bool, ‖member k a d i‖ ≤ P)
    (hanti : ∀ d s : Bool, ‖anti (endpoint k a d s i) Z‖ ≤ w) :
    ‖comm (balance k (a i)) Z‖ ≤ 4*P*w := by
  have h0 : ‖comm (star (filt k (a i))*filt k (a i)) Z‖ ≤ 2*P*w :=
    comm_prod_bound (by simpa [member,norm_star] using hn false)
      (by simpa [member] using hn false)
      (by simpa [endpoint,member] using hanti false true)
      (by simpa [endpoint,member] using hanti false false)
  have h1 : ‖comm (star (filt k (star (a i)))*filt k (star (a i))) Z‖ ≤ 2*P*w :=
    comm_prod_bound (by simpa [member,norm_star] using hn true)
      (by simpa [member] using hn true)
      (by simpa [endpoint,member] using hanti true true)
      (by simpa [endpoint,member] using hanti true false)
  have hc : comm (balance k (a i)) Z =
      comm (star (filt k (a i))*filt k (a i)) Z -
      comm (star (filt k (star (a i)))*filt k (star (a i))) Z := by
    unfold comm balance; noncomm_ring
  rw [hc]
  exact (norm_sub_le _ _).trans ((add_le_add h0 h1).trans_eq (by ring))

theorem balanceSum_comm_bound (k : ι → ℝ) (a : M → Op ι)
    {P R : ℝ} (w : M → M → ℝ) (hP : 0 ≤ P)
    (hn : ∀ d i, ‖member k a d i‖ ≤ P)
    (hanti : ∀ d s e i j, ‖anti (endpoint k a d s i) (member k a e j)‖ ≤ w i j)
    (hrow : ∀ j, ∑ i, w i j ≤ R) (e : Bool) (j : M) :
    ‖comm (balanceSum k a) (member k a e j)‖ ≤ 4*P*R := by
  have he : comm (balanceSum k a) (member k a e j) =
      ∑ i, comm (balance k (a i)) (member k a e j) := by
    simp only [comm,balanceSum,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
  rw [he]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, 4*P*w i j :=
      sum_le_sum fun i _ => balance_comm_bound k a i (member k a e j)
        (fun d => hn d i) (fun d s => hanti d s e i j)
    _ = 4*P*(∑ i, w i j) := by rw [Finset.mul_sum]
    _ ≤ 4*P*R := mul_le_mul_of_nonneg_left (hrow j) (by positivity)

/-- Extensive variance bound from the volume-uniform filtered CAR row sum.
This is not a postulated variance bound: the row input concerns real-time
odd anticommutators, a microscopic estimate independent of Gibbs variance. -/
theorem balanceSum_variance_row_bound [Nonempty ι] (k : ι → ℝ) (a : M → Op ι)
    {P R : ℝ} (w : M → M → ℝ) (hP : 0 ≤ P) (hR : 0 ≤ R)
    (hn : ∀ d i, ‖member k a d i‖ ≤ P)
    (hanti : ∀ d s e i j, ‖anti (endpoint k a d s i) (member k a e j)‖ ≤ w i j)
    (hrow : ∀ j, ∑ i, w i j ≤ R) :
    ‖state k (balanceSum k a * balanceSum k a)‖ ≤
      (Fintype.card M:ℝ) * (8*P^2*R) := by
  apply (balanceSum_variance_bound k a).trans
  calc
    _ ≤ ∑ j : M, (8*P^2*R) := by
      apply sum_le_sum
      intro j _
      have h0 := balanceSum_comm_bound k a w hP hn hanti hrow false j
      have h1 := balanceSum_comm_bound k a w hP hn hanti hrow true j
      have h0' := hn false j
      have h1' := hn true j
      simp only [member, Bool.false_eq_true, ite_true, ite_false, comm] at h0 h1 h0' h1'
      calc
        _ ≤ P*(4*P*R) + P*(4*P*R) := add_le_add
          (mul_le_mul h1' h1 (norm_nonneg _) hP)
          (mul_le_mul h0' h0 (norm_nonneg _) hP)
        _ = _ := by ring
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]

#print axioms balanceSum_variance_row_bound

end Hubbard.Ward.Compressibility

