module
public import NoGo.Range
@[expose] public section
/-! # Total excitation and measurement disturbance have inverse-length bounds

The two averages in the double commutator may be different. This covers
both F†,F in the charged trial and J,J in the weak measurement. -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended
open Finset SpinBound
variable {Δ p r R m : ℕ} {G : Graph Δ} {l u b w : ℝ}

def costH (Δ R r : ℕ) (u w : ℝ) : ℝ :=
  (ballBound Δ (r+(r+(R+1)+(R+1))):ℝ) * (2 * 1 * firstNorm Δ R r u w)

def costLocal (Δ r : ℕ) : ℝ :=
  2 * ((ballBound Δ (r+r):ℝ) * (2*1*1))

def cost (Δ R r : ℕ) (u w : ℝ) : ℝ :=
  max (costH Δ R r u w) (costLocal Δ r)

lemma cost_nonneg (Δ R r : ℕ) (u w : ℝ) : 0 ≤ cost Δ R r u w := by
  exact le_max_of_le_right (by unfold costLocal; positivity)

lemma line_bound {A : Site G → Op G} (h : ∀ i, LocalUnit i r (A i))
    (hm : 0 < m) (i : Site G) : OpBound (lineOp A m i) 1 :=
  line_on (F:=LinearMap.id) (T:=A) hm i (fun _ => (h _).bnd)

lemma line_first (A : Site G → Op G) (ha : ∀ i, LocalUnit i r (A i)) (hmG : m ≤ G.n)
    (i j : Site G) {d : ℕ} {T : Op G} {M : ℝ} (hM : 0 ≤ M)
    (ht : EvenAt (ball d j) T) (h : OpBound T M) :
    OpBound (bracket (lineOp A m i) T)
      ((ballBound Δ (r+d):ℝ) * (2*1*M) / m) := by
  let s := univ.filter (fun k : Fin m => lineSite i k ∈ ball (r+d) j)
  have hs : s.card ≤ ballBound Δ (r+d) := by
    refine (card_le_card_of_injOn (fun k : Fin m => lineSite i k)
      (t:=ball (r+d) j) (fun k hk => (mem_filter.mp hk).2)
        (lineSite_inj hmG i).injOn).trans (ball_card _ _)
  have hz (k : Fin m) (hk : k ∉ s) : bracket (A (lineSite i k)) T = 0 := by
    apply sub_eq_zero.mpr
    exact ((ha _).loc.disjoint ht (fun h => hk (mem_filter.mpr
      ⟨mem_univ _,mem_ball.mpr h.symm⟩))).eq
  have hv := finite_sum_bound (fun k : Fin m => bracket (A (lineSite i k)) T) s hs
    (mul_nonneg (by norm_num) hM : 0 ≤ 2*1*M)
    (fun k => comm (ha _).bnd h zero_le_one hM) hz
  have he : bracket (lineOp A m i) T =
      (m:ℂ)⁻¹ • ∑ k : Fin m, bracket (A (lineSite i k)) T := by
    simp only [lineOp,bracket,smul_mul_assoc,mul_smul_comm,Finset.sum_mul,Finset.mul_sum,
      sum_sub_distrib,smul_sub]
  rw [he]
  exact (hv.smul _).mono (by rw [norm_inv,Complex.norm_natCast,div_eq_mul_inv,mul_comm])

theorem local_double (C : Couplings G l u b w R) (A B : Site G → Op G)
    (ha : ∀ i, LocalUnit i r (A i)) (hb : ∀ i, LocalUnit i r (B i))
    (hm : 0 < m) (hmG : m ≤ G.n) (i : Site G) :
    OpBound (bracket (lineOp A m i) (bracket (lineOp B m i) (phys C.K C.K C.W)))
      (cost Δ R r u w / m) := by
  let F := (left (lineOp A m i)).comp (right (phys C.K C.K C.W))
  refine line (F:=F) (T:=B) hm i ?_
  intro j
  obtain ⟨hj,hb'⟩ := local_H_first C j (hb j)
  exact (line_first A ha hmG i j (firstNorm_nonneg _ _ _ _ _) hj hb').mono
    (div_le_div_of_nonneg_right (le_max_left (costH Δ R r u w) _) (by positivity))

theorem local_pair_double (R : ℕ) (u w : ℝ) (A B : Site G → Op G)
    (ha : ∀ i, LocalUnit i r (A i)) (hb : ∀ i, LocalUnit i r (B i))
    (hm : 0 < m) (hmG : m ≤ G.n) (i : Site G) :
    OpBound (bracket (lineOp A m i) (bracket (lineOp A m i) (lineOp B m i)))
      (cost Δ R r u w / m) := by
  let F := (left (lineOp A m i)).comp (left (lineOp A m i))
  refine line (F:=F) (T:=B) hm i ?_
  intro j
  have h := line_first A ha hmG i j zero_le_one (hb j).loc (hb j).bnd
  refine (comm (line_bound ha hm i) h zero_le_one (by positivity)).mono ?_
  rw [mul_one,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [cost,costLocal,mul_one] using le_max_right (costH Δ R r u w) (costLocal Δ r)

end Hubbard.GraphPair.Reflect.Extended
