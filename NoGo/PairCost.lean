module
public import NoGo.Upstream
public import NoGo.SpinComm
public import NoGo.Uniform

@[expose] public section
noncomputable section
namespace Hubbard.GraphPair.Singlet
open Matrix Finset Reflect Reflect.SpinBound Reflect.Extended Cost Rotation SpinBasis
open scoped ComplexOrder
variable {Δ R : ℕ} {t u b w : ℝ} {L : Graph Δ}
variable {x z : State L} {m M : ℕ} {f : Family L}

/- The CAR estimates Good.ann, Good.cre in the upstream proof do not
use the Hamiltonian. We sum them with the true complex coefficients of
the hopping and the finite row sums of the charge interaction. -/

lemma hop_weight (C : Couplings L t u b w R) (i j : Site L) :
    ‖C.K i j‖ ≤ |u| * |hopping i j| := by
  by_cases h : j ∈ L.adj i
  · simpa [hopping,h] using (C.kmax i j).trans (le_abs_self u)
  · simp [C.kzero i j h,hopping,h]

lemma hop_total (C : Couplings L t u b w R) :
    ∑ i, ∑ j, ‖C.K i j‖ ≤ (L.n:ℝ) * (|u| * Δ) := by
  calc
    _ ≤ ∑ _i : Site L, |u| * (Δ:ℝ) := by
      refine sum_le_sum fun i _ =>
        (sum_le_sum (fun j _ => hop_weight C i j)).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hop_row i) (abs_nonneg _)
    _ = _ := by simp [Site,nsmul_eq_mul]

lemma density_total (C : Couplings L t u b w R) :
    ∑ i, ∑ j, |C.W i j| ≤ (L.n:ℝ) * w := by
  simpa [Site,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun i _ => C.wrow i)

def price (Δ : ℕ) (u w : ℝ) : ℝ := 32 * |u| * Δ + 160 * w

theorem charge_cost (C : Couplings L t u b w R) (hf : Balanced f) (a d : Spin) :
    OpBound (bracket (dualSum f a d) (bracket (phys C.K C.K C.W) (pairSum f a d)))
      (price Δ u w * (L.n:ℝ) * Real.sqrt L.n) := by
  let F := (left (dualSum f a d)).comp (right (pairSum f a d))
  have hl : 1 ≤ L.n := L.pos
  have hbil (p q : Mode L) : OpBound (F (cre p * ann q)) (16*Real.sqrt L.n) :=
    (((good_cre hf a d p).mul (good_ann hf a d q) (by norm_num) hl).both).mono (by norm_num)
  have hnum (p : Mode L) : OpBound (F (number p)) (16*Real.sqrt L.n) := hbil p p
  have hquart (p q : Mode L) :
      OpBound (F (number p * number q)) (64*Real.sqrt L.n) := by
    have h := ((good_cre hf a d p).mul (good_ann hf a d p) (by norm_num) hl).mul
      ((good_cre hf a d q).mul (good_ann hf a d q) (by norm_num) hl) (by norm_num) hl
    exact h.both.mono (by norm_num)
  have h1 : F 1 = 0 := by
    change left _ (bracket 1 _) = 0
    rw [bracket,one_mul,mul_one,sub_self,map_zero]
  have hd (i j : Site L) :
      OpBound (F (centeredCharge i * centeredCharge j)) (320*Real.sqrt L.n) := by
    rw [centeredCharge,centeredCharge,sub_mul,one_mul,mul_sub,mul_one,add_mul,
      mul_add,mul_add]
    simp only [map_sub,map_add,h1,sub_zero]
    exact (((((hquart _ _).add (hquart _ _)).add ((hquart _ _).add (hquart _ _))).sub
       ((hnum _).add (hnum _))).sub ((hnum _).add (hnum _))).mono (by linarith)
  change OpBound (F (phys C.K C.K C.W)) _
  simp only [phys,map_add,map_sum,map_smul]
  have hh (i j : Site L) : OpBound
      (C.K i j • F (cre (i,0) * ann (j,0)) + C.K i j • F (cre (i,1) * ann (j,1)))
      (‖C.K i j‖ * (32*Real.sqrt L.n)) :=
    (((hbil _ _).smul _).add ((hbil _ _).smul _)).mono (by linarith)
  have hv (i j : Site L) :
      OpBound (((C.W i j/2:ℝ):ℂ) • F (centeredCharge i * centeredCharge j))
        (|C.W i j| * (160*Real.sqrt L.n)) := by
    refine ((hd i j).smul _).mono ?_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  refine ((OpBound.sum fun i _ => OpBound.sum fun j _ => hh i j).add
    (OpBound.sum fun i _ => OpBound.sum fun j _ => hv i j)).mono ?_
  simp only [← Finset.sum_mul,price]
  linarith only [mul_le_mul_of_nonneg_right (hop_total C) (by positivity : 0 ≤ 32*Real.sqrt L.n),
    mul_le_mul_of_nonneg_right (density_total C) (by positivity : 0 ≤ 160*Real.sqrt L.n)]


def disturbance (Δ : ℕ) (u : ℝ) := 16 * (Δ:ℝ) * |u|

/-- Fauseweh's endpoint argument with a general, possibly complex, hopping
coefficient. Every product of centered charges commutes with the measured
spin, independently of range. -/
lemma phys_double (C : Couplings L t u b w R) (a : Option Bool) (hm : 0 < m)
    (hmL : m ≤ L.n) (i : Site L) :
    OpBound (bracket (component a m i) (bracket (component a m i) (phys C.K C.K C.W)))
      (disturbance Δ u / m) := by
  let p (k : Fin m) := lineSite i k
  let I := univ.image p
  let J := (m:ℂ)⁻¹ • ∑ j ∈ I, localJ a j
  have hp : Function.Injective p := lineSite_inj hmL i
  have hc : I.card = m := (card_image_of_injective _ hp).trans (by simp)
  have he : component a m i = J := by
    unfold J I
    rw [component_line, lineOp, sum_image hp.injOn]
  let B := (left J).comp (left J)
  have hN (j : Site L) : Commute (centeredCharge j) J := by
    have hn := commutes_density (fun k => if k = j then 1 else 0) a m I
    have hn' : density (fun k => if k = j then 1 else 0) = number (j,0) + number (j,1) := by
      simp [density,Fintype.sum_prod_type,Spin,Fin.sum_univ_two,apply_ite Complex.ofReal,ite_smul]
    rw [hn'] at hn
    exact hn.sub_left (Commute.one_left _)
  have hz (j k : Site L) : B (centeredCharge j * centeredCharge k) = 0 := by
    change left J (bracket J _) = 0
    rw [bracket,((hN j).mul_left (hN k)).symm.eq,sub_self,map_zero]
  let d (j k : Site L) := (touch I j k + touch I k j) * (|u| * (4 / (m:ℝ)^2))
  have hd (j k : Site L) (s : Spin) :
      OpBound (C.K j k • B (cre (j,s) * ann (k,s))) (d j k) := by
    obtain ⟨ht,hv⟩ := endpoint_double a m I j k s
    change OpBound (C.K j k • bracket J (bracket J (cre (j,s) * ann (k,s)))) _
    by_cases h : j ∈ I ∨ k ∈ I
    · refine (ht.smul _).mono ?_
      have hk : |hopping j k| ≤ touch I j k + touch I k j := by
        rcases h with h|h
        · rw [touch,ite_eq_left h]
          exact le_add_of_nonneg_right (by unfold touch; split <;> positivity)
        · rw [show touch I k j = |hopping j k| by simp [touch,h,hopping_symm k j]]
          exact le_add_of_nonneg_left (by unfold touch; split <;> positivity)
      unfold d
      rw [← mul_assoc, mul_comm _ |u|]
      exact mul_le_mul_of_nonneg_right ((hop_weight C j k).trans
        (mul_le_mul_of_nonneg_left hk (abs_nonneg _))) (by positivity)
    · rw [hv (not_or.mp h).1 (not_or.mp h).2, smul_zero]
      simp [d,touch,(not_or.mp h).1,(not_or.mp h).2,OpBound,length_zero]
  rw [he]
  change OpBound (B (phys C.K C.K C.W)) _
  simp only [phys,map_add,map_sum,map_smul,hz,smul_zero,sum_const_zero,add_zero]
  refine (OpBound.sum (fun j _ => OpBound.sum (fun k _ => (hd j k 0).add (hd j k 1)))).mono ?_
  have heq : (∑ j, ∑ k, (d j k + d j k)) =
      (∑ q : HopIdx L, (touch I q.1 q.2.1 + touch I q.2.1 q.1)) * (|u| * (4 / (m:ℝ)^2)) := by
    simp only [Fintype.sum_prod_type,Spin,Fin.sum_univ_two,sum_mul,d,add_mul]
  rw [heq]
  refine (mul_le_mul_of_nonneg_right (count_touch I) (by positivity)).trans_eq ?_
  rw [hc,disturbance]
  field_simp
  ring

end Hubbard.GraphPair.Singlet
