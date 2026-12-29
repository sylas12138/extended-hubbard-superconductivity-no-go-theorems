module
public import NoGo.TripletTensor
@[expose] public section

/-!
# Explicit synthesis of the charge-4 triplet block scalars `detOp` and `cop`

Both `detOp` and `cop` built from any fixed-length `k`-block of symmetric
triplet pairs and reflected neutral tensors lie directly in `Bundle.Synth`
of net pair charge `2` (four-electron lowering). No auxiliary third site
and no `V ≥ 3` condition are needed: every neutral hopping bilinear `E_yx`
is synthesized from the single commutator `[b_x, 2 B†_xy]`.
-/

noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound Rotation
variable {Δ r : ℕ} {G : Graph Δ}

/-! ### Singlet pair synthesis by polarization -/

lemma singlet_self_eq (x : Site G) :
    singletBond x x = channel (deltaOrb x) (deltaOrb x) := by
  rw [singletBond, channel, packet_deltaOrb, packet_deltaOrb, swap_ann_ann (x, 0) (x, 1),
    sub_neg_eq_add]
  module

def polOrb (sgn : Bool) (x y : Site G) : Orbital G :=
  if x = y then 0 else fun j =>
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (deltaOrb x j + if sgn then -deltaOrb y j else deltaOrb y j)

lemma polOrb_onBall {o x y : Site G} (hx : Near r o x) (hy : Near r o y) (sgn : Bool) :
    OnBall o r (polOrb sgn x y) := by
  by_cases hxy : x = y
  · refine ⟨?_, fun j _ => by simp [polOrb, hxy]⟩
    simp [polOrb, hxy]
  · refine ⟨?_, ?_⟩
    · have hterm (j : Site G) :
          ‖polOrb sgn x y j‖^2 =
            (if j = x then (1 / 2 : ℝ) else 0) + (if j = y then (1 / 2 : ℝ) else 0) := by
        unfold polOrb
        rw [ite_eq_right hxy]
        have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        by_cases hjx : j = x
        · subst hjx
          have hjy : j ≠ y := hxy
          cases sgn <;>
            simp [deltaOrb, hjy, norm_inv, Complex.norm_real, abs_of_pos hs, inv_pow,
              Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        · by_cases hjy : j = y
          · subst hjy
            cases sgn <;>
              simp [deltaOrb, hjx, norm_inv, Complex.norm_real, abs_of_pos hs, inv_pow,
                Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          · cases sgn <;> simp [deltaOrb, hjx, hjy]
      simp_rw [hterm, sum_add_distrib]
      simp
      norm_num
    · intro j hj
      unfold polOrb
      rw [ite_eq_right hxy]
      have hjx : j ≠ x := fun h => hj (h ▸ hx)
      have hjy : j ≠ y := fun h => hj (h ▸ hy)
      cases sgn <;> simp [deltaOrb, hjx, hjy]

lemma packet_polOrb {x y : Site G} (hxy : x ≠ y) (sgn : Bool) (s : Spin) :
    packet (polOrb sgn x y) s =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ann (x, s) + if sgn then -ann (y, s) else ann (y, s)) := by
  unfold packet polOrb
  rw [ite_eq_right hxy]
  have hterm (j : Site G) :
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        (deltaOrb x j + if sgn then -deltaOrb y j else deltaOrb y j)) • ann (j, s) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
        ((if j = x then ann (j, s) else 0) +
          if j = y then (if sgn then -ann (j, s) else ann (j, s)) else 0) := by
    by_cases hjx : j = x
    · subst hjx; cases sgn <;> simp [deltaOrb, hxy]
    · by_cases hjy : j = y
      · subst hjy
        cases sgn
        · simp [deltaOrb, hjx]
        · simp [deltaOrb, hjx]; module
      · cases sgn <;> simp [deltaOrb, hjx, hjy]
  simp_rw [hterm]
  rw [← Finset.smul_sum, sum_add_distrib]
  simp

lemma singlet_pol {x y : Site G} (hxy : x ≠ y) :
    singletBond x y = (2 : ℂ)⁻¹ • (channel (polOrb false x y) (polOrb false x y) -
      channel (polOrb true x y) (polOrb true x y)) := by
  have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Complex.ofReal_ofNat]
  rw [channel, channel, packet_polOrb hxy false, packet_polOrb hxy false,
    packet_polOrb hxy true, packet_polOrb hxy true]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, hsq,
    smul_mul_assoc, mul_smul_comm, smul_smul, hsq]
  simp only [add_mul, mul_add, op_mul_neg, op_neg_mul]
  rw [singletBond, swap_ann_ann (x, 1) (y, 0)]
  module

lemma singlet_decomp (x y : Site G) :
    singletBond x y =
      (if x = y then (1 : ℂ) else 0) • channel (deltaOrb x) (deltaOrb x) +
      (if x = y then (0 : ℂ) else (2 : ℂ)⁻¹) •
        (channel (polOrb false x y) (polOrb false x y) -
          channel (polOrb true x y) (polOrb true x y)) := by
  by_cases hxy : x = y
  · subst hxy
    simp [singlet_self_eq]
  · simp [hxy, singlet_pol hxy]

lemma singlet_synth {D : Bundle Δ} (x y : D.Loc r) :
    D.Synth r 1 (fun i => singletBond (x i).val (y i).val) := by
  let f0 : D.Orb r := fun i => ⟨deltaOrb (x i).val, deltaOrb_onBall (x i).property⟩
  let fp : D.Orb r := fun i => ⟨polOrb false (x i).val (y i).val,
    polOrb_onBall (x i).property (y i).property false⟩
  let fm : D.Orb r := fun i => ⟨polOrb true (x i).val (y i).val,
    polOrb_onBall (x i).property (y i).property true⟩
  let cEq : D.Scalars := fun i => if (x i).val = (y i).val then 1 else 0
  let cNe : D.Scalars := fun i => if (x i).val = (y i).val then 0 else (2 : ℂ)⁻¹
  have hcEq : D.Bounded cEq := ⟨1, fun i => by unfold cEq; split_ifs <;> norm_num⟩
  have hcNe : D.Bounded cNe := ⟨1, fun i => by unfold cNe; split_ifs <;> norm_num⟩
  have h0 : D.Synth r 1 (fun i => channel (f0 i).val (f0 i).val) := Bundle.Synth.atom false f0
  have hp : D.Synth r 1 (fun i => channel (fp i).val (fp i).val) := Bundle.Synth.atom false fp
  have hm : D.Synth r 1 (fun i => channel (fm i).val (fm i).val) := Bundle.Synth.atom false fm
  convert (h0.smul hcEq).add ((hp.sub hm).smul hcNe) using 1
  funext i
  exact singlet_decomp (x i).val (y i).val

lemma singlet_dag_synth {D : Bundle Δ} (x y : D.Loc r) :
    D.Synth r (-1) (fun i => dag (singletBond (x i).val (y i).val)) := by
  let f0 : D.Orb r := fun i => ⟨deltaOrb (x i).val, deltaOrb_onBall (x i).property⟩
  let fp : D.Orb r := fun i => ⟨polOrb false (x i).val (y i).val,
    polOrb_onBall (x i).property (y i).property false⟩
  let fm : D.Orb r := fun i => ⟨polOrb true (x i).val (y i).val,
    polOrb_onBall (x i).property (y i).property true⟩
  let cEq : D.Scalars := fun i => if (x i).val = (y i).val then 1 else 0
  let cNe : D.Scalars := fun i => if (x i).val = (y i).val then 0 else (2 : ℂ)⁻¹
  have hcEq : D.Bounded cEq := ⟨1, fun i => by unfold cEq; split_ifs <;> norm_num⟩
  have hcNe : D.Bounded cNe := ⟨1, fun i => by unfold cNe; split_ifs <;> norm_num⟩
  have h0 : D.Synth r (-1) (fun i => dag (channel (f0 i).val (f0 i).val)) :=
    Bundle.Synth.atom true f0
  have hp : D.Synth r (-1) (fun i => dag (channel (fp i).val (fp i).val)) :=
    Bundle.Synth.atom true fp
  have hm : D.Synth r (-1) (fun i => dag (channel (fm i).val (fm i).val)) :=
    Bundle.Synth.atom true fm
  convert (h0.smul hcEq).add ((hp.sub hm).smul hcNe) using 1
  funext i
  rw [singlet_decomp (x i).val (y i).val, dag_add, dag_smul, dag_smul, dag_sub]
  change _ = cEq i • dag (channel (f0 i).val (f0 i).val) +
    cNe i • (dag (channel (fp i).val (fp i).val) - dag (channel (fm i).val (fm i).val))
  congr 1
  · congr 1; unfold cEq; split_ifs <;> simp
  · congr 1; unfold cNe; split_ifs <;> simp

/-! ### Neutral hopping bilinear synthesis via `[b_x, 2 B†_xy]` -/

def hopE (y x : Site G) : Op G := cre (y, 0) * ann (x, 0) + cre (y, 1) * ann (x, 1)
def annE (x y : Site G) : Op G := ann (x, 0) * cre (y, 0) + ann (x, 1) * cre (y, 1)

lemma mode_01 (x : Site G) : (x, (0 : Spin)) ≠ (x, 1) :=
  fun h => zero_ne_one (congrArg Prod.snd h)

lemma mode_10 (x : Site G) : (x, (1 : Spin)) ≠ (x, 0) :=
  (mode_01 x).symm

lemma annE_eq (x y : Site G) :
    annE x y = (if x = y then (2 : ℂ) else 0) • 1 - hopE y x := by
  have h0 := swap_ann_cre (x, (0 : Spin)) (y, 0)
  have h1 := swap_ann_cre (x, (1 : Spin)) (y, 1)
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte] at h0 h1
    unfold annE hopE
    have e0 : ann (x, 0) * cre (x, 0) = 1 - cre (x, 0) * ann (x, 0) := eq_sub_of_add_eq h0
    have e1 : ann (x, 1) * cre (x, 1) = 1 - cre (x, 1) * ann (x, 1) := eq_sub_of_add_eq h1
    rw [e0, e1, ite_eq_left rfl]
    module
  · have hn0 : (x, (0 : Spin)) ≠ (y, 0) := fun h => hxy (congrArg Prod.fst h)
    have hn1 : (x, (1 : Spin)) ≠ (y, 1) := fun h => hxy (congrArg Prod.fst h)
    rw [ite_eq_right hn0] at h0
    rw [ite_eq_right hn1] at h1
    unfold annE hopE
    rw [ite_eq_right hxy, zero_smul, zero_sub, eq_neg_of_add_eq_zero_left h0,
      eq_neg_of_add_eq_zero_left h1]
    module

lemma singlet_dag_double (x y : Site G) :
    (2 : ℂ) • dag (singletBond x y) = cre (x, 0) * cre (y, 1) - cre (x, 1) * cre (y, 0) := by
  rw [singletBond, dag_smul, dag_sub, dag_mul, dag_mul, dag_ann, dag_ann, dag_ann, dag_ann]
  have hhalf : star ((1 / 2 : ℂ)) = (2 : ℂ)⁻¹ := by norm_num
  rw [hhalf, smul_smul]
  norm_num

lemma singlet_self_mul (x : Site G) :
    singletBond x x = ann (x, 1) * ann (x, 0) := by
  rw [singlet_self_eq, channel, packet_deltaOrb, packet_deltaOrb]

lemma hopE_comm_id (x y : Site G) :
    bracket (singletBond x x) ((2 : ℂ) • dag (singletBond x y)) =
      (if x = y then (2 : ℂ) else 0) • 1 - (if x = y then (2 : ℂ) else 1) • hopE y x := by
  rw [singlet_self_mul, singlet_dag_double]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have hcc : cre (x, 0) * cre (x, 1) - cre (x, 1) * cre (x, 0) =
        (2 : ℂ) • (cre (x, 0) * cre (x, 1)) := by
      rw [cre_cre (x, 1) (x, 0) (mode_10 x), sub_neg_eq_add]; module
    rw [hcc, ← adLeft_apply, map_smul, adLeft_apply]
    have hcore : bracket (ann (x, 1) * ann (x, 0)) (cre (x, 0) * cre (x, 1)) = 1 - hopE x x := by
      unfold bracket hopE
      have h00 : ann (x, 0) * cre (x, 0) = 1 - cre (x, 0) * ann (x, 0) :=
        eq_sub_of_add_eq (car_same (x, 0))
      have h11 : ann (x, 1) * cre (x, 1) = 1 - cre (x, 1) * ann (x, 1) :=
        eq_sub_of_add_eq (car_same (x, 1))
      have h10 : ann (x, 1) * cre (x, 0) = -(cre (x, 0) * ann (x, 1)) :=
        ann_cre (x, 1) (x, 0) (mode_10 x)
      have h01 : ann (x, 0) * cre (x, 1) = -(cre (x, 1) * ann (x, 0)) :=
        ann_cre (x, 0) (x, 1) (mode_01 x)
      have hprod :
          ann (x, 1) * ann (x, 0) * (cre (x, 0) * cre (x, 1)) =
            1 - cre (x, 1) * ann (x, 1) - cre (x, 0) * ann (x, 0) +
              cre (x, 0) * cre (x, 1) * (ann (x, 1) * ann (x, 0)) := by
        calc
          ann (x, 1) * ann (x, 0) * (cre (x, 0) * cre (x, 1))
          _ = ann (x, 1) * (ann (x, 0) * cre (x, 0)) * cre (x, 1) := by simp only [mul_assoc]
          _ = ann (x, 1) * (1 - cre (x, 0) * ann (x, 0)) * cre (x, 1) := by rw [h00]
          _ = ann (x, 1) * cre (x, 1) - (ann (x, 1) * cre (x, 0)) * (ann (x, 0) * cre (x, 1)) := by
            simp only [mul_sub, sub_mul, mul_one, mul_assoc]
          _ = (1 - cre (x, 1) * ann (x, 1)) -
              cre (x, 0) * (ann (x, 1) * (cre (x, 1) * ann (x, 0))) := by
            rw [h11, h10, h01, op_neg_mul, op_mul_neg, neg_neg]
            simp only [mul_assoc]
          _ = (1 - cre (x, 1) * ann (x, 1)) -
              cre (x, 0) * ((1 - cre (x, 1) * ann (x, 1)) * ann (x, 0)) := by
            rw [← mul_assoc (ann (x, 1)) (cre (x, 1)), h11]
          _ = 1 - cre (x, 1) * ann (x, 1) - cre (x, 0) * ann (x, 0) +
              cre (x, 0) * cre (x, 1) * (ann (x, 1) * ann (x, 0)) := by
            simp only [mul_sub, sub_mul, one_mul, mul_assoc]
            module
      rw [hprod]
      module
    rw [hcore]
    module
  · rw [ite_eq_right hxy, ite_eq_right hxy, zero_smul, zero_sub, one_smul]
    have hy1x1 : (y, (1 : Spin)) ≠ (x, 1) := fun h => hxy (congrArg Prod.fst h).symm
    have hy1x0 : (y, (1 : Spin)) ≠ (x, 0) := fun h => hxy (congrArg Prod.fst h).symm
    have hy0x1 : (y, (0 : Spin)) ≠ (x, 1) := fun h => hxy (congrArg Prod.fst h).symm
    have hy0x0 : (y, (0 : Spin)) ≠ (x, 0) := fun h => hxy (congrArg Prod.fst h).symm
    have ht1 : bracket (ann (x, 1) * ann (x, 0)) (cre (x, 0) * cre (y, 1)) =
        -(cre (y, 1) * ann (x, 1)) := by
      unfold bracket
      have hcomm : cre (y, 1) * (ann (x, 1) * ann (x, 0)) = ann (x, 1) * ann (x, 0) * cre (y, 1) := by
        calc
          cre (y, 1) * (ann (x, 1) * ann (x, 0))
          _ = (cre (y, 1) * ann (x, 1)) * ann (x, 0) := by rw [mul_assoc]
          _ = -(ann (x, 1) * cre (y, 1)) * ann (x, 0) := by rw [cre_ann _ _ hy1x1]
          _ = -(ann (x, 1) * (cre (y, 1) * ann (x, 0))) := by rw [op_neg_mul, mul_assoc]
          _ = -(ann (x, 1) * (-(ann (x, 0) * cre (y, 1)))) := by rw [cre_ann _ _ hy1x0]
          _ = ann (x, 1) * ann (x, 0) * cre (y, 1) := by rw [op_mul_neg, neg_neg, mul_assoc]
      calc
        ann (x, 1) * ann (x, 0) * (cre (x, 0) * cre (y, 1)) -
            cre (x, 0) * cre (y, 1) * (ann (x, 1) * ann (x, 0))
        _ = ann (x, 1) * (ann (x, 0) * cre (x, 0)) * cre (y, 1) -
            (cre (x, 0) * ann (x, 1)) * ann (x, 0) * cre (y, 1) := by
          rw [mul_assoc (cre (x, 0)) (cre (y, 1)), hcomm]
          simp only [mul_assoc]
        _ = ann (x, 1) * (ann (x, 0) * cre (x, 0) + cre (x, 0) * ann (x, 0)) * cre (y, 1) := by
          rw [cre_ann (x, 0) (x, 1) (mode_01 x), op_neg_mul, op_neg_mul, sub_neg_eq_add]
          simp only [mul_add, add_mul, mul_assoc]
        _ = ann (x, 1) * cre (y, 1) := by rw [car_same (x, 0), mul_one]
        _ = -(cre (y, 1) * ann (x, 1)) := ann_cre (x, 1) (y, 1) hy1x1.symm
    have ht2 : bracket (ann (x, 1) * ann (x, 0)) (cre (x, 1) * cre (y, 0)) =
        cre (y, 0) * ann (x, 0) := by
      unfold bracket
      have hcomm : cre (y, 0) * (ann (x, 1) * ann (x, 0)) = ann (x, 1) * ann (x, 0) * cre (y, 0) := by
        calc
          cre (y, 0) * (ann (x, 1) * ann (x, 0))
          _ = (cre (y, 0) * ann (x, 1)) * ann (x, 0) := by rw [mul_assoc]
          _ = -(ann (x, 1) * cre (y, 0)) * ann (x, 0) := by rw [cre_ann _ _ hy0x1]
          _ = -(ann (x, 1) * (cre (y, 0) * ann (x, 0))) := by rw [op_neg_mul, mul_assoc]
          _ = -(ann (x, 1) * (-(ann (x, 0) * cre (y, 0)))) := by rw [cre_ann _ _ hy0x0]
          _ = ann (x, 1) * ann (x, 0) * cre (y, 0) := by rw [op_mul_neg, neg_neg, mul_assoc]
      calc
        ann (x, 1) * ann (x, 0) * (cre (x, 1) * cre (y, 0)) -
            cre (x, 1) * cre (y, 0) * (ann (x, 1) * ann (x, 0))
        _ = ann (x, 1) * (ann (x, 0) * cre (x, 1)) * cre (y, 0) -
            cre (x, 1) * ann (x, 1) * ann (x, 0) * cre (y, 0) := by
          rw [mul_assoc (cre (x, 1)) (cre (y, 0)), hcomm]
          simp only [mul_assoc]
        _ = -((ann (x, 1) * cre (x, 1) + cre (x, 1) * ann (x, 1)) * ann (x, 0) * cre (y, 0)) := by
          rw [ann_cre (x, 0) (x, 1) (mode_01 x), op_mul_neg, op_neg_mul]
          simp only [add_mul, mul_assoc]
          module
        _ = -(ann (x, 0) * cre (y, 0)) := by rw [car_same (x, 1), one_mul]
        _ = cre (y, 0) * ann (x, 0) := by rw [ann_cre (x, 0) (y, 0) hy0x0.symm, neg_neg]
    rw [← adLeft_apply, map_sub, adLeft_apply, adLeft_apply, ht1, ht2, hopE]
    module

lemma hopE_synth {D : Bundle Δ} (x y : D.Loc r) :
    D.Synth r 0 (fun i => hopE (y i).val (x i).val) := by
  have hb := singlet_synth x x
  have hbd := singlet_dag_synth x y
  have h1 : D.Synth r (1 + -1) (fun i => singletBond (x i).val (x i).val *
      ((2 : ℂ) • dag (singletBond (x i).val (y i).val))) := hb.mul (hbd.const 2)
  have h2 : D.Synth r (-1 + 1) (fun i => ((2 : ℂ) • dag (singletBond (x i).val (y i).val)) *
      singletBond (x i).val (x i).val) := (hbd.const 2).mul hb
  have hbr : D.Synth r 0 (fun i =>
      bracket (singletBond (x i).val (x i).val) ((2 : ℂ) • dag (singletBond (x i).val (y i).val))) :=
    (by simpa using h1 : D.Synth r 0 _).sub (by simpa using h2 : D.Synth r 0 _)
  let c1 : D.Scalars := fun i => if (x i).val = (y i).val then 2 else 0
  let c2 : D.Scalars := fun i => if (x i).val = (y i).val then (2 : ℂ)⁻¹ else 1
  have hc1 : D.Bounded c1 := ⟨2, fun i => by unfold c1; split_ifs <;> norm_num⟩
  have hc2 : D.Bounded c2 := ⟨1, fun i => by unfold c2; split_ifs <;> norm_num⟩
  have hcomb : D.Synth r 0 (D.scale c2 (D.scale c1 1 -
      (fun i => bracket (singletBond (x i).val (x i).val)
        ((2 : ℂ) • dag (singletBond (x i).val (y i).val))))) :=
    ((Bundle.Synth.one.smul hc1).sub hbr).smul hc2
  convert hcomb using 1
  funext i
  simp only [Bundle.scale, Pi.sub_apply, Pi.one_apply, hopE_comm_id]
  unfold c1 c2
  by_cases hxy : (x i).val = (y i).val
  · simp [hxy, smul_smul]
  · simp [hxy]

lemma annE_synth {D : Bundle Δ} (x y : D.Loc r) :
    D.Synth r 0 (fun i => annE (x i).val (y i).val) := by
  let c : D.Scalars := fun i => if (x i).val = (y i).val then 2 else 0
  have hc : D.Bounded c := ⟨2, fun i => by unfold c; split_ifs <;> norm_num⟩
  convert (Bundle.Synth.one.smul hc).sub (hopE_synth x y) using 1
  funext i
  exact annE_eq (x i).val (y i).val

/-! ### Recursive spin-scalar contraction algebra for `cop` -/

def annDual (p q : Site G) : Op G := ∑ s : Spin, ann (p, s) * dag (psi true q s)

lemma annDual_eq (p q : Site G) : annDual p q = (-2 : ℂ) • singletBond p q := by
  unfold annDual singletBond
  rw [Fin.sum_univ_two]
  have h0 : dag (psi true q 0) = ann (q, 1) := by simp [psi, dag_cre]
  have h1 : dag (psi true q 1) = -ann (q, 0) := by simp [psi, dag_neg, dag_cre]
  rw [h0, h1, op_mul_neg, swap_ann_ann (p, 0) (q, 1), swap_ann_ann (p, 1) (q, 0)]
  module

lemma annDual_synth {D : Bundle Δ} (p q : D.Loc r) :
    D.Synth r 1 (fun i => annDual (p i).val (q i).val) := by
  convert (singlet_synth p q).const (-2) using 1
  funext i
  exact annDual_eq (p i).val (q i).val

lemma ann_mul_annE (p u v : Site G) (s : Spin) :
    ann (p, s) * annE u v = annE u v * ann (p, s) - (if p = v then (1 : ℂ) else 0) • ann (u, s) := by
  have hterm (t : Spin) :
      ann (p, s) * (ann (u, t) * cre (v, t)) - ann (u, t) * cre (v, t) * ann (p, s) =
        -(if (p, s) = (v, t) then ann (u, t) else 0) := by
    calc
      ann (p, s) * (ann (u, t) * cre (v, t)) - ann (u, t) * cre (v, t) * ann (p, s)
      _ = -(ann (u, t) * (ann (p, s) * cre (v, t) + cre (v, t) * ann (p, s))) := by
        rw [← mul_assoc (ann (p, s)), swap_ann_ann (p, s) (u, t), op_neg_mul]
        simp only [mul_add, mul_assoc]
        module
      _ = -(ann (u, t) * (if (p, s) = (v, t) then 1 else 0)) := by rw [swap_ann_cre]
      _ = -(if (p, s) = (v, t) then ann (u, t) else 0) := by split_ifs <;> simp
  have hsum : ann (p, s) * annE u v - annE u v * ann (p, s) =
      -((if p = v then (1 : ℂ) else 0) • ann (u, s)) := by
    unfold annE
    rw [mul_add, add_mul, add_sub_add_comm, hterm 0, hterm 1]
    fin_cases s <;> by_cases hpv : p = v <;> simp [hpv]
  exact eq_sub_of_add_eq' (by
    have := eq_add_of_sub_eq hsum
    rw [this]
    module)

lemma ann_mul_annDual (p u v : Site G) (s : Spin) :
    ann (p, s) * annDual u v = annDual u v * ann (p, s) := by
  rw [annDual_eq, singletBond, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
  congr 2
  have h (a b : Mode G) : ann (p, s) * (ann a * ann b) = ann a * ann b * ann (p, s) := by
    calc
      ann (p, s) * (ann a * ann b)
      _ = (ann (p, s) * ann a) * ann b := by rw [mul_assoc]
      _ = -(ann a * ann (p, s)) * ann b := by rw [swap_ann_ann]
      _ = -(ann a * (ann (p, s) * ann b)) := by rw [op_neg_mul, mul_assoc]
      _ = -(ann a * (-(ann b * ann (p, s)))) := by rw [swap_ann_ann]
      _ = ann a * ann b * ann (p, s) := by rw [op_mul_neg, neg_neg, mul_assoc]
  rw [mul_sub, sub_mul, h, h]

/-- Subalgebra of `Bundle.Synth` generated by `1`, `annE`, and `annDual`, closed
under wrapping by a contracted spinor pair `∑ s, ann(p, s) * M * R s`. -/
inductive Alg (D : Bundle Δ) (r : ℕ) : ℤ → D.Ops → Prop
  | one : Alg D r 0 1
  | annE (u v : D.Loc r) : Alg D r 0 (fun i => annE (u i).val (v i).val)
  | annDual (u v : D.Loc r) : Alg D r 1 (fun i => annDual (u i).val (v i).val)
  | scale {k : ℤ} {A : D.Ops} (c : D.Scalars) : D.Bounded c → Alg D r k A →
      Alg D r k (D.scale c A)
  | add {k : ℤ} {A B : D.Ops} : Alg D r k A → Alg D r k B → Alg D r k (A + B)
  | mul {k d : ℤ} {A B : D.Ops} : Alg D r k A → Alg D r d B → Alg D r (k + d) (A * B)

lemma Alg.sub {D : Bundle Δ} {k : ℤ} {A B : D.Ops} (ha : Alg D r k A) (hb : Alg D r k B) :
    Alg D r k (A - B) := by
  convert ha.add (hb.scale (D.const (-1)) (Bundle.Bounded.const (-1))) using 1
  funext i
  simp [Bundle.scale, Bundle.const, sub_eq_add_neg]
  exact (neg_one_smul ℂ (B i)).symm

lemma Alg.synth {D : Bundle Δ} {k : ℤ} {A : D.Ops} (h : Alg D r k A) : D.Synth r k A := by
  induction h with
  | one => exact .one
  | annE u v => exact annE_synth u v
  | annDual u v => exact annDual_synth u v
  | scale c hc _ ih => exact ih.smul hc
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | mul _ _ ih1 ih2 => exact ih1.mul ih2

lemma Alg.wrap {D : Bundle Δ} {k d : ℤ} {M : D.Ops} (hM : Alg D r k M)
    (R : Spin → D.Ops)
    (hR : ∀ u : D.Loc r, Alg D r d (fun i => ∑ s : Spin, ann ((u i).val, s) * R s i))
    (p : D.Loc r) :
    Alg D r (k + d) (fun i => ∑ s : Spin, ann ((p i).val, s) * M i * R s i) := by
  induction hM generalizing R d p with
  | one =>
    simpa only [zero_add, Pi.one_apply, mul_one] using hR p
  | annE u v =>
    let c : D.Scalars := fun i => if (p i).val = (v i).val then 1 else 0
    have hc : D.Bounded c := ⟨1, fun i => by unfold c; split_ifs <;> norm_num⟩
    have h1 : Alg D r (0 + d) ((fun i => Triplet.annE (u i).val (v i).val) *
        (fun i => ∑ s : Spin, ann ((p i).val, s) * R s i)) :=
      (Alg.annE u v).mul (hR p)
    have h2 : Alg D r (0 + d) (D.scale c (fun i => ∑ s : Spin, ann ((u i).val, s) * R s i)) := by
      simpa only [zero_add] using (hR u).scale c hc
    convert h1.sub h2 using 1
    funext i
    simp only [Pi.sub_apply, Pi.mul_apply, Bundle.scale, Finset.mul_sum, Finset.smul_sum,
      ← sum_sub_distrib]
    refine sum_congr rfl (fun s _ => ?_)
    rw [ann_mul_annE, sub_mul, mul_assoc, smul_mul_assoc]
  | annDual u v =>
    convert (Alg.annDual u v).mul (hR p) using 1
    funext i
    simp only [Pi.mul_apply, Finset.mul_sum]
    refine sum_congr rfl (fun s _ => ?_)
    rw [ann_mul_annDual, mul_assoc]
  | scale c hc _ ih =>
    convert (ih R hR p).scale c hc using 1
    funext i
    simp only [Bundle.scale, mul_smul_comm, smul_mul_assoc, Finset.smul_sum]
  | add _ _ ih1 ih2 =>
    convert (ih1 R hR p).add (ih2 R hR p) using 1
    funext i
    simp only [Pi.add_apply, mul_add, add_mul, sum_add_distrib]
  | @mul k1 k2 A B _ _ ih1 ih2 =>
    let R' : Spin → D.Ops := fun s i => B i * R s i
    have hR' (u : D.Loc r) : Alg D r (k2 + d) (fun i => ∑ s : Spin, ann ((u i).val, s) * R' s i) := by
      convert ih2 R hR u using 1
    rw [add_assoc]
    convert ih1 R' hR' p using 1

/-! ### Explicit `Bundle.Synth` of `detOp` and `cop` on triplet pairs -/

lemma K_synth {D : Bundle Δ} (p1 p2 p3 p4 q1 q2 : D.Loc r) :
    D.Synth r 2 (fun i =>
      ∑ a : Spin, ∑ b : Spin, ∑ c : Spin, ∑ d : Spin,
        ann ((p1 i).val, a) * ann ((p2 i).val, b) *
        (ann ((p3 i).val, c) * ann ((p4 i).val, d)) *
        (cre ((q2 i).val, d) * dag (psi true (q2 i).val c) *
          (cre ((q1 i).val, b) * dag (psi true (q1 i).val a)))) := by
  have hM0 : Alg D r 0 (fun i => ∑ d : Spin, ann ((p4 i).val, d) * cre ((q2 i).val, d)) := by
    convert Alg.annE p4 q2 using 1
    funext i; simp [annE, Fin.sum_univ_two]
  have hM1 : Alg D r (0 + 1)
      (fun i => ∑ c : Spin, ann ((p3 i).val, c) *
        (∑ d : Spin, ann ((p4 i).val, d) * cre ((q2 i).val, d)) *
        dag (psi true (q2 i).val c)) :=
    hM0.wrap (fun c i => dag (psi true (q2 i).val c)) (fun u => Alg.annDual u q2) p3
  have hM2 : Alg D r ((0 + 1) + 0)
      (fun i => ∑ b : Spin, ann ((p2 i).val, b) *
        (∑ c : Spin, ann ((p3 i).val, c) *
          (∑ d : Spin, ann ((p4 i).val, d) * cre ((q2 i).val, d)) *
          dag (psi true (q2 i).val c)) *
        cre ((q1 i).val, b)) :=
    hM1.wrap (fun b i => cre ((q1 i).val, b)) (fun u => by
      convert Alg.annE u q1 using 1
      funext i; simp [annE, Fin.sum_univ_two]) p2
  have hM3 : Alg D r (((0 + 1) + 0) + 1)
      (fun i => ∑ a : Spin, ann ((p1 i).val, a) *
        (∑ b : Spin, ann ((p2 i).val, b) *
          (∑ c : Spin, ann ((p3 i).val, c) *
            (∑ d : Spin, ann ((p4 i).val, d) * cre ((q2 i).val, d)) *
            dag (psi true (q2 i).val c)) *
          cre ((q1 i).val, b)) *
        dag (psi true (q1 i).val a)) :=
    hM2.wrap (fun a i => dag (psi true (q1 i).val a)) (fun u => Alg.annDual u q1) p1
  have hfinal := hM3.synth
  rw [show (((0 + 1) + 0) + 1 : ℤ) = 2 from rfl] at hfinal
  convert hfinal using 1
  funext i
  refine sum_congr rfl (fun a _ => ?_)
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]

lemma B_term_synth {D : Bundle Δ} (p1 p2 p3 p4 : D.Loc r) :
    D.Synth r 2 (fun i =>
      ∑ q : Quad, epsQuad q •
        (ann ((p1 i).val, q.1.1) * ann ((p2 i).val, q.1.2) *
          (ann ((p3 i).val, q.2.1) * ann ((p4 i).val, q.2.2)))) := by
  have hS := ((singlet_synth p1 p3).mul (singlet_synth p2 p4)).const (-4)
  rw [show (1 + 1 : ℤ) = 2 from rfl] at hS
  convert hS using 1
  funext i
  simp only [Pi.smul_apply, Pi.mul_apply]
  have h1 : (∑ a : Spin, ∑ c : Spin, eps a c • (ann ((p1 i).val, a) * ann ((p3 i).val, c))) =
      (-2 : ℂ) • singletBond (p1 i).val (p3 i).val := by
    simp only [Fin.sum_univ_two, eps, ↓reduceIte, show (1 : Spin) ≠ 0 by decide, singletBond,
      swap_ann_ann ((p1 i).val, 0) ((p3 i).val, 1), swap_ann_ann ((p1 i).val, 1) ((p3 i).val, 0)]
    module
  have h2 : (∑ b : Spin, ∑ d : Spin, eps b d • (ann ((p2 i).val, b) * ann ((p4 i).val, d))) =
      (-2 : ℂ) • singletBond (p2 i).val (p4 i).val := by
    simp only [Fin.sum_univ_two, eps, ↓reduceIte, show (1 : Spin) ≠ 0 by decide, singletBond,
      swap_ann_ann ((p2 i).val, 0) ((p4 i).val, 1), swap_ann_ann ((p2 i).val, 1) ((p4 i).val, 0)]
    module
  have hprod :
      ((-4 : ℂ) • (singletBond (p1 i).val (p3 i).val * singletBond (p2 i).val (p4 i).val)) =
        -( (∑ a : Spin, ∑ c : Spin, eps a c • (ann ((p1 i).val, a) * ann ((p3 i).val, c))) *
           (∑ b : Spin, ∑ d : Spin, eps b d • (ann ((p2 i).val, b) * ann ((p4 i).val, d))) ) := by
    rw [h1, h2, smul_mul_assoc, mul_smul_comm, smul_smul]
    module
  rw [hprod]
  have hexp :
      -((∑ a : Spin, ∑ c : Spin, eps a c • (ann ((p1 i).val, a) * ann ((p3 i).val, c))) *
        (∑ b : Spin, ∑ d : Spin, eps b d • (ann ((p2 i).val, b) * ann ((p4 i).val, d)))) =
      ∑ a : Spin, ∑ b : Spin, ∑ c : Spin, ∑ d : Spin,
        (eps a c * eps b d) •
          -(ann ((p1 i).val, a) * ann ((p3 i).val, c) *
            (ann ((p2 i).val, b) * ann ((p4 i).val, d))) := by
    rw [Finset.sum_mul, ← sum_neg_distrib]
    refine sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_mul, ← sum_neg_distrib]
    simp_rw [Finset.mul_sum, ← sum_neg_distrib]
    rw [sum_comm]
    refine sum_congr rfl (fun b _ => sum_congr rfl (fun c _ => sum_congr rfl (fun d _ => ?_)))
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_neg]
  rw [hexp]
  have hlhs :
      (∑ q : Quad, epsQuad q •
        (ann ((p1 i).val, q.1.1) * ann ((p2 i).val, q.1.2) *
          (ann ((p3 i).val, q.2.1) * ann ((p4 i).val, q.2.2)))) =
      ∑ a : Spin, ∑ b : Spin, ∑ c : Spin, ∑ d : Spin,
        (eps a c * eps b d) •
          (ann ((p1 i).val, a) * ann ((p2 i).val, b) *
            (ann ((p3 i).val, c) * ann ((p4 i).val, d))) := by
    rw [Fintype.sum_prod_type]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
    rw [Fintype.sum_prod_type]
    rfl
  rw [hlhs]
  refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ =>
    sum_congr rfl (fun c _ => sum_congr rfl (fun d _ => ?_))))
  congr 1
  calc
    ann ((p1 i).val, a) * ann ((p2 i).val, b) * (ann ((p3 i).val, c) * ann ((p4 i).val, d))
    _ = ann ((p1 i).val, a) * (ann ((p2 i).val, b) * ann ((p3 i).val, c)) * ann ((p4 i).val, d) := by
      simp only [mul_assoc]
    _ = ann ((p1 i).val, a) * (-(ann ((p3 i).val, c) * ann ((p2 i).val, b))) * ann ((p4 i).val, d) := by
      rw [swap_ann_ann]
    _ = -(ann ((p1 i).val, a) * ann ((p3 i).val, c) * (ann ((p2 i).val, b) * ann ((p4 i).val, d))) := by
      rw [op_mul_neg, op_neg_mul]
      simp only [mul_assoc]

lemma tripOp_alt (x y : Site G) (i : Index) :
    tripOp x y i = (2 : ℂ)⁻¹ • (ann (y, i.1) * ann (x, i.2) - ann (x, i.1) * ann (y, i.2)) := by
  unfold tripOp
  rw [swap_ann_ann (y, i.2) (x, i.1), sub_eq_add_neg]

lemma detOp_trip_pair_synth {D : Bundle Δ} (x1 y1 x2 y2 : D.Loc r) :
    D.Synth r 2 (fun i =>
      ∑ q : Quad, epsQuad q •
        (tripOp (x1 i).val (y1 i).val q.1 * tripOp (x2 i).val (y2 i).val q.2)) := by
  have h1 := B_term_synth y1 x1 y2 x2
  have h2 := B_term_synth y1 x1 x2 y2
  have h3 := B_term_synth x1 y1 y2 x2
  have h4 := B_term_synth x1 y1 x2 y2
  convert (((h1.sub h2).sub (h3.sub h4)).const (4 : ℂ)⁻¹) using 1
  funext i
  simp only [Pi.smul_apply, Pi.sub_apply, Finset.smul_sum, ← sum_sub_distrib]
  refine sum_congr rfl (fun q _ => ?_)
  simp only [tripOp_alt, smul_mul_assoc, mul_smul_comm, smul_smul, sub_mul, mul_sub]
  module

lemma cop_trip_triple_synth {D : Bundle Δ} (x1 y1 x2 y2 x3 y3 : D.Loc r) :
    D.Synth r 2 (fun i =>
      ∑ q : Quad,
        tripOp (x1 i).val (y1 i).val q.1 * tripOp (x2 i).val (y2 i).val q.2 *
          dag (refOp (x3 i).val (y3 i).val q)) := by
  let eta : D.Scalars := fun i => ((checker (x3 i).val : ℂ) * (checker (y3 i).val : ℂ))
  have heta : D.Bounded eta := ⟨1, fun i => by
    unfold eta
    rw [norm_mul, SpinBound.checker_norm, SpinBound.checker_norm, mul_one]⟩
  have h1 := K_synth y1 x1 y2 x2 y3 x3
  have h2 := K_synth y1 x1 x2 y2 y3 x3
  have h3 := K_synth x1 y1 y2 x2 y3 x3
  have h4 := K_synth x1 y1 x2 y2 y3 x3
  convert ((((h1.sub h2).sub (h3.sub h4)).const (4 : ℂ)⁻¹).smul heta) using 1
  funext i
  have href (a b c d : Spin) :
      dag (refOp (x3 i).val (y3 i).val ((a, b), (c, d))) =
        eta i • (cre ((x3 i).val, d) * dag (psi true (x3 i).val c) *
          (cre ((y3 i).val, b) * dag (psi true (y3 i).val a))) := by
    unfold refOp eta
    rw [dag_mul, dag_smul, dag_smul, dag_mul, dag_mul]
    simp only [psi, Bool.false_eq_true, ↓reduceIte, dag_ann, Complex.star_def,
      Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Bundle.scale, Pi.smul_apply, Pi.sub_apply, href,
    Finset.smul_sum, ← sum_sub_distrib]
  refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ =>
    sum_congr rfl (fun c _ => sum_congr rfl (fun d _ => ?_))))
  simp only [tripOp_alt, smul_mul_assoc, mul_smul_comm, smul_smul, sub_mul, mul_sub]
  module

/-- Synthesis of `detOp` on any fixed `k`-block average of triplet families. -/
theorem detOp_block_synth {D : Bundle Δ} (k : ℕ)
    (x y : Fin k → D.Loc r) (c : Fin k → D.Scalars) (hc : ∀ t, D.Bounded (c t)) :
    D.Synth r 2 (fun i =>
      detOp (fun a => (k : ℂ)⁻¹ • ∑ t : Fin k, c t i • tripOp (x t i).val (y t i).val a)) := by
  have hpair (u v : Fin k) : D.Synth r 2 (fun i =>
      (c u i * c v i) • ∑ q : Quad, epsQuad q •
        (tripOp (x u i).val (y u i).val q.1 * tripOp (x v i).val (y v i).val q.2)) :=
    (detOp_trip_pair_synth (x u) (y u) (x v) (y v)).smul ((hc u).mul (hc v))
  have hsum := (Bundle.Synth.sum (fun u : Fin k =>
    Bundle.Synth.sum (fun v : Fin k => hpair u v))).const ((2 : ℂ)⁻¹ * (k : ℂ)⁻¹ * (k : ℂ)⁻¹)
  convert hsum using 1
  funext i
  simp only [Pi.smul_apply, Finset.sum_apply]
  unfold detOp
  have hinner (q : Quad) :
      epsQuad q •
        (((k : ℂ)⁻¹ • ∑ u : Fin k, c u i • tripOp (x u i).val (y u i).val q.1) *
         ((k : ℂ)⁻¹ • ∑ v : Fin k, c v i • tripOp (x v i).val (y v i).val q.2)) =
        ((k : ℂ)⁻¹ * (k : ℂ)⁻¹) • ∑ u : Fin k, ∑ v : Fin k, (c u i * c v i) •
          (epsQuad q • (tripOp (x u i).val (y u i).val q.1 * tripOp (x v i).val (y v i).val q.2)) := by
    calc
      epsQuad q •
        (((k : ℂ)⁻¹ • ∑ u : Fin k, c u i • tripOp (x u i).val (y u i).val q.1) *
         ((k : ℂ)⁻¹ • ∑ v : Fin k, c v i • tripOp (x v i).val (y v i).val q.2))
      _ = ((k : ℂ)⁻¹ * (k : ℂ)⁻¹) • (epsQuad q •
          ((∑ u : Fin k, c u i • tripOp (x u i).val (y u i).val q.1) *
           (∑ v : Fin k, c v i • tripOp (x v i).val (y v i).val q.2))) := by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul]
        congr 1; ring
      _ = ((k : ℂ)⁻¹ * (k : ℂ)⁻¹) • ∑ u : Fin k, ∑ v : Fin k, (c u i * c v i) •
          (epsQuad q • (tripOp (x u i).val (y u i).val q.1 * tripOp (x v i).val (y v i).val q.2)) := by
        congr 1
        rw [Finset.sum_mul, Finset.smul_sum]
        refine sum_congr rfl (fun u _ => ?_)
        rw [Finset.mul_sum, Finset.smul_sum]
        refine sum_congr rfl (fun v _ => ?_)
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul]
        congr 1; ring
  simp_rw [hinner]
  rw [← Finset.smul_sum, smul_smul, ← mul_assoc]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl (fun u _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun v _ => ?_)
  rw [Finset.smul_sum]

/-- Synthesis of `cop` on any fixed `k`-block average of triplet families. -/
theorem cop_block_synth {D : Bundle Δ} (k : ℕ)
    (x y : Fin k → D.Loc r) (c : Fin k → D.Scalars) (hc : ∀ t, D.Bounded (c t)) :
    D.Synth r 2 (fun i =>
      cop (fun a => (k : ℂ)⁻¹ • ∑ t : Fin k, c t i • tripOp (x t i).val (y t i).val a)
          (fun q => (k : ℂ)⁻¹ • ∑ t : Fin k, refOp (x t i).val (y t i).val q)) := by
  have htr (u v w : Fin k) : D.Synth r 2 (fun i =>
      (c u i * c v i) • ∑ q : Quad,
        tripOp (x u i).val (y u i).val q.1 * tripOp (x v i).val (y v i).val q.2 *
          dag (refOp (x w i).val (y w i).val q)) :=
    (cop_trip_triple_synth (x u) (y u) (x v) (y v) (x w) (y w)).smul ((hc u).mul (hc v))
  have hsum := (Bundle.Synth.sum (fun u : Fin k => Bundle.Synth.sum (fun v : Fin k =>
      Bundle.Synth.sum (fun w : Fin k => htr u v w)))).const ((k : ℂ)⁻¹ * (k : ℂ)⁻¹ * (k : ℂ)⁻¹)
  convert hsum using 1
  funext i
  simp only [Pi.smul_apply, Finset.sum_apply]
  unfold cop
  have hkstar : star ((k : ℂ)⁻¹) = (k : ℂ)⁻¹ := by simp
  have hinner (q : Quad) :
      ((k : ℂ)⁻¹ • ∑ u : Fin k, c u i • tripOp (x u i).val (y u i).val q.1) *
      ((k : ℂ)⁻¹ • ∑ v : Fin k, c v i • tripOp (x v i).val (y v i).val q.2) *
      dag ((k : ℂ)⁻¹ • ∑ w : Fin k, refOp (x w i).val (y w i).val q) =
        ((k : ℂ)⁻¹ * (k : ℂ)⁻¹ * (k : ℂ)⁻¹) •
          ∑ u : Fin k, ∑ v : Fin k, ∑ w : Fin k, (c u i * c v i) •
            (tripOp (x u i).val (y u i).val q.1 * tripOp (x v i).val (y v i).val q.2 *
              dag (refOp (x w i).val (y w i).val q)) := by
    calc
      ((k : ℂ)⁻¹ • ∑ u : Fin k, c u i • tripOp (x u i).val (y u i).val q.1) *
      ((k : ℂ)⁻¹ • ∑ v : Fin k, c v i • tripOp (x v i).val (y v i).val q.2) *
      dag ((k : ℂ)⁻¹ • ∑ w : Fin k, refOp (x w i).val (y w i).val q)
      _ = ((k : ℂ)⁻¹ * (k : ℂ)⁻¹ * (k : ℂ)⁻¹) •
          ((∑ u : Fin k, c u i • tripOp (x u i).val (y u i).val q.1) *
           (∑ v : Fin k, c v i • tripOp (x v i).val (y v i).val q.2) *
           (∑ w : Fin k, dag (refOp (x w i).val (y w i).val q))) := by
        simp only [dag_smul, hkstar, dag_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
        congr 1; ring
      _ = ((k : ℂ)⁻¹ * (k : ℂ)⁻¹ * (k : ℂ)⁻¹) •
          ∑ u : Fin k, ∑ v : Fin k, ∑ w : Fin k, (c u i * c v i) •
            (tripOp (x u i).val (y u i).val q.1 * tripOp (x v i).val (y v i).val q.2 *
              dag (refOp (x w i).val (y w i).val q)) := by
        congr 1
        rw [Finset.sum_mul, Finset.sum_mul]
        refine sum_congr rfl (fun u _ => ?_)
        have hstep :
            (c u i • tripOp (x u i).val (y u i).val q.1 *
              ∑ v : Fin k, c v i • tripOp (x v i).val (y v i).val q.2) =
            ∑ v : Fin k, c u i • tripOp (x u i).val (y u i).val q.1 *
              (c v i • tripOp (x v i).val (y v i).val q.2) :=
          Finset.mul_sum _ _ _
        rw [hstep, Finset.sum_mul]
        refine sum_congr rfl (fun v _ => ?_)
        rw [Finset.mul_sum]
        refine sum_congr rfl (fun w _ => ?_)
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc]
  simp_rw [hinner]
  rw [← Finset.smul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl (fun u _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun v _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun w _ => ?_)
  rw [Finset.smul_sum]

#print axioms detOp_block_synth
#print axioms cop_block_synth
end Hubbard.GraphPair.Reflect.Extended.Triplet
