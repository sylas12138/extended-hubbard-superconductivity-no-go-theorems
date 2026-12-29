module
public import NoGo.PhysicalLocalAlgebra
public import NoGo.LocalityQuasi
public import NoGo.SpinResponseTorus
public import NoGo.WardBridgeLie
public import NoGo.FockSectorNorm
public import Mathlib.Analysis.Calculus.MeanValue
@[expose] public section
noncomputable section
namespace Hubbard.Ward.Locality.PhysicalGauge
open Hubbard.Ward Hubbard.Ward.Geometry Hubbard.Ward.Torus Hubbard.Ward.Spectral Hubbard.Ward.SpinResponse
open Hubbard.GraphPair Hubbard.GraphPair.Reflect Matrix Finset
open scoped ContDiff Matrix.Norms.L2Operator MatrixOrder ComplexOrder

-- On three complex coordinates, the same Lie-algebra generator extends holomorphically.
def cLie (z : Fin 3 → ℂ) : M₂ := z 0 • ax + z 1 • ay + z 2 • az

def cLieCLM : (Fin 3 → ℂ) →L[ℂ] M₂ :=
  ({ toFun := cLie
     map_add' := fun x y => by simp only [cLie, Pi.add_apply, add_smul]; abel
     map_smul' := fun c x => by simp only [cLie, Pi.smul_apply, smul_eq_mul,
        smul_add, smul_smul, RingHom.id_apply] } : (Fin 3 → ℂ) →ₗ[ℂ] M₂).toContinuousLinearMap

theorem cLie_real (x : Fin 3 → ℝ) : cLie (ofRealVec x) = su2 x := by
  simp [cLie, su2, ofRealVec, Complex.coe_smul]

def matPlus (z : Fin 3 → ℂ) : M₂ := NormedSpace.exp (cLie z) - 1
def matMinus (z : Fin 3 → ℂ) : M₂ := NormedSpace.exp (-cLie z) - 1

theorem matPlus_holo : ContDiff ℂ ∞ matPlus := by
  have h : ContDiff ℂ ∞ (fun z : Fin 3 → ℂ => cLie z) := cLieCLM.contDiff
  refine (contDiff_iff_contDiffAt.mpr (fun z => ?_)).sub contDiff_const
  exact (NormedSpace.exp_analytic (𝕂 := ℂ) (cLie z)).contDiffAt.comp z h.contDiffAt

theorem matMinus_holo : ContDiff ℂ ∞ matMinus := by
  have h : ContDiff ℂ ∞ (fun z : Fin 3 → ℂ => -cLie z) := cLieCLM.contDiff.neg
  refine (contDiff_iff_contDiffAt.mpr (fun z => ?_)).sub contDiff_const
  exact (NormedSpace.exp_analytic (𝕂 := ℂ) (-cLie z)).contDiffAt.comp z h.contDiffAt

theorem matPlus_zero : matPlus 0 = 0 := by simp [matPlus, cLie]
theorem matMinus_zero : matMinus 0 = 0 := by simp [matMinus, cLie]

theorem matMinus_real (x : Fin 3 → ℝ) : matMinus (ofRealVec x) = (matPlus (ofRealVec x))ᴴ := by
  rw [matMinus, matPlus, cLie_real, conjTranspose_sub, conjTranspose_one,
    ← Matrix.star_eq_conjTranspose, star_exp, su2_star]

-- Compactness is used exclusively on the fixed three-coordinate input, never on Fock space.
theorem compact_slope {f : (Fin 3 → ℂ) → M₂} (hf : ContDiff ℂ ∞ f) (h0 : f 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Fin 3 → ℂ, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      (∀ j, ‖z j‖ ≤ r) → ‖f z‖ ≤ C * r := by
  let B := Metric.closedBall (0 : Fin 3 → ℂ) 1
  have hc : Continuous (fun z => ‖fderiv ℂ f z‖) :=
    (hf.continuous_fderiv (by simp)).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin 3 → ℂ) 1).bddAbove_image hc.continuousOn
  let C := max M 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, hC, fun z r hr hr1 hz => ?_⟩
  have hzn : ‖z‖ ≤ r := (pi_norm_le_iff_of_nonneg hr).2 hz
  have hzB : z ∈ B := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hzn.trans hr1
  have hoB : (0 : Fin 3 → ℂ) ∈ B := by simp [B]
  have hv := (convex_closedBall (0 : Fin 3 → ℂ) 1).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℂ) (f := f) (C := C) (fun x _ => hf.differentiable (by simp) x)
      (fun x hx => (hM ⟨x,hx,rfl⟩).trans (le_max_left _ _)) hoB hzB
  simp only [h0,sub_zero] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left hzn hC.le)

section Actual
variable {N L : ℕ} {Gph : Graph N} [NeZero L] {b : ℝ}
variable (H : TorusHubbard N Gph L b) (P : Finset (Mode Gph) → Prop) [DecidablePred P]
variable (hP : SpinSector Gph P) (β : ℝ)

abbrev FOp := Spectral.Op (SecConfig Gph P)

-- Same sector CAR algebra as the already checked PhysicalLocalAlgebra, no extra axiom.
def physLA : LocalAlgebra (Cell L) (SecConfig Gph P) :=
  sectorLocalAlgebra H.σ P 1 hP

private theorem adjointBy_one_aux (X : FOp P) : adjointBy 1 X = X := by
  simp [adjointBy, Unitary.conjStarAlgAut_apply]

theorem hop_local {S : Finset (Cell L)} {j k : Cell L} (hj : j ∈ S) (hk : k ∈ S) (M : M₂) :
    hopMat P (H.σ j) (H.σ k) M ∈ (physLA H P hP).alg S := by
  unfold hopMat
  refine ((physLA H P hP).alg S).sum_mem fun a _ => ?_
  refine ((physLA H P hP).alg S).sum_mem fun c _ => ?_
  apply ((physLA H P hP).alg S).smul_mem
  have hh := sectorBilinear_mem H.σ P (1 : unitary (FOp P)) hP
    (a := (H.σ j,a)) (b := (H.σ k,c)) (by simpa using hj) (by simpa using hk)
  simpa [physLA, sectorBilinear,adjointBy_one_aux] using hh

theorem chargePair_local {S : Finset (Cell L)} {j k : Cell L} (hj : j ∈ S) (hk : k ∈ S) :
    toMat P (centeredCharge (H.σ j)*centeredCharge (H.σ k)) ∈ (physLA H P hP).alg S := by
  have hh := sectorChargeProduct_mem H.σ P (1 : unitary (FOp P)) hP
    (i := H.σ j) (j := H.σ k) (by simpa using hj) (by simpa using hk)
  simpa [physLA,adjointBy_one_aux] using hh

theorem chargePair_herm (j k : Cell L) :
    (toMat P (centeredCharge (H.σ j)*centeredCharge (H.σ k))).IsHermitian := by
  have hcomm : centeredCharge (H.σ j)*centeredCharge (H.σ k) =
      centeredCharge (H.σ k)*centeredCharge (H.σ j) := by
    apply LinearMap.ext; intro ψ; funext S
    simp only [mul_apply_eq_comp,centeredCharge_apply]
    ring
  apply toMat_isHermitian P
  intro x y
  rw [mul_apply_eq_comp,charge_adjoint,charge_adjoint,← mul_apply_eq_comp,← hcomm]

-- A uniform bound on each compressed charge product, independent of volume.
theorem chargeMat_norm (j : Cell L) : ‖toMat P (centeredCharge (H.σ j))‖ ≤ 1 := by
  change ‖restrict P (centeredCharge (H.σ j))‖ ≤ 1
  exact norm_restrict_centeredCharge _

include hP in
theorem chargePair_norm (j k : Cell L) :
    ‖toMat P (centeredCharge (H.σ j)*centeredCharge (H.σ k))‖ ≤ 1 := by
  rw [toMat_mul (preservesSec_centeredCharge hP _)]
  exact (norm_mul_le _ _).trans (by
    calc _ ≤ 1*1 := mul_le_mul (chargeMat_norm H P j) (chargeMat_norm H P k) (norm_nonneg _) zero_le_one
         _ = 1 := by ring)

-- Complex-linear hopping; reverse matrix is conjugate transpose on real SU(2) fields.
def hopCLM (j k : Site Gph) : M₂ →L[ℂ] FOp P :=
  ({toFun := hopMat P j k, map_add' := hopMat_add P j k,
    map_smul' := hopMat_smul P j k} : M₂ →ₗ[ℂ] FOp P).toContinuousLinearMap

theorem hop_adjoint (j k : Site Gph) (M : M₂) :
    (hopMat P j k M)ᴴ = hopMat P k j Mᴴ := by
  simp only [hopMat,conjTranspose_sum,conjTranspose_smul,toMat_conjTranspose_cre_ann,conjTranspose_apply]
  rw [Finset.sum_comm]

theorem norm_hop (j k : Site Gph) (M : M₂) : ‖hopMat P j k M‖ ≤ 4 * ‖M‖ := by
  unfold hopMat
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a : Spin, ‖∑ c : Spin, M a c • toMat P (cre (j,a)*ann (k,c))‖
      ≤ ∑ _a : Spin, ∑ _c : Spin, ‖M‖ := by
        refine Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
        rw [norm_smul]
        exact (mul_le_mul (Matrix.norm_apply_le_l2_opNorm M a c)
             (norm_toMat_cre_ann_le_one P _ _) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

def bondSupp (e : Bond L) : Finset (Cell L) := {(Torus.G L).tail e,(Torus.G L).head e}

def hopPhysical (e : Bond L) (M N : M₂) : FOp P :=
  (-β) • (star (H.κ e) • hopMat P (H.σ ((Torus.G L).tail e)) (H.σ ((Torus.G L).head e)) M +
    H.κ e • hopMat P (H.σ ((Torus.G L).head e)) (H.σ ((Torus.G L).tail e)) N)

theorem hopPhysical_mem (e : Bond L) (M N : M₂) :
    hopPhysical H P β e M N ∈ (physLA H P hP).alg (bondSupp e) := by
  unfold hopPhysical
  have h₁ := hop_local H P hP (S:=bondSupp e) (j:=(Torus.G L).tail e) (k:=(Torus.G L).head e) (by simp [bondSupp]) (by simp [bondSupp]) M
  have h₂ := hop_local H P hP (S:=bondSupp e) (j:=(Torus.G L).head e) (k:=(Torus.G L).tail e) (by simp [bondSupp]) (by simp [bondSupp]) N
  rw [← Complex.coe_smul]
  apply ((physLA H P hP).alg (bondSupp e)).smul_mem
  exact ((physLA H P hP).alg (bondSupp e)).add_mem
    (((physLA H P hP).alg (bondSupp e)).smul_mem h₁ _)
    (((physLA H P hP).alg (bondSupp e)).smul_mem h₂ _)

theorem hopPhysical_real (e : Bond L) (M : M₂) :
    hopPhysical H P β e M Mᴴ = (-β) • (edgeBlock (Torus.G L) H.σ H.κ P e M + (edgeBlock (Torus.G L) H.σ H.κ P e M)ᴴ) := by
  simp [hopPhysical,edgeBlock,conjTranspose_smul,hop_adjoint]

theorem hopPhysical_herm (e : Bond L) (M : M₂) : (hopPhysical H P β e M Mᴴ).IsHermitian := by
  rw [hopPhysical_real]
  simp [Matrix.IsHermitian,conjTranspose_smul,conjTranspose_add,add_comm]

def gaugeDelta (e : Bond L) (z : Fin 3 → ℂ) : FOp P := hopPhysical H P β e (matPlus z) (matMinus z)

theorem gaugeDelta_holo (e : Bond L) : ContDiff ℂ ∞ (gaugeDelta H P β e) := by
  have hm : ContDiff ℂ ∞ (fun z => hopMat P (H.σ ((Torus.G L).tail e)) (H.σ ((Torus.G L).head e)) (matPlus z)) :=
    (hopCLM P _ _).contDiff.comp matPlus_holo
  have hn : ContDiff ℂ ∞ (fun z => hopMat P (H.σ ((Torus.G L).head e)) (H.σ ((Torus.G L).tail e)) (matMinus z)) :=
    (hopCLM P _ _).contDiff.comp matMinus_holo
  have hh := ((hm.const_smul (star (H.κ e))).add (hn.const_smul (H.κ e))).const_smul ((-β : ℝ) : ℂ)
  unfold gaugeDelta hopPhysical
  simpa only [Complex.coe_smul] using hh

theorem gaugeDelta_zero (e : Bond L) : gaugeDelta H P β e 0 = 0 := by simp [gaugeDelta,hopPhysical,matPlus_zero,matMinus_zero,hopMat]

theorem gaugeDelta_herm (e : Bond L) (x : Fin 3 → ℝ) : (gaugeDelta H P β e (ofRealVec x)).IsHermitian := by
  rw [gaugeDelta,matMinus_real]; exact hopPhysical_herm H P β e _

theorem gaugeDelta_local (e : Bond L) (z : Fin 3 → ℂ) :
    gaugeDelta H P β e z ∈ (physLA H P hP).alg (bondSupp e) := hopPhysical_mem H P hP β e _ _


-- Base terms at zero link field. Zero coefficients get empty support, so finite range
-- is a consequence of W's microscopic range rather than an artificial range assumption.
def densitySupp (q : Cell L × Cell L) : Finset (Cell L) :=
  if H.W (H.σ q.1) (H.σ q.2) = 0 then ∅ else {q.1,q.2}

def densityTerm (q : Cell L × Cell L) : FOp P :=
  (-β) • (( (H.W (H.σ q.1) (H.σ q.2)/2 : ℝ) : ℂ) •
    toMat P (centeredCharge (H.σ q.1) * centeredCharge (H.σ q.2)))

theorem densityTerm_mem (q : Cell L × Cell L) :
    densityTerm H P β q ∈ (physLA H P hP).alg (densitySupp H q) := by
  by_cases h : H.W (H.σ q.1) (H.σ q.2)=0
  · simp [densityTerm,h]
  · rw [densitySupp,if_neg h]
    unfold densityTerm
    rw [← Complex.coe_smul]
    apply ((physLA H P hP).alg {q.1,q.2}).smul_mem
    apply ((physLA H P hP).alg {q.1,q.2}).smul_mem
    exact chargePair_local H P hP (S:={q.1,q.2}) (j:=q.1) (k:=q.2) (by simp) (by simp)

theorem densityTerm_herm (q : Cell L × Cell L) : (densityTerm H P β q).IsHermitian := by
  unfold densityTerm Matrix.IsHermitian
  rw [conjTranspose_smul,conjTranspose_smul,(chargePair_herm H P q.1 q.2).eq]
  simp

def physicalBase : LocalHam (physLA H P hP) where
  Λ := Sum (Bond L) (Cell L × Cell L)
  supp := fun q => match q with
    | .inl e => bondSupp e
    | .inr z => densitySupp H z
  h := fun q => match q with
    | .inl e => hopPhysical H P β e 1 1
    | .inr z => densityTerm H P β z
  herm := fun q => match q with
    | .inl e => by simpa using hopPhysical_herm H P β e 1
    | .inr z => densityTerm_herm H P β z
  local_mem := fun q => match q with
    | .inl e => hopPhysical_mem H P hP β e 1 1
    | .inr z => densityTerm_mem H P hP β z

def physicalFamily : LocalGaugeFamily (torusGraph L) (physLA H P hP) (Bond L) 3 where
  base := physicalBase H P hP β
  edgeSupp := bondSupp
  anchor := fun e => e.1
  anchor_mem := fun e => by simp [bondSupp,Torus.G]
  Δ := gaugeDelta H P β
  Δ_zero := gaugeDelta_zero H P β
  Δ_holo := gaugeDelta_holo H P β
  Δ_local := gaugeDelta_local H P hP β
  Δ_herm := gaugeDelta_herm H P β

-- The physical family specializes exactly to the Hamiltonian used in the Ward theorem.
theorem physicalBase_eq : (physicalBase H P hP β).HFull = su2K (Torus.G L) H.σ H.κ H.W P β 1 := by
  unfold LocalHam.HFull LocalHam.HSub
  change (∑ q : Sum (Bond L) (Cell L × Cell L), (match q with
    | .inl e => hopPhysical H P β e 1 1
    | .inr z => densityTerm H P β z)) = _
  rw [Fintype.sum_sum_type]
  simp only []
  have hh : (∑ e : Bond L, hopPhysical H P β e 1 1) = (-β) • su2Hop (Torus.G L) H.σ H.κ P 1 := by
    rw [su2Hop,Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simpa using hopPhysical_real H P β e 1
  have hd : (∑ q : Cell L × Cell L, densityTerm H P β q) = (-β) • toMat P (densityInt H.W) := by
    rw [Fintype.sum_prod_type]
    simp only [densityTerm,densityInt,toMat_sum,toMat_smul,Finset.smul_sum]
    let f : Site Gph → Site Gph → FOp P := fun j k =>
      (-β) • (((H.W j k/2 : ℝ) : ℂ) • toMat P (centeredCharge j*centeredCharge k))
    change (∑ x : Cell L, ∑ y : Cell L, f (H.σ x) (H.σ y)) = ∑ j : Site Gph, ∑ k : Site Gph, f j k
    calc _ = ∑ x : Cell L, ∑ k : Site Gph, f (H.σ x) k :=
             Finset.sum_congr rfl fun x _ => Equiv.sum_comp H.σ (f (H.σ x))
         _ = _ := Equiv.sum_comp H.σ (fun j => ∑ k : Site Gph, f j k)
  rw [hh,hd,su2K,smul_add,add_comm]

theorem hopPhysical_add (e : Bond L) (A B C D : M₂) :
    hopPhysical H P β e (A+C) (B+D) = hopPhysical H P β e A B + hopPhysical H P β e C D := by
  simp only [hopPhysical,hopMat_add,smul_add]; abel

theorem physicalFamily_eq (θ : Lie (Bond L)) : (physicalFamily H P hP β).H θ = su2K (Torus.G L) H.σ H.κ H.W P β (linkExp θ) := by
  rw [LocalGaugeFamily.H]
  change (physicalBase H P hP β).HFull + ∑ e : Bond L, gaugeDelta H P β e (ofRealVec (θ e)) = _
  rw [physicalBase_eq]
  simp only [su2K,smul_add]
  rw [add_assoc]
  congr 1
  simp only [su2Hop,Finset.smul_sum,Pi.one_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have ha := hopPhysical_real H P β e (1:M₂)
  have hb := hopPhysical_real H P β e (linkExp θ e)
  have hc := matMinus_real (θ e)
  have hd : matPlus (ofRealVec (θ e)) = linkExp θ e - 1 := by simp [matPlus,cLie_real,linkExp]
  rw [gaugeDelta,hc,hd,conjTranspose_sub,conjTranspose_one,← ha,← hb,← hopPhysical_add]
  simp only [conjTranspose_one]
  congr 1 <;> abel

theorem hopPhysical_norm (hβ : 0 ≤ β) (e : Bond L) (M N : M₂) :
    ‖hopPhysical H P β e M N‖ ≤ β * (4*b*‖M‖+4*b*‖N‖) := by
  unfold hopPhysical
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (neg_nonpos.mpr hβ),neg_neg]
  apply mul_le_mul_of_nonneg_left _ hβ
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_star]
  apply add_le_add <;> calc
    _ ≤ b*(4*_) := mul_le_mul (H.bound_κ e) (norm_hop P _ _ _) (norm_nonneg _) H.pos_b
    _ = _ := by ring

include hP in
theorem densityTerm_norm (hβ : 0 ≤ β) (q : Cell L × Cell L) :
    2 * ‖densityTerm H P β q‖ ≤ β * |H.W (H.σ q.1) (H.σ q.2)| := by
  unfold densityTerm
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonpos (neg_nonpos.mpr hβ),neg_neg,
    Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := chargePair_norm H P hP q.1 q.2
  calc _ ≤ 2*(β*(|H.W (H.σ q.1) (H.σ q.2)|/2*1)) := by gcongr
       _ = _ := by ring

-- A single dimension-independent Δ bound, with C selected solely from the fixed M₂ map.
theorem bothCompactSlope : ∃ C : ℝ, 0 < C ∧
    ∀ z : Fin 3 → ℂ, ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (∀ j, ‖z j‖ ≤ r) →
      ‖matPlus z‖ ≤ C*r ∧ ‖matMinus z‖ ≤ C*r := by
  obtain ⟨A,hA,ha⟩ := compact_slope matPlus_holo matPlus_zero
  obtain ⟨B,hB,hb⟩ := compact_slope matMinus_holo matMinus_zero
  exact ⟨max A B,hA.trans_le (le_max_left _ _),fun z r hr hr' hz =>
    ⟨(ha z r hr hr' hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr),
      (hb z r hr hr' hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr)⟩⟩

theorem gaugeDelta_bound (hβ : 0 ≤ β) {C : ℝ} (hC : 0 < C)
    (hS : ∀ z : Fin 3 → ℂ, ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (∀ j, ‖z j‖ ≤ r) →
      ‖matPlus z‖ ≤ C*r ∧ ‖matMinus z‖ ≤ C*r)
    (e : Bond L) (z : Fin 3 → ℂ) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (hz : ∀ j, ‖z j‖ ≤ r) :
    ‖gaugeDelta H P β e z‖ ≤ (8*β*b*C+1)*r := by
  unfold gaugeDelta
  have h₁ := hS z r hr hr' hz
  calc _ ≤ β*(4*b*‖matPlus z‖+4*b*‖matMinus z‖) := hopPhysical_norm H P β hβ e _ _
       _ ≤ β*(4*b*(C*r)+4*b*(C*r)) := by
         have hb4 : 0 ≤ 4*b := mul_nonneg (by norm_num) H.pos_b
         exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₁.1 hb4)
           (mul_le_mul_of_nonneg_left h₁.2 hb4)) hβ
       _ ≤ _ := by nlinarith


private theorem pair_diam {x y : Cell L} {R : ℕ} (hxy : (torusGraph L).dist x y ≤ R) :
    (torusGraph L).diam ({x,y}:Finset (Cell L)) ≤ R := by
  rw [(torusGraph L).diam_le_iff]
  intro u hu v hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · simp [(torusGraph L).dist_self]
  · exact hxy
  · rw [(torusGraph L).dist_symm]; exact hxy
  · simp [(torusGraph L).dist_self]

private theorem torusHead_deg (x : Cell L) :
    (Finset.univ.filter fun e : Bond L => (Torus.G L).head e = x).card ≤ 2 := by
  let S : Finset (Bond L) := Finset.univ.image (fun z : Bool => (x - Torus.step z,z))
  have hsub : (Finset.univ.filter fun e : Bond L => (Torus.G L).head e = x) ⊆ S := by
    intro ⟨v,z⟩ he
    have hv := (Finset.mem_filter.mp he).2
    change v + Torus.step z = x at hv
    refine Finset.mem_image.mpr ⟨z,Finset.mem_univ _,?_⟩
    simp [← hv]
  calc _ ≤ S.card := Finset.card_le_card hsub
       _ ≤ (Finset.univ : Finset Bool).card := Finset.card_image_le
       _ = 2 := by simp

private theorem torusTouch_deg (x : Cell L) :
    (Finset.univ.filter fun e : Bond L => x ∈ bondSupp e).card ≤ 4 := by
  let A := Finset.univ.filter fun e : Bond L => (Torus.G L).tail e = x
  let B := Finset.univ.filter fun e : Bond L => (Torus.G L).head e = x
  have hsub : (Finset.univ.filter fun e : Bond L => x ∈ bondSupp e) ⊆ A ∪ B := by
    intro e he
    have hh := (Finset.mem_filter.mp he).2
    simp only [bondSupp,Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with hh | hh
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.symm⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.symm⟩))
  calc _ ≤ (A ∪ B).card := Finset.card_le_card hsub
       _ ≤ A.card+B.card := Finset.card_union_le _ _
       _ ≤ 2+2 := Nat.add_le_add (torusBond_deg L x) (torusHead_deg x)
       _ = _ := by norm_num

private theorem baseHop_norm (hβ : 0 ≤ β) (e : Bond L) :
    2 * ‖hopPhysical H P β e 1 1‖ ≤ 16*β*b := by
  have h := hopPhysical_norm H P β hβ e 1 1
  simp only [norm_one] at h
  nlinarith

private theorem hop_site_strength (hβ : 0 ≤ β) (x : Cell L) :
    ∑ e ∈ Finset.univ.filter (fun e : Bond L => x ∈ bondSupp e), 2 * ‖hopPhysical H P β e 1 1‖ ≤ 64*β*b := by
  have hb := H.pos_b
  calc _ ≤ ∑ _e ∈ Finset.univ.filter (fun e : Bond L => x ∈ bondSupp e), (16*β*b) :=
        Finset.sum_le_sum fun e _ => baseHop_norm H P β hβ e
       _ = ((Finset.univ.filter fun e : Bond L => x ∈ bondSupp e).card : ℝ) * (16*β*b) := by simp [nsmul_eq_mul]
       _ ≤ 4 * (16*β*b) := mul_le_mul_of_nonneg_right (by exact_mod_cast torusTouch_deg x) (by positivity)
       _ = _ := by ring

private theorem densitySupp_subset (q : Cell L × Cell L) : densitySupp H q ⊆ {q.1,q.2} := by
  unfold densitySupp; split_ifs <;> simp

include hP in
private theorem density_site_strength (hβ : 0 ≤ β) {w : ℝ}
    (hrow : ∀ x : Cell L, ∑ y : Cell L, |H.W (H.σ x) (H.σ y)| ≤ w) (x : Cell L) :
    ∑ q ∈ Finset.univ.filter (fun q : Cell L × Cell L => x ∈ densitySupp H q),
      2 * ‖densityTerm H P β q‖ ≤ 2*β*w := by
  let f : Cell L × Cell L → ℝ := fun q => β * |H.W (H.σ q.1) (H.σ q.2)|
  have hf (q : Cell L × Cell L) : 0 ≤ f q := mul_nonneg hβ (abs_nonneg _)
  have hcol : ∑ y : Cell L, |H.W (H.σ y) (H.σ x)| ≤ w := by
    rw [show (∑ y : Cell L, |H.W (H.σ y) (H.σ x)|) = ∑ y : Cell L, |H.W (H.σ x) (H.σ y)| from
      Finset.sum_congr rfl (fun y _ => by rw [real_symm H.charge.isHermitian (H.σ y) (H.σ x)])]
    exact hrow x
  calc _ ≤ ∑ q ∈ Finset.univ.filter (fun q : Cell L × Cell L => x ∈ densitySupp H q), f q :=
      Finset.sum_le_sum fun q _ => densityTerm_norm H P hP β hβ q
    _ = ∑ q : Cell L × Cell L, if x ∈ densitySupp H q then f q else 0 := by rw [Finset.sum_filter]
    _ ≤ ∑ q : Cell L × Cell L, ((if q.1=x then f q else 0)+(if q.2=x then f q else 0)) := by
      refine Finset.sum_le_sum fun q _ => ?_
      by_cases hh : x ∈ densitySupp H q
      · have hpair := densitySupp_subset H q hh
        simp only [Finset.mem_insert,Finset.mem_singleton] at hpair
        rcases hpair with h | h
        · rw [if_pos hh,if_pos h.symm]; split_ifs <;> linarith [hf q]
        · rw [if_pos hh,if_pos h.symm]; split_ifs <;> linarith [hf q]
      · simp [hh]; split_ifs <;> linarith [hf q]
    _ = ∑ y : Cell L, β* |H.W (H.σ x) (H.σ y)| +
          ∑ y : Cell L, β* |H.W (H.σ y) (H.σ x)| := by
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Fintype.sum_prod_type,Finset.sum_eq_single x]
        · simp [f]
        · intro y _ hy; simp [hy]
        · simp
      · rw [Fintype.sum_prod_type_right,Finset.sum_eq_single x]
        · simp [f]
        · intro y _ hy; simp [hy]
        · simp
    _ ≤ β*w+β*w := by
      rw [← Finset.mul_sum,← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (hrow x) hβ) (mul_le_mul_of_nonneg_left hcol hβ)
    _ = _ := by ring

theorem physicalBase_bound {R : ℕ} (hR : 1 ≤ R) (hβ : 0 ≤ β) {w : ℝ} (hw : 0 ≤ w)
    (hRange : ∀ x y : Cell L, H.W (H.σ x) (H.σ y) ≠ 0 → (torusGraph L).dist x y ≤ R)
    (hrow : ∀ x : Cell L, ∑ y : Cell L, |H.W (H.σ x) (H.σ y)| ≤ w) :
    (physicalBase H P hP β).UniformBound (torusGraph L) R 2 (64*β*b+2*β*w) := by
  classical
  have hb := H.pos_b
  refine ⟨by positivity,by norm_num,?_,?_,?_⟩
  · intro q; cases q with
    | inl e => exact pair_diam ((torusBond_dist L e).trans hR)
    | inr z =>
      change (torusGraph L).diam (densitySupp H z) ≤ R
      unfold densitySupp
      split_ifs with h
      · simp [MetricGraph.diam]
      · exact pair_diam (hRange z.1 z.2 h)
  · intro q; cases q with
    | inl e => exact Finset.card_le_two
    | inr z => change (densitySupp H z).card ≤ 2
               exact (Finset.card_le_card (densitySupp_subset H z)).trans Finset.card_le_two
  · intro x
    change ∑ q ∈ Finset.univ.filter (fun q : Sum (Bond L) (Cell L × Cell L) =>
      x ∈ (match q with | .inl e => bondSupp e | .inr z => densitySupp H z)),
      2*‖(match q with | .inl e => hopPhysical H P β e 1 1 | .inr z => densityTerm H P β z)‖ ≤ _
    rw [Finset.sum_filter,Fintype.sum_sum_type]
    simpa only [Finset.sum_filter] using add_le_add (hop_site_strength H P β hβ x)
      (density_site_strength H P hP β hβ hrow x)

theorem physicalFamily_uniformBound {R : ℕ} (hR : 1 ≤ R) (hβ : 0 ≤ β) {w : ℝ} (hw : 0 ≤ w)
    (hRange : ∀ x y : Cell L, H.W (H.σ x) (H.σ y) ≠ 0 → (torusGraph L).dist x y ≤ R)
    (hrow : ∀ x : Cell L, ∑ y : Cell L, |H.W (H.σ x) (H.σ y)| ≤ w)
    {C : ℝ} (hC : 0 < C)
    (hS : ∀ z : Fin 3 → ℂ, ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (∀ j, ‖z j‖ ≤ r) →
      ‖matPlus z‖ ≤ C*r ∧ ‖matMinus z‖ ≤ C*r) :
    (physicalFamily H P hP β).UniformBound R 2 2 2 (64*β*b+2*β*w) 4 (8*β*b*C+1) := by
  refine ⟨physicalBase_bound H P hP β hR hβ hw hRange hrow,torusGraph_polyGrowth L,?_,?_,?_,?_,?_⟩
  · intro e; exact pair_diam ((torusBond_dist L e).trans hR)
  · intro e; exact Finset.card_le_two
  · intro x; exact torusBond_deg L x
  · have hb := H.pos_b; positivity
  · intro e z r hr hr' hz; exact gaugeDelta_bound H P β hβ hC hS e z r hr hr' hz


-- Conventional repulsive on-site Hubbard is an explicit specialization, not an extra
-- locality assumption: its density matrix has only the diagonal coefficient U.
theorem onsite_range_row (U : ℝ) (hU : 0 ≤ U)
    (hW : ∀ i j : Site Gph, H.W i j = if i=j then U else 0) :
    (∀ x y : Cell L, H.W (H.σ x) (H.σ y) ≠ 0 → (torusGraph L).dist x y ≤ 1) ∧
    (∀ x : Cell L, ∑ y : Cell L, |H.W (H.σ x) (H.σ y)| ≤ U) := by
  constructor
  · intro x y hn
    by_cases h : x=y
    · subst y; simp [(torusGraph L).dist_self]
    · have hh : H.σ x ≠ H.σ y := fun he => h (H.σ.injective he)
      exact (hn (by simp [hW,hh])).elim
  · intro x
    rw [Finset.sum_eq_single x]
    · simp [hW,abs_of_nonneg hU]
    · intro y _ hy
      have hh : H.σ x ≠ H.σ y := fun he => hy (H.σ.injective he).symm
      simp [hW,hh]
    · simp

#print axioms physicalFamily
#print axioms physicalFamily_eq
#print axioms physicalFamily_uniformBound
#print axioms onsite_range_row
end Actual
end Hubbard.Ward.Locality.PhysicalGauge
