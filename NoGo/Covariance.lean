module
public import NoGo.Moment
public import NoGo.SpinComm
public import NoGo.Tensor
@[expose] public section

/-! # The rotation acts on the physical composite operators

No hypothesis of spin covariance is left to the caller. The representation
is derived from the spinful Fock-space action, with a common spin rotation
on all the orbitals in the segment. -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended
open Matrix Finset Rotation
open scoped ComplexOrder
variable {Δ p m : ℕ} {G : Graph Δ}

def Frame.matrix (S : Frame) : Mat Spin := Matrix.of S.entry

lemma Frame.columns (S : Frame) : S.matrixᴴ * S.matrix = 1 := by
  ext i j : 1
  simp only [Frame.matrix,Matrix.mul_apply,conjTranspose_apply,of_apply,Matrix.one_apply,S.column]

lemma Frame.det (S : Frame) : S.matrix.det = 1 := by
  rw [det_fin_two]
  simp only [Frame.matrix,of_apply,Frame.entry,one_ne_zero,ite_true,ite_false]
  linear_combination S.norm_eq

variable {S : Frame} {W : Op G}
def twist (f : Orbital G) (s : Spin) : Op G :=
  ∑ j, star (f j) • ((checker j:ℂ) • cre (j,s))

def bilinear (f : Orbital G) (i : Index) : Op G := twist f i.1 * packet f i.2

def raw (f : Fin p → Orbital G) (i : Indices p) : Op G :=
  (List.ofFn (fun a => bilinear (f a) (i a))).prod

lemma raw_low (f : Fin p → Orbital G) : raw f (lowest p) = spinWord f := rfl

lemma raw_succ (f : Fin (p+1) → Orbital G) (i : Indices (p+1)) :
    raw f i = bilinear (f 0) (i 0) *
      raw (fun a : Fin p => f a.succ) (fun a => i a.succ) := by
  simp only [raw,List.ofFn_succ,List.prod_cons]

lemma packet_rotate (h : Implements (spin G) S.matrix W) (f : Orbital G) (s : Spin) :
    packet f s * W = ∑ t, S.entry s t • (W * packet f t) := by
  simp only [packet,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    h.ann_rotate,Finset.smul_sum,Frame.matrix,Matrix.of_apply,smul_smul]
  rw [sum_comm]
  refine sum_congr rfl (fun t _ => sum_congr rfl (fun j _ => ?_))
  rw [mul_comm (f j)]

lemma twist_rotate (h : Implements (spin G) S.matrix W) (f : Orbital G) (s : Spin) :
    twist f s * W = ∑ t, star (S.entry s t) • (W * twist f t) := by
  simp only [twist,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    h.cre_rotate,Finset.smul_sum,Frame.matrix,Matrix.of_apply,smul_smul]
  rw [sum_comm]
  refine sum_congr rfl (fun t _ => sum_congr rfl (fun j _ => ?_))
  congr 1
  ring

lemma bilinear_rotate (h : Implements (spin G) S.matrix W) (f : Orbital G) (i : Index) :
    bilinear f i * W = ∑ j, component S i j • (W * bilinear f j) := by
  rw [bilinear,mul_assoc,packet_rotate h,Fintype.sum_prod_type]
  simp only [Finset.mul_sum,mul_smul_comm,← mul_assoc,twist_rotate h,Finset.sum_mul,
    smul_mul_assoc,Finset.smul_sum,smul_smul,component,bilinear]
  rw [sum_comm]
  refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
  rw [mul_comm (S.entry i.2 b)]

lemma sum_indices {β : Type} [AddCommMonoid β] (f : Indices (p+1) → β) :
    (∑ j, f j) = ∑ j : Index, ∑ k : Indices p, f (Fin.cons j k) := by
  rw [← Fintype.sum_prod_type' (f:=fun (j : Index) (k : Indices p) => f (Fin.cons j k))]
  exact ((Fin.consEquiv (fun _ : Fin (p+1) => Index)).sum_comp f).symm

lemma coeff_succ (S : Frame) (i j : Indices (p+1)) :
    coeff S i j = component S (i 0) (j 0) *
      coeff S (fun a : Fin p => i a.succ) (fun a => j a.succ) := by
  simp only [coeff,Fin.prod_univ_succ]

theorem raw_rotate (h : Implements (spin G) S.matrix W) (f : Fin p → Orbital G)
    (i : Indices p) : raw f i * W = ∑ j, coeff S i j • (W * raw f j) := by
  induction p with
  | zero => simp [raw,coeff,Indices]
  | succ p ih =>
    rw [raw_succ,mul_assoc,ih,sum_indices (fun j => coeff S i j • (W * raw f j))]
    simp only [Finset.mul_sum,mul_smul_comm,← mul_assoc,bilinear_rotate h,
      Finset.sum_mul,smul_mul_assoc,Finset.smul_sum,smul_smul,raw_succ,
      coeff_succ,Fin.cons_zero,Fin.cons_succ]
    rw [sum_comm]
    refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
    rw [mul_comm (coeff S _ b)]

/-- This identity does not require different orbitals or distinct sites. -/
lemma signal_one (f : Orbital G) :
    channel f f = ∑ i, ∑ j, (f i * f j) • singletBond i j := by
  have hs (i j : Site G) :
      singletBond i j = (1/2:ℂ) • (ann (j,1)*ann (i,0) + ann (i,1)*ann (j,0)) := by
    rw [singletBond,swap_ann_ann (j,0) (i,1),sub_neg_eq_add]
  have hf : channel f f = ∑ i, ∑ j, (f i * f j) • (ann (j,1) * ann (i,0)) := by
    simp only [channel,packet,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
      Finset.smul_sum,smul_smul]
  have hh : channel f f = ∑ i, ∑ j, (f i * f j) • (ann (i,1) * ann (j,0)) := by
    rw [hf,sum_comm]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    rw [mul_comm (f j)]
  have he (i j : Site G) (A : Op G) : (f i * f j) • ((1/2:ℂ) • A) =
      (1/2:ℂ) • ((f i * f j) • A) := smul_comm _ _ _
  simp only [hs,he,smul_add,sum_add_distrib,← Finset.smul_sum]
  rw [← hf,← hh]
  module

theorem signal_invariant (h : Implements (spin G) S.matrix W) (f : Fin p → Orbital G) :
    Commute (signal f) W := by
  induction p with
  | zero => simp [signal,channelWord]
  | succ p ih =>
    unfold signal
    rw [channelWord_succ,signal_one]
    exact (Commute.sum_left _ _ _ (fun i _ => Commute.sum_left _ _ _ (fun j _ =>
      (h.singlet_comm S.det i j).smul_left _))).mul_left (ih _)


def segment (f : Fin m → Fin p → Orbital G) (c : Fin m → ℂ) :=
  average (fun i => c i • signal (f i))

def moment (f : Fin m → Fin p → Orbital G) (j : Indices p) :=
  average (fun i => raw (f i) j)

def expect (A : Op G) (z : State G) := overlap z (A z)

def means (f : Fin m → Fin p → Orbital G) (z : State G) (j : Indices p) :=
  expect (moment f j) z

def tensorNorm (f : Fin m → Fin p → Orbital G) (z : State G) : ℝ :=
  ∑ j, ‖means f z j‖^2

lemma segment_comm (h : Implements (spin G) S.matrix W) (f : Fin m → Fin p → Orbital G)
    (c : Fin m → ℂ) : Commute (segment f c) W :=
  (Commute.sum_left _ _ _ (fun i _ => (signal_invariant h (f i)).smul_left (c i))).smul_left _

lemma segment_expect (h : Implements (spin G) S.matrix W) (f : Fin m → Fin p → Orbital G)
    (c : Fin m → ℂ) (z : State G) :
    expect (segment f c) (W z) = expect (segment f c) z := by
  have he : segment f c (W z) = W (segment f c z) := DFunLike.congr_fun (segment_comm h f c).eq z
  rw [expect,expect,he,h.unitary]

lemma moment_rotate (h : Implements (spin G) S.matrix W) (f : Fin m → Fin p → Orbital G)
    (i : Indices p) :
    moment f i * W = ∑ j, coeff S i j • (W * moment f j) := by
  simp only [moment,average,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    raw_rotate h,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => sum_congr rfl (fun k _ => ?_))
  rw [mul_comm (coeff S i j)]

lemma means_turn (h : Implements (spin G) S.matrix W) (f : Fin m → Fin p → Orbital G)
    (z : State G) : means f (W z) = turn S (means f z) := by
  funext i
  have he : moment f i (W z) = (∑ j, coeff S i j • (W * moment f j)) z :=
    DFunLike.congr_fun (moment_rotate h f i) z
  simp only [means,expect,turn,he,LinearMap.sum_apply,LinearMap.smul_apply,mul_apply_eq_comp,
    ov_sum,ov_smul,h.unitary _ _]

/-- Simultaneous preservation of physical excess, charged signal and full
    squared tensor norm, with a zero mean for the component used in §4. -/
theorem center_tensor (hp : 0 < p) (f : Fin m → Fin p → Orbital G)
    (c : Fin m → ℂ) (K : Mat (Site G)) (V : Matrix (Site G) (Site G) ℝ)
    (x z : State G) :
    ∃ z' : State G, overlap z' z' = overlap z z ∧ deltaE K V x z' = deltaE K V x z ∧
      expect (segment f c) z' = expect (segment f c) z ∧ tensorNorm f z' = tensorNorm f z ∧
      means f z' (lowest p) = 0 := by
  obtain ⟨S,hS⟩ := tensor_root hp (means f z)
  obtain ⟨W,_,h,_,_,_⟩ := spin_rotation G S.columns
  refine ⟨W z,h.unitary _ _,h.delta K V x z,segment_expect h f c z,?_,?_⟩
  · unfold tensorNorm
    rw [means_turn h]
    exact turn_norm S _
  · rw [means_turn h,hS]

end Hubbard.GraphPair.Reflect.Extended
