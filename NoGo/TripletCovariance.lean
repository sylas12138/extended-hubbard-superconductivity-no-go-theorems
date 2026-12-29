module
public import NoGo.TripletMoment
@[expose] public section

/-!
# Spin covariance and the actual rotated state

An adjoint bilinear carries the original four-component representation
after swapping the two spin indices.  This avoids a Clebsch–Gordan basis
for product words of arbitrary length and sign pattern.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Matrix Finset Rotation
open scoped ComplexOrder
variable {Δ p m : ℕ} {G : Graph Δ} {S : Frame} {W A B : Op G}

lemma dag_rotate (h : IsUnitary W) (he : A * W = W * B) :
    dag A * W = W * dag B := by
  apply LinearMap.ext
  intro z
  have ho (y : State G) : overlap y ((dag A * W) z) = overlap y ((W * dag B) z) := by
    obtain ⟨x,rfl⟩ := h.onto y
    have h' : A (W x) = W (B x) := DFunLike.congr_fun he x
    rw [mul_apply_eq_comp,← dag_ov,h',mul_apply_eq_comp,h,h,dag_ov]
  by_contra hn
  have hn' := dotR_pos (sub_ne_zero.mpr hn)
  rw [dotR,ov_sub,ho,sub_self] at hn'
  exact lt_irrefl _ hn'

lemma adj_comm (h : IsUnitary W) (he : Commute A W) (s : Bool) : Commute (adj s A) W := by
  cases s
  · exact he
  · exact dag_rotate h he.eq

variable {J K : Type} [Fintype J] [Fintype K]

/-- A covariant family, with the coefficient matrix written on the left. -/
def Cov (W : Op G) (U : J → J → ℂ) (A : J → Op G) : Prop :=
  ∀ i, A i * W = ∑ j, U i j • (W * A j)

variable {U : J → J → ℂ} {V : K → K → ℂ} {X : J → Op G} {Y : K → Op G}

lemma Cov.star (hx : Cov W U X) (hw : IsUnitary W) :
    Cov W (fun i j => star (U i j)) (fun i => dag (X i)) := by
  intro i
  have he : X i * W = W * ∑ j, U i j • X j := by
    rw [hx i,Finset.mul_sum]
    simp only [mul_smul_comm]
  simpa only [dag_sum,dag_smul,Finset.mul_sum,mul_smul_comm] using dag_rotate hw he

def prodCoeff (U : J → J → ℂ) (V : K → K → ℂ) (i j : J × K) := U i.1 j.1 * V i.2 j.2

lemma Cov.mul (hx : Cov W U X) (hy : Cov W V Y) :
    Cov W (prodCoeff U V) (fun i => X i.1 * Y i.2) := by
  intro i
  rw [mul_assoc,hy i.2,Fintype.sum_prod_type]
  simp only [Finset.mul_sum,mul_smul_comm,← mul_assoc,hx _,Finset.sum_mul,smul_mul_assoc,
    Finset.smul_sum,smul_smul,prodCoeff]
  rw [sum_comm]
  exact sum_congr rfl (fun j _ => sum_congr rfl (fun k _ => by rw [mul_comm (V _ _)]))

lemma Cov.scale (hx : Cov W U X) (c : ℂ) : Cov W U (fun i => c • X i) := by
  intro i
  rw [smul_mul_assoc,hx i,Finset.smul_sum]
  exact sum_congr rfl (fun j _ => by rw [mul_smul_comm,smul_comm c])

lemma Cov.add {Y : J → Op G} (hx : Cov W U X) (hy : Cov W U Y) :
    Cov W U (fun i => X i + Y i) := by
  intro i
  rw [add_mul,hx i,hy i]
  simp only [mul_add,smul_add,sum_add_distrib]

lemma cov_avg {A : Fin m → J → Op G} (h : ∀ a, Cov W U (A a)) :
    Cov W U (fun i => average (fun a => A a i)) := by
  intro i
  simp only [average,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    fun a => h a i,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  exact sum_congr rfl (fun j _ => sum_congr rfl (fun k _ => by rw [mul_comm (U _ _)]))

def act (U : J → J → ℂ) (v : J → ℂ) (i : J) := ∑ j, U i j * v j

lemma Cov.mean (hx : Cov W U X) (hw : IsUnitary W) (z : State G) :
    (fun i => expect (X i) (W z)) = act U (fun i => expect (X i) z) := by
  funext i
  have he : X i (W z) = (∑ j, U i j • (W * X j)) z := DFunLike.congr_fun (hx i) z
  simp only [expect,act,he,LinearMap.sum_apply,LinearMap.smul_apply,mul_apply_eq_comp,
    ov_sum,ov_smul,hw _ _]

lemma expect_rotate (hw : IsUnitary W) (he : Commute A W) (z : State G) :
    expect A (W z) = expect A z := by
  have ha : A (W z) = W (A z) := DFunLike.congr_fun he.eq z
  rw [expect,expect,ha,hw]

lemma signed_pair_invariant (h : Implements (spin G) S.matrix W) (s : Fin p → Bool)
    (f : Fin p → Orbital G) : Commute (signedPair s f) W := by
  induction p with
  | zero => simp [signedPair]
  | succ p ih =>
    rw [pair_succ,signal_one]
    refine (adj_comm h.unitary ?_ _).mul_left (ih _ _)
    exact Commute.sum_left _ _ _ (fun i _ => Commute.sum_left _ _ _ (fun j _ =>
      (h.singlet_comm S.det i j).smul_left _))

lemma signed_bilinear_rotate (h : Implements (spin G) S.matrix W) (s : Bool)
    (f : Orbital G) : Cov W (component S)
      (fun i => adj s (bilinear f (if s then i.swap else i))) := by
  have hh : Cov W (component S) (bilinear f) := bilinear_rotate h f
  cases s
  · exact hh
  · intro i
    have he := hh.star h.unitary i.swap
    rw [← (Equiv.prodComm Spin Spin).sum_comp _] at he
    simpa only [adj,ite_true,component,Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap,
      star_mul,star_star] using he

theorem tensor_rotate (h : Implements (spin G) S.matrix W) (s : Fin p → Bool)
    (f : Fin p → Orbital G) : Cov W (coeff S) (signedTensor s f) := by
  induction p with
  | zero =>
    intro i
    simp [signedTensor,coeff,Indices]
  | succ p ih =>
    intro i
    rw [tensor_succ,mul_assoc,ih _ _ _,sum_indices (fun j => coeff S i j • (W * signedTensor s f j))]
    simp only [Finset.mul_sum,mul_smul_comm,← mul_assoc,signed_bilinear_rotate h (s 0) (f 0) (i 0),
      Finset.sum_mul,smul_mul_assoc,Finset.smul_sum,smul_smul,tensor_succ,
      coeff_succ,Fin.cons_zero,Fin.cons_succ]
    rw [sum_comm]
    refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
    rw [mul_comm (coeff S _ b)]

def signalAvg (s : Fin p → Bool) (f : Fin m → Fin p → Orbital G) (c : Fin m → ℂ) :=
  average (fun i => c i • signedPair s (f i))

def tensorAvg (s : Fin p → Bool) (f : Fin m → Fin p → Orbital G) (j : Indices p) :=
  average (fun i => signedTensor s (f i) j)

def amplitudes (s : Fin p → Bool) (f : Fin m → Fin p → Orbital G) (z : State G)
    (j : Indices p) := expect (tensorAvg s f j) z

lemma mean_turn (h : Implements (spin G) S.matrix W) (s : Fin p → Bool)
    (f : Fin m → Fin p → Orbital G) (z : State G) :
    amplitudes s f (W z) = turn S (amplitudes s f z) :=
  (cov_avg (A:=fun a => signedTensor s (f a)) (fun a => tensor_rotate h s (f a))).mean h.unitary z

theorem center_mixed (s : Fin p → Bool) (hs : excess s ≠ 0)
    (f : Fin m → Fin p → Orbital G) (c : Fin m → ℂ) (K : Mat (Site G))
    (V : Matrix (Site G) (Site G) ℝ) (x z : State G) :
    ∃ y : State G, overlap y y = overlap z z ∧ deltaE K V x y = deltaE K V x z ∧
      expect (signalAvg s f c) y = expect (signalAvg s f c) z ∧
      (∑ j, ‖amplitudes s f y j‖^2) = (∑ j, ‖amplitudes s f z j‖^2) ∧
      amplitudes s f y (chosen s) = 0 := by
  obtain ⟨S,hS⟩ := mixed_root s hs (amplitudes s f z)
  obtain ⟨W,_,h,_,_,_⟩ := spin_rotation G S.columns
  refine ⟨W z,h.unitary _ _,h.delta K V x z,expect_rotate h.unitary ?_ z,?_,?_⟩
  · exact (Commute.sum_left _ _ _ (fun i _ =>
      (signed_pair_invariant h _ _).smul_left _)).smul_left _
  · rw [mean_turn h]
    exact turn_norm S _
  · rw [mean_turn h,hS]

#print axioms center_mixed
end Hubbard.GraphPair.Reflect.Extended.Triplet
