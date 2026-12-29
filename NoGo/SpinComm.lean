module
public import NoGo.Ground
public import NoGo.Original.Spin
@[expose] public section

/-! # SU(2) symmetry on the physical Fock space

The implementation of a spin rotation is from B. Fauseweh,
FullDensity.lean (see Upstream.lean). We prove its commutation with
the centered interaction and arbitrary spin-independent complex hopping
directly on the CAR generators. -/

noncomputable section
namespace Hubbard.GraphPair.Rotation
open Matrix Reflect Finset
open scoped ComplexOrder
variable {Δ : ℕ} {L : Graph Δ} {S : Mat Spin} {W : Op L}

lemma Implements.ann_rotate (h : Implements (spin L) S W) (i : Site L) (s : Spin) :
    ann (i,s) * W = ∑ t, S s t • (W * ann (i,t)) := by
  apply LinearMap.ext
  intro z
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,mul_apply_eq_comp]
  exact h.acts i s z

lemma Implements.cre_rotate (h : Implements (spin L) S W) (i : Site L) (s : Spin) :
    cre (i,s) * W = ∑ t, star (S s t) • (W * cre (i,t)) := by
  apply LinearMap.ext
  intro z
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,mul_apply_eq_comp]
  have he (y : State L) : overlap y (cre (i,s) (W z)) =
      overlap y (∑ t, star (S s t) • W (cre (i,t) z)) := by
    obtain ⟨u,rfl⟩ := h.unitary.onto y
    have ha : ann (i,s) (W u) = ∑ t, S s t • W (ann (i,t) u) := h.acts i s u
    rw [← adj_ann,ha]
    simp only [ov_sum_left,ov_smul_left,h.unitary _ _,adj_ann,ov_sum,ov_smul]
  by_contra hn
  have ht := dotR_pos (sub_ne_zero.mpr hn)
  rw [dotR,ov_sub,he,sub_self] at ht
  exact lt_irrefl _ ht

lemma Implements.scalar_hop (h : Implements (spin L) S W) (i j : Site L) :
    Commute (cre (i,0) * ann (j,0) + cre (i,1) * ann (j,1)) W := by
  have col (s t : Spin) : (∑ u, star (S u s) * S u t) = if s=t then 1 else 0 := by
    simpa only [Matrix.mul_apply,conjTranspose_apply,Matrix.one_apply] using
      congrArg (fun X => X s t) h.columns
  suffices hh : Commute (∑ s : Spin, cre (i,s) * ann (j,s)) W by
    simpa only [Fin.sum_univ_two] using hh
  have rot (s : Spin) : cre (i,s) * ann (j,s) * W =
      ∑ t, ∑ r, (star (S s r) * S s t) • (W * (cre (i,r) * ann (j,t))) := by
    rw [mul_assoc,h.ann_rotate]
    simp only [Finset.mul_sum,mul_smul_comm,← mul_assoc,h.cre_rotate,Finset.sum_mul,
      smul_mul_assoc,Finset.smul_sum,smul_smul]
    refine sum_congr rfl (fun t _ => sum_congr rfl (fun r _ => ?_))
    rw [mul_comm (S s t)]
  unfold Commute SemiconjBy
  rw [Finset.sum_mul,Finset.mul_sum]
  simp only [rot]
  rw [sum_comm]
  refine sum_congr rfl (fun t _ => ?_)
  rw [sum_comm]
  simp only [← Finset.sum_smul,col,ite_smul,one_smul,zero_smul,Fintype.sum_ite_eq']

lemma Implements.charge_comm (h : Implements (spin L) S W) (i : Site L) :
    Commute (centeredCharge i) W := (h.scalar_hop i i).sub_left (Commute.one_left _)

theorem Implements.phys_comm (h : Implements (spin L) S W) (K : Mat (Site L))
    (V : Matrix (Site L) (Site L) ℝ) : Commute (phys K K V) W := by
  unfold phys
  apply Commute.add_left
  · refine Commute.sum_left _ _ _ (fun i _ => Commute.sum_left _ _ _ (fun j _ => ?_))
    rw [← smul_add]
    exact (h.scalar_hop i j).smul_left _
  · exact Commute.sum_left _ _ _ (fun i _ => Commute.sum_left _ _ _ (fun j _ =>
      ((h.charge_comm i).mul_left (h.charge_comm j)).smul_left _))

theorem Implements.delta (h : Implements (spin L) S W) (K : Mat (Site L))
    (V : Matrix (Site L) (Site L) ℝ) (x z : State L) :
    deltaE K V x (W z) = deltaE K V x z := by
  have hh : phys K K V (W z) = W (phys K K V z) :=
    DFunLike.congr_fun (h.phys_comm K V).eq z
  rw [deltaE,deltaE,e0,hh,h.unitary.dot]
  rfl

def singletBond (i j : Site L) : Op L :=
  (1/2:ℂ) • (ann (j,1)*ann (i,0) - ann (j,0)*ann (i,1))

theorem Implements.singlet_comm (h : Implements (spin L) S W) (hd : S.det = 1)
    (i j : Site L) : Commute (singletBond i j) W := by
  apply Commute.smul_left
  unfold Commute SemiconjBy
  calc
    _ = S.det • (W * (ann (j,1)*ann (i,0) - ann (j,0)*ann (i,1))) := by
      rw [sub_mul,mul_assoc,mul_assoc,h.ann_rotate,h.ann_rotate]
      simp only [Fin.sum_univ_two,mul_add,mul_smul_comm,← mul_assoc,h.ann_rotate,
        add_mul,smul_mul_assoc,det_fin_two,mul_sub]
      module
    _ = _ := by rw [hd,one_smul]

end Hubbard.GraphPair.Rotation
