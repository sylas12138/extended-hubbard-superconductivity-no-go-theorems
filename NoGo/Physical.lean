module

public import NoGo.Reflection

@[expose] public section
noncomputable section

namespace Hubbard.GraphPair.Reflect
open Matrix SpinBasis Finset
open scoped MatrixOrder ComplexOrder

variable {Δ : ℕ} {L : Graph Δ}

/-- Site charge relative to the centered half-filled background, in the
full spinful occupation basis using the original CAR annihilators. -/
def centeredCharge (i : Site L) : Op L := number (i,0) + number (i,1) - 1

/-- Two different Hermitian hopping matrices are permitted for the two
spins. Specialize to equal hopping for the zero-temperature result. -/
def phys (P M : Mat (Site L)) (W : Matrix (Site L) (Site L) ℝ) : Op L :=
  (∑ i, ∑ j, (P i j • (cre (i,0) * ann (j,0)) + M i j • (cre (i,1) * ann (j,1)))) +
  (∑ i, ∑ j, ((W i j / 2 : ℝ) : ℂ) • (centeredCharge i * centeredCharge j))

def Supported (K : Mat (Site L)) : Prop := ∀ i j, j ∉ L.adj i → K i j = 0

def splitGen {ι α : Type} [Fintype ι] [Fintype α] (P M : Mat ι) (N : α → Mat ι)
    (W : Matrix α α ℝ) : Mat ι →ₗ[ℂ] Mat ι :=
  LinearMap.mulLeft ℂ P + LinearMap.mulRight ℂ M - crossW N W

lemma splitGen_apply {ι α : Type} [Fintype ι] [Fintype α] (P M : Mat ι)
    (N : α → Mat ι) (W : Matrix α α ℝ) (X : Mat ι) :
    splitGen P M N W X = P * X + X * M - crossW N W X := rfl

lemma centeredCharge_ph (i : Site L) (v : State L) :
    transform L (centeredCharge i v) = occ i * transform L v - transform L v * occ i := by
  ext a b
  simp only [centeredCharge, LinearMap.sub_apply, LinearMap.add_apply, number, mul_apply_eq_comp,
    one_apply_eq_self, transform_apply, Pi.sub_apply, Pi.add_apply, number_apply, up_mem,
    down_mem, occ, Matrix.sub_apply, diagonal_mul, mul_diagonal]
  by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> simp [occVal,ha,hb]

lemma centeredProduct_ph (i j : Site L) (v : State L) :
    transform L ((centeredCharge i * centeredCharge j) v) =
      occ i * occ j * transform L v + transform L v * (occ j * occ i)
      - occ i * transform L v * occ j - occ j * transform L v * occ i := by
  rw [mul_apply_eq_comp, centeredCharge_ph, centeredCharge_ph]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

lemma charge_ph (W : Matrix (Site L) (Site L) ℝ) (hw : W.IsHermitian) (v : State L) :
    transform L ((∑ i, ∑ j, ((W i j / 2 : ℝ) : ℂ) • (centeredCharge i * centeredCharge j)) v) =
      (∑ i, ∑ j, ((W i j / 2 : ℝ):ℂ) • (occ i * occ j)) * transform L v +
      transform L v * (∑ i, ∑ j, ((W i j / 2 : ℝ):ℂ) • (occ i * occ j)) -
      crossW occ W (transform L v) := by
  let X := transform L v
  have flip (f : Site L → Site L → Mat (SpinSet L)) :
      (∑ i, ∑ j, ((W i j / 2 : ℝ):ℂ) • f j i) =
      ∑ i, ∑ j, ((W i j / 2 : ℝ):ℂ) • f i j := by
    rw [sum_comm]
    exact Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => by rw [real_symm hw i j]
  have ht (i j : Site L) : (W i j : ℂ) =
      ((W i j / 2 : ℝ):ℂ) + ((W i j / 2 : ℝ):ℂ) := by push_cast; ring
  have hc : crossW occ W X =
      (∑ i, ∑ j, ((W i j / 2 : ℝ):ℂ) • (occ i * X * occ j)) +
      (∑ i, ∑ j, ((W i j / 2 : ℝ):ℂ) • (occ i * X * occ j)) := by
    rw [crossW_apply]
    simp only [fun i => (occ_hermitian i).eq, ← sum_add_distrib, ← add_smul]
    exact Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => by rw [ht i j]
  rw [hc]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, centeredProduct_ph,
    smul_sub, smul_add, sum_add_distrib, sum_sub_distrib, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm]
  rw [flip (fun i j => transform L v * (occ i * occ j)),flip (fun i j => occ i * transform L v * occ j)]
  dsimp only [X]
  abel


variable {P M : Mat (Site L)} {W : Matrix (Site L) (Site L) ℝ}

/-- The right matrix contains M itself, including the phases. Only M needs
the bipartite-support hypothesis to transfer the down-spin hopping. -/
theorem ph_split (hb : L.Bipartite) (hm : Supported M) (hw : W.IsHermitian)
    (P : Mat (Site L)) (E : ℝ) (v : State L) :
    splitGen (wT P W E) (wT M W E) occ W (transform L v) =
    transform L (phys P M W v - (E:ℂ) • v) := by
  let X := transform L v
  have hk :
      transform L ((∑ i, ∑ j, (P i j • (cre (i,0) * ann (j,0)) +
        M i j • (cre (i,1) * ann (j,1)))) v) =
      (∑ i, ∑ j, P i j • link i j) * X + X * (∑ i, ∑ j, M i j • link i j) := by
    simp only [LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply, map_sum, map_add,
      map_smul, up_hop, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      ← sum_add_distrib]
    apply Fintype.sum_congr
    intro i
    apply Fintype.sum_congr
    intro j
    by_cases h : j ∈ L.adj i
    · rw [down_hop hb (show hopping i j ≠ 0 by simp [hopping,h])]
      rfl
    · rw [hm i j h, zero_smul, zero_smul]
      rfl
  rw [splitGen_apply, phys, LinearMap.add_apply, map_sub, map_add, map_smul, hk, charge_ph W hw]
  simp only [wT, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, smul_mul_assoc,
    mul_smul_comm, Matrix.one_mul, Matrix.mul_one, X]
  have hs (Y : Mat (SpinSet L)) : (E:ℂ) • Y =
      ((E / 2 : ℝ):ℂ) • Y + ((E / 2 : ℝ):ℂ) • Y := by
    rw [← add_smul, ← Complex.ofReal_add, add_halves]
  rw [hs (transform L v)]
  abel

theorem ph (hb : L.Bipartite) (hk : Supported P) (hw : W.IsHermitian)
    (E : ℝ) (v : State L) :
    wgen (wT P W E) occ W (transform L v) = transform L (phys P P W v - (E:ℂ) • v) :=
  ph_split hb hk hw P E v

lemma charge_sector {n : ℕ} {x : State L} (i : Site L) (hx : Sector n x) :
    Sector n (centeredCharge i x) := by
  rw [centeredCharge, LinearMap.sub_apply, LinearMap.add_apply, one_apply_eq_self,
    sub_eq_add_neg, ← neg_one_smul ℂ x]
  exact add_sector (add_sector (sector_hop _ _ hx) (sector_hop _ _ hx)) (sector_smul hx _)

theorem phys_sector (P M : Mat (Site L)) (W : Matrix (Site L) (Site L) ℝ)
    {n : ℕ} {x : State L} (hx : Sector n x) :
    Sector n (phys P M W x) := by
  simp only [phys, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp]
  exact add_sector
    (sector_sum _ fun _ => sector_sum _ fun _ => add_sector (sector_smul (sector_hop _ _ hx) _)
      (sector_smul (sector_hop _ _ hx) _))
    (sector_sum _ fun _ => sector_sum _ fun _ => sector_smul (charge_sector _ (charge_sector _ hx)) _)

lemma plus_left (x y z : State L) : overlap (x + y) z = overlap x z + overlap y z := by
  rw [← ov_flip, ov_add, star_add, ov_flip, ov_flip]

lemma minus_left (x y z : State L) : overlap (x - y) z = overlap x z - overlap y z := by
  rw [← ov_flip, ov_sub, star_sub, ov_flip, ov_flip]

lemma charge_adjoint (i : Site L) (x y : State L) :
    overlap (centeredCharge i x) y = overlap x (centeredCharge i y) := by
  simp only [centeredCharge, LinearMap.sub_apply, LinearMap.add_apply, one_apply_eq_self,
    ov_sub, minus_left, ov_add, plus_left, adj_number]

lemma phys_adjoint (hp : P.IsHermitian) (hm : M.IsHermitian) (hw : W.IsHermitian)
    (x y : State L) : overlap (phys P M W x) y = overlap x (phys P M W y) := by
  simp only [phys, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    ov_add, plus_left, ov_sum, ov_sum_left, ov_smul, ov_smul_left]
  congr 1
  · rw [sum_comm]
    apply Fintype.sum_congr
    intro i
    apply Fintype.sum_congr
    intro j
    rw [hp.apply, hm.apply, adj_cre, adj_cre, adj_ann, adj_ann]
  · rw [sum_comm]
    apply Fintype.sum_congr
    intro i
    apply Fintype.sum_congr
    intro j
    rw [real_symm hw i j, charge_adjoint, charge_adjoint, Complex.star_def, Complex.conj_ofReal]

lemma phys_symm (hp : P.IsHermitian) (hm : M.IsHermitian) (hw : W.IsHermitian)
    (x y : State L) : dotR x (phys P M W y) = dotR y (phys P M W x) := by
  rw [dotR_comm y, dotR, dotR, phys_adjoint hp hm hw]


lemma wT_phase (P : Mat (Site L)) (W : Matrix (Site L) (Site L) ℝ) (E : ℝ) :
    wT P W E * rowPhase L = rowPhase L * wT P W E := by
  simp only [wT, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, mul_smul_comm,
    smul_mul_assoc, Matrix.mul_one, Matrix.one_mul, Finset.sum_mul, Finset.mul_sum, occ_phase, link_phase]
  simp only [Matrix.mul_assoc, occ_phase]
  simp only [← Matrix.mul_assoc, occ_phase]

theorem adjusted_wgen (hb : L.Bipartite) (hk : Supported P) (hw : W.IsHermitian)
    (E : ℝ) (v : State L) :
    wgen (wT P W E) occ W (adjusted v) = adjusted (phys P P W v - (E:ℂ) • v) := by
  rw [adjusted_eq, adjusted_eq, ← ph hb hk hw, wgen_apply, wgen_apply, Matrix.mul_sub, Matrix.mul_add]
  simp only [Finset.mul_sum, mul_smul_comm, ← Matrix.mul_assoc, wT_phase, occ_phase]

theorem adjusted_wenergy (hb : L.Bipartite) (hk : Supported P) (hw : W.IsHermitian)
    (E : ℝ) (v : State L) :
    ip (adjusted v) (wgen (wT P W E) occ W (adjusted v)) =
      dotR v (phys P P W v) - E * dotR v v := by
  rw [adjusted_wgen hb hk hw, adjusted_ip, dr_sub, dotR_rmul]

end Hubbard.GraphPair.Reflect

