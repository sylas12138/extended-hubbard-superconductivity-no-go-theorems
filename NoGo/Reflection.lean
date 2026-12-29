module

public import NoGo.Original.Polar

@[expose] public section
noncomputable section

/-! # The extended charge interaction

The generator acts on *all* coefficient matrices. The hopping is complex,
the interaction is real. Only the latter is factorised. In particular there
is no choice of a real gauge for a Peierls hopping in these results.
-/

namespace Hubbard.GraphPair.Reflect
open Matrix SpinBasis Finset
open scoped MatrixOrder ComplexOrder

variable {Δ : ℕ} {L : Graph Δ}

/-- The parameters in §1 of commit 7b456e2. The numerical inequalities
on tmin,tmax,wmin,wmax and bipartiteness are supplied at their use sites. -/
structure Couplings (L : Graph Δ) (tmin tmax wmin wmax : ℝ) (R : ℕ) where
  K : Mat (Site L)
  W : Matrix (Site L) (Site L) ℝ
  kHerm : K.IsHermitian
  wGap : (W - Matrix.diagonal (fun _ => wmin)).PosSemidef
  kedge : ∀ i j, j ∈ L.adj i → tmin ≤ ‖K i j‖
  kzero : ∀ i j, j ∉ L.adj i → K i j = 0
  kmax : ∀ i j, ‖K i j‖ ≤ tmax
  wrow : ∀ i, (∑ j, |W i j|) ≤ wmax
  wzero : ∀ i j, ¬ Near R i j → W i j = 0

def wT (K : Mat (Site L)) (W : Matrix (Site L) (Site L) ℝ) (E : ℝ) : Mat (SpinSet L) :=
  (∑ i, ∑ j, K i j • link i j) +
  (∑ i, ∑ j, ((W i j / 2 : ℝ):ℂ) • (occ i * occ j)) -
  ((E / 2 : ℝ):ℂ) • (1 : Mat (SpinSet L))

variable {ι α : Type} [Fintype ι] [Fintype α]

/-- Negative of the cross term in the shifted Hamiltonian. -/
def crossW (N : α → Mat ι) (W : Matrix α α ℝ) : Mat ι →ₗ[ℂ] Mat ι :=
  ∑ i, ∑ j, (W i j : ℂ) • (LinearMap.mulLeft ℂ (N i)).comp (LinearMap.mulRight ℂ (N j)ᴴ)

def wgen (K : Mat ι) (N : α → Mat ι) (W : Matrix α α ℝ) : Mat ι →ₗ[ℂ] Mat ι :=
  LinearMap.mulLeft ℂ K + LinearMap.mulRight ℂ K - crossW N W

lemma crossW_apply (N : α → Mat ι) (W : Matrix α α ℝ) (X : Mat ι) :
    crossW N W X = ∑ i, ∑ j, (W i j : ℂ) • (N i * X * (N j)ᴴ) := by
  simp [crossW, LinearMap.sum_apply, Matrix.mul_assoc]

lemma wgen_apply (K : Mat ι) (N : α → Mat ι) (W : Matrix α α ℝ) (X : Mat ι) :
    wgen K N W X = K * X + X * K - ∑ i, ∑ j, (W i j : ℂ) • (N i * X * (N j)ᴴ) := by
  simp [wgen, crossW_apply]

omit [Fintype α] in
lemma real_symm {W : Matrix α α ℝ} (hw : W.IsHermitian) (i j : α) :
    W j i = W i j := by
  simpa using congrArg (fun A => A i j) hw.eq

lemma wT_hermitian {K : Mat (Site L)} {W : Matrix (Site L) (Site L) ℝ}
    (hk : K.IsHermitian) (hw : W.IsHermitian) (E : ℝ) : (wT K W E).IsHermitian := by
  have hc (i j : Site L) : star (K i j) = K j i := by
    simpa using congrArg (fun A => A j i) hk.eq
  simp only [IsHermitian, wT, conjTranspose_sub, conjTranspose_add, conjTranspose_sum,
    conjTranspose_smul, link_adj, conjTranspose_one, conjTranspose_mul,
    fun i => (occ_hermitian i).eq, hc, Complex.star_def, Complex.conj_ofReal]
  congr 2
  · rw [sum_comm]
  · rw [sum_comm]
    exact Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => by rw [real_symm hw i j]

lemma wgen_star {K : Mat ι} {N : α → Mat ι} {W : Matrix α α ℝ}
    (hk : K.IsHermitian) (hw : W.IsHermitian) (X : Mat ι) :
    wgen K N W Xᴴ = (wgen K N W X)ᴴ := by
  simp only [wgen_apply, conjTranspose_sub, conjTranspose_add, conjTranspose_mul, hk.eq,
    conjTranspose_smul, conjTranspose_sum, Complex.star_def, Complex.conj_ofReal,
    conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [add_comm, sum_comm]
  congr 1
  exact Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => by rw [real_symm hw i j]

omit [Fintype α] in
/-- Positivity also at zero lower edge. -/
lemma psd_of_gap [DecidableEq α] {W : Matrix α α ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hw : (W - Matrix.diagonal (fun _ => b)).PosSemidef) : W.PosSemidef := by
  simpa only [sub_add_cancel] using
    hw.add (posSemidef_diagonal_iff.mpr (fun _ => hb) :
      (Matrix.diagonal (fun _ : α => b)).PosSemidef)


/-- The Kraus operators associated to a real factor B. No norm bound on
the rows of B (uniform in the volume) is needed. -/
def mix (B : Matrix α α ℝ) (N : α → Mat ι) (a : α) : Mat ι :=
  ∑ i, (B a i : ℂ) • N i

lemma gram_real {W : Matrix α α ℝ} (hw : W.PosSemidef) :
    ∃ B : Matrix α α ℝ, ∀ i j, W i j = ∑ a, B a i * B a j := by
  classical
  let B := CFC.sqrt W
  have h : B.IsHermitian := (CFC.sqrt_nonneg W).posSemidef.isHermitian
  have h2 : B * B = W := CFC.sqrt_mul_sqrt_self _ hw.nonneg
  refine ⟨B,fun i j => ?_⟩
  rw [← h2, Matrix.mul_apply]
  exact Fintype.sum_congr _ _ fun a => by rw [real_symm h a i]

omit [Fintype ι] in
lemma mix_herm {N : α → Mat ι} (B : Matrix α α ℝ)
    (hn : ∀ i, (N i).IsHermitian) (a : α) : (mix B N a).IsHermitian := by
  simp only [IsHermitian, mix, conjTranspose_sum, conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, fun i => (hn i).eq]

lemma crossW_factor (N : α → Mat ι) {W B : Matrix α α ℝ}
    (hw : ∀ i j, W i j = ∑ a, B a i * B a j) (X : Mat ι) :
    crossW N W X = ∑ a, sandwich (mix B N a) X := by
  simp only [crossW_apply, hw, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul,
    sandwich_apply, mix, conjTranspose_sum, conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Finset.smul_sum, smul_smul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply Fintype.sum_congr
  intro j
  rw [sum_comm]
  apply Fintype.sum_congr
  intro a
  apply Fintype.sum_congr
  intro i
  rw [mul_comm ((B a i):ℂ)]

lemma wgen_off {W : Matrix α α ℝ} (hw : W.PosSemidef)
    (K : Mat ι) (N : α → Mat ι) : Off (wgen K N W) := by
  obtain ⟨B,hB⟩ := gram_real hw
  intro X Y hx hy h
  change ip X (K * Y + Y * K - crossW N W Y) ≤ 0
  rw [ip_sub_right, off_linear K hx hy h, crossW_factor N hB, ip_sum, zero_sub, neg_nonpos]
  exact sum_nonneg fun a _ => ip_psd hx (sandwich_psd _ hy)

lemma wremove_off [DecidableEq α] {W : Matrix α α ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hw : (W - Matrix.diagonal (fun _ => b)).PosSemidef) (K : Mat ι)
    (N : α → Mat ι) (i : α) : Off (remove (wgen K N W) b (N i)) := by
  let W' := W - Matrix.diagonal (fun _ => b)
  have split (Y : Mat ι) :
      crossW N W Y = crossW N W' Y + (b:ℂ) • ∑ j, (N j * Y * (N j)ᴴ) := by
    have ha : W = W' + Matrix.diagonal (fun _ => b) := (sub_add_cancel _ _).symm
    rw [ha, crossW_apply, crossW_apply]
    simp [Matrix.diagonal_apply, add_smul, sum_add_distrib, Finset.smul_sum]
  intro X Y hx hy h
  have h0 := wgen_off hw K N X Y hx hy h
  change ip X (K * Y + Y * K - crossW N W' Y) ≤ 0 at h0
  rw [remove_apply, ip_add_right]
  change ip X (K * Y + Y * K - crossW N W Y) + _ ≤ 0
  rw [split, ← sub_sub, ip_sub_right, ip_smul, ip_smul, ip_sum, sandwich_apply]
  have h1 := single_le_sum (f:=fun j => ip X (N j*Y*(N j)ᴴ))
    (fun j _ => ip_psd hx (hy.mul_mul_conjTranspose_same _)) (mem_univ i)
  linarith only [h0, mul_le_mul_of_nonneg_left h1 hb]


/- Block arguments adapted from FullDensity.lean lines 2657–2728
   by B. Fauseweh (CC BY 4.0, see PROVENANCE.md). The Kraus factors
   need not be uniformly bounded or local. -/
lemma dup_wgen_blocks (K : Mat ι) (N : α → Mat ι) (W : Matrix α α ℝ) (A B C D : Mat ι) :
    wgen (dup K) (fun i => dup (N i)) W (fromBlocks A B C D) =
      fromBlocks (wgen K N W A) (wgen K N W B) (wgen K N W C) (wgen K N W D) := by
  simp only [wgen_apply, dup, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  ext i j
  cases i <;> cases j <;> simp [Matrix.sum_apply]

theorem wdup_positive {K : Mat ι} {N : α → Mat ι} {W : Matrix α α ℝ} (h : Positive (wgen K N W)) :
    Positive (wgen (dup K) (fun i => dup (N i)) W) := by
  constructor
  · intro X Y
    rw [← fromBlocks_toBlocks X, ← fromBlocks_toBlocks Y, dup_wgen_blocks, dup_wgen_blocks,
      ip_blocks, ip_blocks]
    simp only [h.1]
  · intro X
    rw [← fromBlocks_toBlocks X, dup_wgen_blocks, ip_blocks]
    exact add_nonneg (add_nonneg (add_nonneg (h.2 _) (h.2 _)) (h.2 _)) (h.2 _)

lemma wgen_star_ip {K : Mat ι} {N : α → Mat ι} {W : Matrix α α ℝ}
    (hk : K.IsHermitian) (hw : W.IsHermitian) (C : Mat ι) :
    ip Cᴴ (wgen K N W Cᴴ) = ip C (wgen K N W C) := by
  rw [wgen_star hk hw, ip, conjTranspose_conjTranspose, trace_mul_comm]
  exact ip_comm (wgen K N W C) C

variable [DecidableEq ι]
theorem wdup_polar {K : Mat ι} {N : α → Mat ι} {W : Matrix α α ℝ} (hk : K.IsHermitian)
    (hw : W.PosSemidef)
    (C : Mat ι) :
    ∃ P Q : Mat ι, P.PosSemidef ∧ Q.PosSemidef ∧ ip P P = ip C C ∧ ip Q Q = ip C C ∧
      (∃ L R : Mat ι, C = L * Rᴴ ∧ P = L * Lᴴ ∧ Q = R * Rᴴ) ∧
      let X := fromBlocks P C Cᴴ Q
      let Y := fromBlocks P (-C) (-Cᴴ) Q
      X.PosSemidef ∧ Y.PosSemidef ∧ X*Y = 0 ∧
      ip X X = 4*ip C C ∧ ip Y Y = 4*ip C C ∧
      ip X (wgen (dup K) (fun i => dup (N i)) W X) ≤ 4*ip C (wgen K N W C) ∧
      ip Y (wgen (dup K) (fun i => dup (N i)) W Y) ≤ 4*ip C (wgen K N W C) ∧
      ip P (wgen K N W P) + ip Q (wgen K N W Q) ≤ 2 * ip C (wgen K N W C) := by
  obtain ⟨P,Q,hp,hq,hp',hq',hx,hy,hz,hf⟩ := reflection_blocks C
  let X := fromBlocks P C Cᴴ Q
  let Y := fromBlocks P (-C) (-Cᴴ) Q
  have hnorm : ip X X = 4*ip C C := by
    unfold X
    rw [ip_blocks]
    simp only [ip, hp.isHermitian.eq, hq.isHermitian.eq, hp', hq',
      conjTranspose_conjTranspose, trace_mul_comm C Cᴴ]
    ring
  have hpp : ip P P = ip C C := by
    rw [ip, hp.isHermitian.eq, hp', trace_mul_comm]
    rfl
  have hqq : ip Q Q = ip C C := by
    rw [ip, hq.isHermitian.eq, hq']
    rfl
  refine ⟨P,Q,hp,hq,hpp,hqq,hf,hx,hy,hz,hnorm,?_,?_,?_,?_⟩
  · simpa only [X, Y, ip_blocks, neg_left_ip, neg_right_ip, neg_neg] using hnorm
  all_goals
    have h := wgen_off hw (dup K) (fun i => dup (N i)) X Y hx hy hz
    simp only [X, Y, dup_wgen_blocks, ip_blocks, map_neg, neg_left_ip,
      neg_right_ip, neg_neg, wgen_star_ip hk hw.isHermitian] at h ⊢
    linarith only [h]
end Hubbard.GraphPair.Reflect
