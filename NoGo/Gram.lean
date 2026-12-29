module
public import NoGo.Composite
@[expose] public section

/-! # Largest eigenvalue of a physical Gram matrix

The finite spectral argument is adapted from B. Fauseweh,
FullDensity.lean §A (CC BY 4.0). The index type is arbitrary. -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended
open Matrix Finset Filter
open scoped ComplexOrder Topology
variable {Δ p r R : ℕ} {G : Graph Δ} {l u b w : ℝ}
section Gram
variable {ι : Type} [Fintype ι] (O : ι → Op G)

def gram (x : State G) : Matrix ι ι ℂ := Matrix.of fun i j => overlap (O i x) (O j x)
omit [Fintype ι] in
lemma gram_hermitian (x : State G) : (gram O x).IsHermitian := by
  ext i j : 1
  exact ov_flip _ _

variable [DecidableEq ι]

def largest (hn : (univ : Finset ι).Nonempty) (x : State G) : ℝ :=
  univ.sup' hn (gram_hermitian O x).eigenvalues

omit [DecidableEq ι] in
lemma gram_form (x : State G) (a : ι → ℂ) :
    star a ⬝ᵥ (gram O x *ᵥ a) =
      overlap (∑ i, a i • O i x) (∑ i, a i • O i x) := by
  rw [ov_sum_left]
  refine sum_congr rfl (fun i _ => ?_)
  simp only [Pi.star_apply,mulVec,dotProduct,gram,of_apply,ov_smul_left,ov_sum,ov_smul]
  rw [Finset.mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

theorem gram_dual_majorant (hn : (univ : Finset ι).Nonempty) (x : State G) :
    0 ≤ largest O hn x ∧ ∃ v : State G, overlap v v = 1 ∧
      largest O hn x ≤ ∑ i, ‖overlap v (O i x)‖^2 := by
  let H := gram_hermitian O x
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' hn H.eigenvalues
  let a : ι → ℂ := H.eigenvectorBasis i
  let y := ∑ j, a j • O j x
  have ha : (∑ j, ‖a j‖^2) = 1 := by
    unfold a
    rw [← PiLp.norm_sq_eq_of_L2,H.eigenvectorBasis.orthonormal.1 i,one_pow]
  have he : largest O hn x = dotR y y := by
    unfold largest
    rw [hi,H.eigenvalues_eq i,gram_form]
    rfl
  rw [he]
  refine ⟨dot_nonneg _,?_⟩
  rcases (dot_nonneg y).eq_or_lt with h0|hp
  · refine ⟨Pi.single ∅ 1,by simp [overlap,Pi.single_apply],?_⟩
    rw [← h0]
    positivity
  refine ⟨unitState y,unit_overlap hp,?_⟩
  rw [← unit_amp_sq y hp]
  change ‖overlap (unitState y) (∑ j, a j • O j x)‖^2 ≤ _
  simp only [ov_sum,ov_smul]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [Complex.norm_mul]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun j => ‖a j‖)
    (fun j => ‖overlap (unitState y) (O j x)‖)
  rw [ha,one_mul] at h
  exact h
omit [DecidableEq ι] in
theorem gram_psd (x : State G) : (gram O x).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨gram_hermitian O x,?_⟩
  intro a
  rw [gram_form,ov_self,← length_sq,Complex.nonneg_iff,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨sq_nonneg _,rfl⟩

theorem gram_eigen_bounds (hn : (univ : Finset ι).Nonempty) (x : State G) (i : ι) :
    0 ≤ (gram_hermitian O x).eigenvalues i ∧
    (gram_hermitian O x).eigenvalues i ≤ largest O hn x :=
  ⟨(gram_psd O x).eigenvalues_nonneg i,le_sup' _ (mem_univ i)⟩

theorem gram_rayleigh (hn : (univ : Finset ι).Nonempty) (x : State G) (a : ι → ℂ) :
    dotR (∑ i, a i • O i x) (∑ i, a i • O i x) ≤ largest O hn x * ∑ i, ‖a i‖^2 := by
  let H := gram_hermitian O x
  let r := largest O hn x
  have hp : ((r : ℂ) • (1 : Matrix ι ι ℂ) - gram O x).PosSemidef := by
    let V := Unitary.conjStarAlgAut ℂ _ H.eigenvectorUnitary
    have hd : ((r : ℂ) • (1 : Matrix ι ι ℂ) -
        diagonal (RCLike.ofReal ∘ H.eigenvalues)).PosSemidef := by
      rw [← diagonal_one, ← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
      intro i
      simp only [Pi.smul_apply,smul_eq_mul,mul_one,Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal,sub_nonneg,Complex.real_le_real]
      exact le_sup' H.eigenvalues (mem_univ i)
    have h := hd.mul_mul_conjTranspose_same (H.eigenvectorUnitary : Matrix ι ι ℂ)
    change (V _).PosSemidef at h
    rw [map_sub,map_smul,map_one,show V _ = gram O x from H.spectral_theorem.symm] at h
    exact h
  have h := (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg a)).1
  have hnorm : star a ⬝ᵥ a = ((∑ i, ‖a i‖^2 : ℝ) : ℂ) := by
    simp [dotProduct,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
    gram_form,hnorm,smul_eq_mul,← Complex.ofReal_mul,
    Complex.sub_re,Complex.ofReal_re,sub_nonneg] at h
  exact h

end Gram

lemma sites_nonempty (G : Graph Δ) : (univ : Finset (Site G)).Nonempty :=
  ⟨⟨0,G.pos⟩,mem_univ _⟩

def occupation (O : Site G → Op G) (x : State G) := largest O (sites_nonempty G) x

theorem product_weight (Δ p r R : ℕ) {l u b w : ℝ} (hl : 0 < l) (hb : 0 < b)
    (hp : 0 < p) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x v : State G)
      (f : Site G → Fin p → Orbital G), N ≤ G.n → G.Bipartite →
      Canonical (phys C.K C.K C.W) x → overlap v v = 1 →
      (∀ i a, OnBall i r (f i a)) →
      (∑ i, ‖overlap v (signal (f i) x)‖^2) < ρ * G.n := by
  obtain ⟨N,hh⟩ := no_large_signal Δ p r R (u:=u) (w:=w) hl hb hp
    (σ:=ρ^2) (by positivity)
  refine ⟨N,?_⟩
  intro G C x v f hG he hg hv hf
  let c := fun i => star (overlap v (signal (f i) x))
  have hc (i : Site G) : ‖c i‖ ≤ 1 := by
    unfold c
    rw [norm_star]
    exact ov_unit_bound (normalized_dot hv).le
      (((contract_of_bound (signal_unit (hf i)).bnd) x).trans (normalized_dot hg.1.1).le)
  let F : Composite G p r := ⟨f,c,hf,hc⟩
  have h := hh C x F hG he hg
  have ht : dotR v (whole F.op x) =
      (G.n:ℝ)⁻¹ * ∑ i, ‖overlap v (signal (f i) x)‖^2 := by
    rw [whole,LinearMap.smul_apply,LinearMap.sum_apply,← Complex.ofReal_natCast,
      ← Complex.ofReal_inv,dotR_rmul,dotR_sum]
    congr 1
    refine sum_congr rfl (fun i _ => ?_)
    simp only [F,Composite.op,c,LinearMap.smul_apply,dotR,ov_smul,Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have ht' := dot_le_length v (whole F.op x)
  rw [length_one hv,one_mul] at ht'
  have hlt : stateLength (whole F.op x) < ρ := by
    rw [← length_sq] at h
    nlinarith only [h,hρ]
  have hl' := ht'.trans_lt hlt
  rw [ht,inv_mul_lt_iff₀ (Nat.cast_pos.mpr G.pos),mul_comm (G.n:ℝ)] at hl'
  exact hl'

end Hubbard.GraphPair.Reflect.Extended
