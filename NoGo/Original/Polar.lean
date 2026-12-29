/-
Adapted from Benedikt Fauseweh, FullDensity.lean, 2026, Zenodo
https://doi.org/10.5281/zenodo.25394137 (CC BY 4.0)
https://creativecommons.org/licenses/by/4.0/
Changes by manybody-lab: split modules, expose intermediate lemmas and
port to Lean/mathlib 4.37.1 for reuse. See PROVENANCE.md.
-/
module

public import NoGo.Original.Energy

@[expose] public section

variable {Δ : ℕ}
noncomputable section
/-! ## Doubled matrices and orthogonal positive blocks -/
namespace Hubbard.GraphPair.Reflect
open Matrix
open scoped MatrixOrder ComplexOrder

variable {ι α : Type}

def dup (A : Mat ι) : Mat (ι ⊕ ι) := fromBlocks A 0 0 A

lemma dup_hermitian {A : Mat ι} (h : A.IsHermitian) : (dup A).IsHermitian := by
  show (dup A)ᴴ = dup A
  simp [dup, fromBlocks_conjTranspose, h.eq]

variable [Fintype ι]

lemma trace_blocks (A B C D : Mat ι) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

lemma ip_blocks (A B C D A' B' C' D' : Mat ι) :
    ip (fromBlocks A B C D) (fromBlocks A' B' C' D') =
      ip A A' + ip B B' + ip C C' + ip D D' := by
  simp only [ip, fromBlocks_conjTranspose, fromBlocks_multiply, trace_blocks, trace_add,
    Complex.add_re]
  ring

variable [Fintype α]

lemma dup_gen_blocks (K : Mat ι) (N : α → Mat ι) (U : ℝ) (A B C D : Mat ι) :
    gen (dup K) (fun i => dup (N i)) U (fromBlocks A B C D) =
      fromBlocks (gen K N U A) (gen K N U B) (gen K N U C) (gen K N U D) := by
  simp only [gen_apply, dup, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  ext i j
  cases i <;> cases j <;> simp [Matrix.sum_apply]

theorem dup_positive {K : Mat ι} {N : α → Mat ι} {U : ℝ} (h : Positive (gen K N U)) :
    Positive (gen (dup K) (fun i => dup (N i)) U) := by
  constructor
  · intro X Y
    rw [← fromBlocks_toBlocks X, ← fromBlocks_toBlocks Y, dup_gen_blocks, dup_gen_blocks,
      ip_blocks, ip_blocks]
    simp only [h.1]
  · intro X
    rw [← fromBlocks_toBlocks X, dup_gen_blocks, ip_blocks]
    exact add_nonneg (add_nonneg (add_nonneg (h.2 _) (h.2 _)) (h.2 _)) (h.2 _)

lemma gen_star_ip {K : Mat ι} {N : α → Mat ι} {U : ℝ}
    (hk : K.IsHermitian) (hn : ∀ i, (N i).IsHermitian) (C : Mat ι) :
    ip Cᴴ (gen K N U Cᴴ) = ip C (gen K N U C) := by
  have h : (gen K N U C)ᴴ = gen K N U Cᴴ := by
    simp only [gen_apply, conjTranspose_sub, conjTranspose_add, conjTranspose_mul, hk.eq,
      conjTranspose_smul, conjTranspose_sum, Complex.star_def, Complex.conj_ofReal,
      fun i => (hn i).eq, Matrix.mul_assoc]
    rw [add_comm]
  rw [← h, ip, conjTranspose_conjTranspose, trace_mul_comm]
  exact ip_comm (gen K N U C) C

lemma neg_right_ip (A B : Mat ι) : ip A (-B) = -ip A B := by
  simp [ip]

lemma neg_left_ip (A B : Mat ι) : ip (-A) B = -ip A B := by
  simp [ip]

variable [DecidableEq ι]
theorem dup_polar {K : Mat ι} {N : α → Mat ι} {U : ℝ} (hk : K.IsHermitian)
    (hn : ∀ i, (N i).IsHermitian) (hoff : Off (gen (dup K) (fun i => dup (N i)) U))
    (C : Mat ι) :
    ∃ P Q : Mat ι, P.PosSemidef ∧ Q.PosSemidef ∧ ip P P = ip C C ∧ ip Q Q = ip C C ∧
      (∃ L R : Mat ι, C = L * Rᴴ ∧ P = L * Lᴴ ∧ Q = R * Rᴴ) ∧
      let X := fromBlocks P C Cᴴ Q
      let Y := fromBlocks P (-C) (-Cᴴ) Q
      X.PosSemidef ∧ Y.PosSemidef ∧ X*Y = 0 ∧
      ip X X = 4*ip C C ∧ ip Y Y = 4*ip C C ∧
      ip X (gen (dup K) (fun i => dup (N i)) U X) ≤ 4*ip C (gen K N U C) ∧
      ip Y (gen (dup K) (fun i => dup (N i)) U Y) ≤ 4*ip C (gen K N U C) ∧
      ip P (gen K N U P) + ip Q (gen K N U Q) ≤ 2 * ip C (gen K N U C) := by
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
    have h := hoff X Y hx hy hz
    simp only [X, Y, dup_gen_blocks, ip_blocks, map_neg, neg_left_ip,
      neg_right_ip, neg_neg, gen_star_ip hk hn] at h ⊢
    linarith only [h]

end Hubbard.GraphPair.Reflect

namespace Hubbard.GraphPair.Reflect
open Matrix Finset
open scoped MatrixOrder ComplexOrder
variable {ι α : Type} [Fintype ι] [Fintype α]
variable {U : ℝ} {K : Mat ι} {N : α → Mat ι}

lemma ip_smul (A B : Mat ι) (s : ℝ) : ip A ((s:ℂ) • B) = s * ip A B := by
  simp [ip, Matrix.mul_smul, trace_smul]

lemma ip_sum (A : Mat ι) (f : α → Mat ι) : ip A (∑ i, f i) = ∑ i, ip A (f i) := by
  simp [ip, Matrix.mul_sum, trace_sum, Complex.re_sum]

lemma ip_nonneg (A : Mat ι) : 0 ≤ ip A A := by
  rw [ip_self, frobSq_eq_sum]
  positivity

lemma ip_sandwich (A X Y : Mat ι) : ip X (sandwich A Y) = ip (sandwich Aᴴ X) Y := by
  rw [sandwich_apply, sandwich_apply, ip, ip, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    trace_mul_comm _ Aᴴ, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    conjTranspose_conjTranspose]

lemma projection_positive {D : Mat ι} (hd : D.IsHermitian) (hs : D*D = D) :
    Positive (sandwich D) := by
  have hh (X Y : Mat ι) : ip X (sandwich D Y) = ip (sandwich D X) Y := by
    rw [ip_sandwich, hd.eq]
  refine ⟨hh,fun X => ?_⟩
  have he : sandwich D (sandwich D X) = sandwich D X := by
    simp only [sandwich_apply, hd.eq, ← Matrix.mul_assoc, hs]
    rw [Matrix.mul_assoc,hs]
  have h := ip_nonneg (sandwich D X)
  rwa [← hh, he] at h

lemma sandwich_psd (A : Mat ι) {X : Mat ι} (hx : X.PosSemidef) :
    (sandwich A X).PosSemidef := by
  rw [sandwich_apply]
  exact hx.mul_mul_conjTranspose_same A

lemma off_linear (K : Mat ι) {X Y : Mat ι} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (h : X*Y = 0) : ip X (K*Y + Y*K) = 0 := by
  have h' : Y*X = 0 := by
    simpa [hx.isHermitian.eq,hy.isHermitian.eq] using congrArg conjTranspose h
  rw [ip, hx.isHermitian.eq, Matrix.mul_add, ← Matrix.mul_assoc X Y, h, Matrix.zero_mul,
    add_zero, ← Matrix.mul_assoc, trace_mul_comm _ Y, ← Matrix.mul_assoc, h', Matrix.zero_mul,
    trace_zero, Complex.zero_re]

lemma gen_off (hu : 0 ≤ U) (K : Mat ι) (N : α → Mat ι) : Off (gen K N U) := by
  intro X Y hx hy h
  rw [gen_apply, ip_sub_right, off_linear K hx hy h, ip_smul, ip_sum]
  exact sub_nonpos.mpr (mul_nonneg hu (sum_nonneg fun i _ =>
    ip_psd hx (hy.mul_mul_conjTranspose_same (N i))))

def remove (H : Mat ι →ₗ[ℂ] Mat ι) (U : ℝ) (D : Mat ι) : Mat ι →ₗ[ℂ] Mat ι :=
  H + (U:ℂ) • sandwich D

lemma remove_apply (H : Mat ι →ₗ[ℂ] Mat ι) (U : ℝ) (D X : Mat ι) :
    remove H U D X = H X + (U:ℂ) • sandwich D X := rfl

lemma remove_positive {H : Mat ι →ₗ[ℂ] Mat ι} (hp : Positive H) (hu : 0 ≤ U)
    {D : Mat ι} (hd : D.IsHermitian) (hs : D*D = D) : Positive (remove H U D) := by
  have hD := projection_positive hd hs
  constructor
  · intro X Y
    rw [remove_apply, remove_apply, ip_add_right, ip_add_left, ip_smul,
      ip_comm ((U:ℂ) • _), ip_smul, ip_comm Y, hp.1, hD.1]
  · intro X
    rw [remove_apply, ip_add_right, ip_smul]
    exact add_nonneg (hp.2 _) (mul_nonneg hu (hD.2 _))

lemma remove_off (hu : 0 ≤ U) (K : Mat ι) (N : α → Mat ι) (i : α) :
    Off (remove (gen K N U) U (N i)) := by
  intro X Y hx hy h
  rw [remove_apply, ip_add_right, gen_apply, ip_sub_right, off_linear K hx hy h, ip_smul,
    ip_smul, ip_sum, sandwich_apply]
  rw [zero_sub, neg_add_eq_sub]
  apply sub_nonpos.mpr
  apply mul_le_mul_of_nonneg_left _ hu
  refine single_le_sum (f:=fun j => ip X (N j*Y*(N j)ᴴ)) (fun j _ => ip_psd hx ?_) (mem_univ i)
  exact hy.mul_mul_conjTranspose_same _

end Hubbard.GraphPair.Reflect

/-! ## A half-filled ground vector minimizes the shifted energy on all sectors -/
namespace Hubbard.GraphPair.Reflect
open Matrix SpinBasis
open scoped ComplexOrder
variable {L : Graph Δ} {U : ℝ} {x : State L}

/-- A positive coefficient matrix of norm one has a nonzero diagonal entry.
The two positive factors have the same norm as the initial vector and their
mean energy is no greater. This is the same block estimate used later. -/
lemma reflected_competitor (hu : 0 < U) (hb : L.Bipartite)
    (v : State L) (hv : overlap v v = 1) :
    ∃ y : State L, overlap y y = 1 ∧ (∃ S, S.card = L.n ∧ y S ≠ 0) ∧
      dotR y (grand U y) ≤ dotR v (grand U v) := by
  let K := centered L U 0
  let H := gen K occ U
  have he (z : State L) :
      ip (transform L z) (H (transform L z)) = dotR z (grand U z) := by
    unfold H K
    rw [gen_grand hb]
    simp only [Complex.ofReal_zero, zero_smul, sub_zero, transform_ip]
  obtain ⟨P,Q,hp,hq,hp1,hq1,_,_,_,_,_,_,_,_,h⟩ :=
    dup_polar (centered_hermitian L U 0) occ_hermitian (gen_off hu.le _ _) (transform L v)
  have hc := (transform_ip v v).trans (normalized_dot hv)
  have small : ∃ A : Mat (SpinSet L), A.PosSemidef ∧ ip A A = 1 ∧
      ip A (H A) ≤ dotR v (grand U v) := by
    change ip P (H P) + ip Q (H Q) ≤ 2 * ip (transform L v) (H (transform L v)) at h
    rw [he] at h
    by_cases hP : ip P (H P) ≤ dotR v (grand U v)
    · exact ⟨P,hp,hp1.trans hc,hP⟩
    exact ⟨Q,hq,hq1.trans hc,by linarith only [h,hP]⟩
  obtain ⟨A,hA,h1,hle⟩ := small
  obtain ⟨a,ha⟩ := nonzero_diag hA h1
  obtain ⟨y,rfl⟩ := (transform L).surjective A
  rw [transform_ip] at h1
  rw [he] at hle
  exact ⟨y,by rw [ov_self,h1,Complex.ofReal_one],transform_diag y a ha,hle⟩

theorem grand_minimal (hu : 0 < U) (hb : L.Bipartite) (hx : GroundState U x)
    (z : State L) (hz : overlap z z = 1) :
    dotR x (grand U x) ≤ dotR z (grand U z) := by
  have hcont : Continuous (fun w : State L => dotR w (grand U w)) :=
    Complex.continuous_re.comp (continuous_overlap_map continuous_id
      (grand U).continuous_of_finiteDimensional)
  obtain ⟨v, hv, hm⟩ := (compact_all L).exists_isMinOn ⟨x, hx.1.1⟩ hcont.continuousOn
  obtain ⟨y, hy, hs, he⟩ := reflected_competitor hu hb v hv
  have hmin : ∀ w : State L, overlap w w = 1 → dotR y (grand U y) ≤ dotR w (grand U w) :=
    fun w hw => he.trans (isMinOn_iff.mp hm w hw)
  exact (canonical_component hx hy hs hmin).trans (hmin z hz)

lemma grand_bound (hu : 0 < U) (hb : L.Bipartite) (hx : GroundState U x) (v : State L) :
    dotR x (grand U x) * dotR v v ≤ dotR v (grand U v) := by
  by_cases hv : v = 0
  · simp [hv, dotR, overlap]
  have hp := dotR_pos hv
  have h := grand_minimal hu hb hx (unitState v) (unit_overlap hp)
  rw [unit_scale _ hp] at h
  exact (le_div_iff₀ hp).mp h

theorem gen_positive {U : ℝ} {x : State L} (hL : L.Bipartite) (hu : 0 < U)
    (hx : GroundState U x) :
    Positive (gen (centered L U (dotR x (grand U x))) occ U) := by
  constructor
  · intro A B
    obtain ⟨v,rfl⟩ := (transform L).surjective A
    obtain ⟨w,rfl⟩ := (transform L).surjective B
    rw [gen_grand hL, gen_grand hL, transform_ip, transform_ip,
      dotR_comm (_-_) w, dr_sub, dr_sub, dotR_rmul, dotR_rmul, grand_symm U v w, dotR_comm v w]
  · intro A
    obtain ⟨v,rfl⟩ := (transform L).surjective A
    rw [gen_grand hL, transform_ip, dr_sub, dotR_rmul, sub_nonneg]
    exact grand_bound hu hL hx v

end Hubbard.GraphPair.Reflect

/-! ## The overlap of two reflected blocks -/
namespace Hubbard.GraphPair.Reflect
open Matrix
open scoped ComplexOrder
variable {ι : Type} [Fintype ι]

def tau (X Y A B : Mat ι) : ℝ := ip X (A * Y * Bᴴ)

lemma tau_add_left (X Y A B C : Mat ι) :
    tau X Y (A+B) C = tau X Y A C + tau X Y B C := by
  simp only [tau, Matrix.add_mul, ip_add_right]

lemma tau_add_right (X Y A B C : Mat ι) :
    tau X Y A (B+C) = tau X Y A B + tau X Y A C := by
  simp only [tau, conjTranspose_add, Matrix.mul_add, ip_add_right]

lemma tau_sub_left (X Y A B C : Mat ι) :
    tau X Y (A-B) C = tau X Y A C - tau X Y B C := by
  simp only [tau, Matrix.sub_mul, ip_sub_right]

lemma tau_sub_right (X Y A B C : Mat ι) :
    tau X Y A (B-C) = tau X Y A B - tau X Y A C := by
  simp only [tau, conjTranspose_sub, Matrix.mul_sub, ip_sub_right]

lemma tau_smul_left (X Y A B : Mat ι) (r : ℝ) :
    tau X Y ((r : ℂ) • A) B = r * tau X Y A B := by
  simp [tau, ip, smul_mul_assoc, mul_smul_comm, Complex.mul_re]

lemma tau_smul_right (X Y A B : Mat ι) (r : ℝ) :
    tau X Y A ((r : ℂ) • B) = r * tau X Y A B := by
  simp [tau, ip, mul_smul_comm, Complex.mul_re]

variable {X Y : Mat ι}

lemma tau_nonneg (hx : X.PosSemidef) (hy : Y.PosSemidef) (A : Mat ι) :
    0 ≤ tau X Y A A :=
  ip_psd hx (hy.mul_mul_conjTranspose_same A)

lemma tau_symm (hx : X.PosSemidef) (hy : Y.PosSemidef) (A B : Mat ι) :
    tau X Y A B = tau X Y B A := by
  have h := congrArg Complex.re (trace_conjTranspose (X * (A * Y * Bᴴ)))
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    hx.isHermitian.eq, hy.isHermitian.eq, trace_mul_comm _ X, ← Matrix.mul_assoc B,
    Complex.star_def, Complex.conj_re] at h
  rw [tau, tau, ip, ip, hx.isHermitian.eq]
  exact h.symm

lemma tau_swap (hx : X.PosSemidef) (hy : Y.PosSemidef) (A B : Mat ι) :
    tau X Y A B = tau Y X Aᴴ Bᴴ := by
  rw [tau_symm hx hy, tau, tau, ip, ip, hx.isHermitian.eq, hy.isHermitian.eq,
    conjTranspose_conjTranspose, Matrix.mul_assoc B, ← Matrix.mul_assoc X B,
    Matrix.mul_assoc Aᴴ, ← Matrix.mul_assoc Y Aᴴ, trace_mul_comm]

lemma tau_cauchy (hx : X.PosSemidef) (hy : Y.PosSemidef) (A B : Mat ι) :
    tau X Y A B ^ 2 ≤ tau X Y A A * tau X Y B B := by
  have hp (r : ℝ) :
      0 ≤ tau X Y A A * (r*r) + 2 * tau X Y A B * r + tau X Y B B := by
    have h := tau_nonneg hx hy ((r:ℂ) • A + B)
    simp only [tau_add_left, tau_add_right, tau_smul_left, tau_smul_right,
      tau_symm hx hy B A] at h
    linarith only [h]
  have h := discrim_le_zero hp
  unfold discrim at h
  linarith only [h]

end Hubbard.GraphPair.Reflect

namespace Hubbard.GraphPair.Reflect
open Matrix Filter
open scoped Topology ComplexOrder
variable {ι : Type} [Fintype ι]

lemma positive_cauchy {H : Mat ι →ₗ[ℂ] Mat ι} (hp : Positive H) (X Y : Mat ι) :
    ip X (H Y) ^ 2 ≤ ip X (H X) * ip Y (H Y) := by
  have he (A B : Mat ι) (r : ℝ) : ip ((r:ℂ) • A) B = r * ip A B := by
    rw [ip_comm, ip_smul, ip_comm B]
  have h (r : ℝ) : 0 ≤ ip X (H X)*(r*r) + 2 * ip X (H Y) * r + ip Y (H Y) := by
    have hh := hp.2 ((r:ℂ) • X + Y)
    have hh' : ip Y (H X) = ip X (H Y) := by rw [hp.1, ip_comm]
    simp only [map_add, map_smul, ip_add_left, ip_add_right, he, ip_smul, hh'] at hh
    linarith only [hh]
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]

lemma ip_cauchy (X Y : Mat ι) : ip X Y ^ 2 ≤ ip X X * ip Y Y :=
  positive_cauchy (H:=LinearMap.id) ⟨fun _ _ => rfl, ip_nonneg⟩ X Y

lemma ip_four (X Y : Mat ι) : ip (X+Y) (X+Y) ≤ 2*(ip X X + ip Y Y) := by
  have h := ip_nonneg (X-Y)
  simp only [ip_sub_left,ip_sub_right] at h
  simp only [ip_add_left,ip_add_right]
  linarith only [h]

abbrev Track (J : ℕ → Type) := ∀ n : ℕ, Mat (J n)
variable {J : ℕ → Type} [∀ n, Fintype (J n)]

def Bounded (X : Track J) : Prop := ∃ B : ℝ, ∀ n, ip (X n) (X n) ≤ B

def Acts (A : Track J) : Prop := ∀ X : Track J, Bounded X →
    Bounded (fun n => A n * X n) ∧ Bounded (fun n => (A n)ᴴ * X n)

def Approx (H : ∀ n, Mat (J n) →ₗ[ℂ] Mat (J n)) (X : Track J) : Prop :=
  (∀ n, (X n).PosSemidef) ∧ (∀ n, ip (X n) (X n) = 4) ∧
    Tendsto (fun n => ip (X n) (H n (X n))) atTop (𝓝 0)

lemma Approx.bounded {H : ∀ n, Mat (J n) →ₗ[ℂ] Mat (J n)} {X : Track J} (hx : Approx H X) :
    Bounded X := ⟨4,fun n => (hx.2.1 n).le⟩

def Null (X Y A : Track J) : Prop :=
  Tendsto (fun n => tau (X n) (Y n) (A n) (A n)) atTop (𝓝 0)

end Hubbard.GraphPair.Reflect

/-! ## Uniform estimates on matrix products and commutators -/
namespace Hubbard.GraphPair.Reflect
open Matrix Filter
open scoped Topology ComplexOrder
variable {J : ℕ → Type} [∀ n, Fintype (J n)]
variable {A B X Y : Track J} {H : ∀ n, Mat (J n) →ₗ[ℂ] Mat (J n)}

lemma Bounded.add (hx : Bounded X) (hy : Bounded Y) :
    Bounded (fun n => X n + Y n) := by
  obtain ⟨C,h⟩ := hx
  obtain ⟨D,g⟩ := hy
  exact ⟨2*(C+D),fun n => (ip_four _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add (h n) (g n)) (by norm_num))⟩

lemma Bounded.sub (hx : Bounded X) (hy : Bounded Y) :
    Bounded (fun n => X n - Y n) := by
  obtain ⟨C,h⟩ := hx
  obtain ⟨D,g⟩ := hy
  refine ⟨2*(C+D),fun n => ?_⟩
  have hh := ip_nonneg (X n + Y n)
  simp only [ip_sub_left,ip_sub_right,ip_add_left,ip_add_right] at hh ⊢
  linarith only [hh,h n,g n]

lemma Bounded.adj (hx : Bounded X) : Bounded (fun n => (X n)ᴴ) := by
  obtain ⟨C,h⟩ := hx
  refine ⟨C,fun n => ?_⟩
  simpa only [ip, conjTranspose_conjTranspose, trace_mul_comm (X n)] using h n

lemma Bounded.smul (hx : Bounded X) (r : ℝ) :
    Bounded (fun n => (r:ℂ) • X n) := by
  obtain ⟨C,h⟩ := hx
  refine ⟨r^2*C,fun n => ?_⟩
  rw [ip_smul, ip_comm, ip_smul, ← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_left (h _) (sq_nonneg _)

lemma Bounded.scale (hx : Bounded X) {r : ℕ → ℝ} {M : ℝ} (hr : ∀ n, |r n| ≤ M) :
    Bounded (fun n => (r n:ℂ) • X n) := by
  obtain ⟨C,h⟩ := hx
  refine ⟨M^2*C,fun n => ?_⟩
  rw [ip_smul, ip_comm, ip_smul, ← mul_assoc, ← sq, ← sq_abs]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hr n) 2) (h n)
    (ip_nonneg _) (sq_nonneg _)

lemma Acts.adj (ha : Acts A) : Acts (fun n => (A n)ᴴ) := by
  intro X hx
  simp only [conjTranspose_conjTranspose]
  exact ⟨(ha X hx).2,(ha X hx).1⟩

lemma Acts.left (ha : Acts A) (hx : Bounded X) : Bounded (fun n => A n * X n) :=
  (ha _ hx).1

lemma Acts.right (ha : Acts A) (hx : Bounded X) : Bounded (fun n => X n * A n) := by
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using (ha.adj.left hx.adj).adj

lemma Acts.mul (ha : Acts A) (hb : Acts B) : Acts (fun n => A n * B n) := by
  intro X hx
  simp only [conjTranspose_mul, Matrix.mul_assoc]
  exact ⟨ha.left (hb.left hx), hb.adj.left (ha.adj.left hx)⟩

lemma Acts.sand (ha : Acts A) (hb : Acts B) (hx : Bounded X) :
    Bounded (fun n => A n * X n * (B n)ᴴ) :=
  hb.adj.right (ha.left hx)

lemma Bounded.ip_bound (hx : Bounded X) (hy : Bounded Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ip (X n) (Y n) ≤ C := by
  obtain ⟨C,h⟩ := hx
  obtain ⟨D,g⟩ := hy
  refine ⟨max 0 ((C+D)/2), le_max_left _ _,fun n => le_trans ?_ (le_max_right _ _)⟩
  have hh := ip_nonneg (X n - Y n)
  rw [ip_sub_left,ip_sub_right,ip_sub_right,ip_comm (Y n) (X n)] at hh
  linarith only [hh,h n,g n]

lemma vanishes_sq {f g : ℕ → ℝ} (ht : Tendsto g atTop (𝓝 0)) (h : ∀ n, f n ^ 2 ≤ g n) :
    Tendsto f atTop (𝓝 0) := by
  have hh := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => sq_nonneg (f n)) h
  have hs := hh.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at hs
  have ht : Tendsto (fun n => -|f n|) atTop (𝓝 0) := by simpa using hs.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht hs (fun n => neg_abs_le _) (fun n => le_abs_self _)

lemma Null.test (ha : Null X Y A) (hx : Approx H X) (hy : Approx H Y)
    (hb : Acts B) : Tendsto (fun n => tau (X n) (Y n) (A n) (B n)) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := hx.bounded.ip_bound (hb.sand hb hy.bounded)
  unfold Null at ha
  apply vanishes_sq (show Tendsto (fun n => tau (X n) (Y n) (A n) (A n) * C) atTop (𝓝 0) by
    simpa only [zero_mul] using ha.mul_const C)
  intro n
  exact (tau_cauchy (hx.1 n) (hy.1 n) _ _).trans
    (mul_le_mul_of_nonneg_left (h n) (tau_nonneg (hx.1 n) (hy.1 n) _))

end Hubbard.GraphPair.Reflect

namespace Hubbard.GraphPair.Reflect
open Matrix
open scoped MatrixOrder ComplexOrder
variable {ι α : Type} [Fintype ι]

lemma gen_star [Fintype α] {K : Mat ι} {N : α → Mat ι} {U : ℝ}
    (hk : K.IsHermitian) (hn : ∀ i, (N i).IsHermitian) (X : Mat ι) :
    gen K N U Xᴴ = (gen K N U X)ᴴ := by
  simp only [gen_apply, conjTranspose_sub, conjTranspose_add, conjTranspose_mul, hk.eq,
    conjTranspose_smul, conjTranspose_sum, Complex.star_def, Complex.conj_ofReal,
    fun i => (hn i).eq, Matrix.mul_assoc]
  rw [add_comm]

lemma vanishing_ip {X : Mat ι} (h : ip X X ≤ 0) : X = 0 := by
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  exact Complex.ext (le_antisymm h (ip_nonneg X))
    (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self X).trace_nonneg).2.symm

variable {H : Mat ι →ₗ[ℂ] Mat ι}

lemma resolvent_inj (hp : Positive H) :
    Function.Injective (LinearMap.id + H : Mat ι →ₗ[ℂ] Mat ι) := by
  intro X Y h
  have he : X - Y + H (X - Y) = 0 := by
    change X + H X = Y + H Y at h
    rw [map_sub, sub_add_sub_comm, h, sub_self]
  have hz : ip (X-Y) (X-Y + H (X-Y)) = 0 := by rw [he]; simp [ip]
  rw [ip_add_right] at hz
  exact sub_eq_zero.mp (vanishing_ip (by linarith only [hz, hp.2 (X-Y)]))

lemma resolvent_psd [DecidableEq ι] (hp : Positive H) (ho : Off H)
    {X Y : Mat ι} (hx : X.PosSemidef) (hy : Yᴴ = Y) (he : Y + H Y = X) :
    Y.PosSemidef := by
  let P := Y⁺
  let Q := Y⁻
  have hP : P.PosSemidef := (CFC.posPart_nonneg Y).posSemidef
  have hQ : Q.PosSemidef := (CFC.negPart_nonneg Y).posSemidef
  have hPQ : P * Q = 0 := CFC.posPart_mul_negPart _
  have hy' : P - Q = Y := CFC.posPart_sub_negPart _ (show IsSelfAdjoint Y from hy)
  have hc : ip P Q = 0 := by rw [ip, hP.isHermitian.eq, hPQ, trace_zero, Complex.zero_re]
  have htest := ip_psd hx hQ
  rw [← he, ← hy', ip_add_left, ip_sub_left, hc, ← hp.1, ip_sub_left] at htest
  have hz : Q = 0 := vanishing_ip (by linarith only [htest, ho P Q hP hQ hPQ, hp.2 Q])
  rwa [← hy', hz, sub_zero]

lemma resolvent_energy (hp : Positive H) {X Y : Mat ι} (he : H Y = X - Y) :
    ip (X-Y) (X-Y) + ip Y (H Y) ≤ ip X (H X) := by
  have h := hp.2 (X-Y)
  have hc : ip Y (H X) = ip X (H Y) := by rw [hp.1, ip_comm]
  rw [map_sub, ip_sub_left, ip_sub_right, ip_sub_right, hc] at h
  have hd : ip (X-Y) (X-Y) = ip X (H Y) - ip Y (H Y) := by rw [he, ip_sub_left]
  linarith only [h,hd,ip_nonneg (X-Y)]

theorem psd_smooth [DecidableEq ι] (hp : Positive H) (ho : Off H)
    (hs : ∀ X, H Xᴴ = (H X)ᴴ) {X : Mat ι} (hx : X.PosSemidef) :
    ∃ Y : Mat ι, Y.PosSemidef ∧ H Y = X - Y ∧
      ip (X-Y) (X-Y) + ip Y (H Y) ≤ ip X (H X) := by
  obtain ⟨Y, he⟩ := LinearMap.surjective_of_injective (resolvent_inj hp) X
  change Y + H Y = X at he
  have hy : Yᴴ = Y := by
    apply resolvent_inj hp
    change Yᴴ + H Yᴴ = Y + H Y
    rw [hs, ← conjTranspose_add, he, hx.isHermitian.eq]
  have he' : H Y = X - Y := eq_sub_of_add_eq' he
  exact ⟨Y, resolvent_psd hp ho hx hy he, he', resolvent_energy hp he'⟩

end Hubbard.GraphPair.Reflect

namespace Hubbard.GraphPair.Reflect
open Matrix Filter
open scoped Topology ComplexOrder
variable {J S : ℕ → Type} [∀ n, Fintype (J n)]
variable {H : ∀ n, Mat (J n) →ₗ[ℂ] Mat (J n)} {X Y A B : Track J}

lemma ip_vanish (hx : Tendsto (fun n => ip (X n) (X n)) atTop (𝓝 0)) (hy : Bounded Y) :
    Tendsto (fun n => ip (X n) (Y n)) atTop (𝓝 0) := by
  obtain ⟨C,h⟩ := hy
  apply vanishes_sq (show Tendsto (fun n => ip (X n) (X n)*C) atTop (𝓝 0) by
    simpa only [zero_mul] using hx.mul_const C)
  exact fun n => (ip_cauchy _ _).trans (mul_le_mul_of_nonneg_left (h n) (ip_nonneg _))

variable [∀ n, DecidableEq (J n)] [∀ n, Fintype (S n)]
variable {K : Track J} {N : ∀ n, S n → Mat (J n)} {U : ℝ}

end Hubbard.GraphPair.Reflect

namespace Hubbard.GraphPair.Reflect
open Matrix Filter
open scoped Topology ComplexOrder
variable {J : ℕ → Type} [∀ n, Fintype (J n)]
  {X Y P Q A B : Track J} {H : ∀ n, Mat (J n) →ₗ[ℂ] Mat (J n)}

def Close (X P : Track J) : Prop :=
  Tendsto (fun n => ip (X n-P n) (X n-P n)) atTop (𝓝 0)

lemma acts_one [∀ n, DecidableEq (J n)] : Acts (J:=J) (fun _ => 1) := by
  intro X hx
  simpa only [conjTranspose_one,Matrix.one_mul] using And.intro hx hx

end Hubbard.GraphPair.Reflect

namespace Hubbard.GraphPair.Reflect
open Matrix
variable {ι α : Type} [Fintype ι] [Fintype α]

lemma gen_interaction (Y A B : Mat ι) (N : α → Mat ι) (a b : α → ℝ)
    (hN : ∀ i, (N i).IsHermitian)
    (hA : ∀ i, N i * A - A * N i = (a i : ℂ) • A)
    (hB : ∀ i, N i * B - B * N i = (b i : ℂ) • B) :
    (∑ i, N i * (A * Y * Bᴴ) * (N i)ᴴ) =
      A * (∑ i, N i * Y * (N i)ᴴ) * Bᴴ +
        (A * (∑ i, (a i : ℂ) • (Y * N i)) * Bᴴ +
          A * (∑ i, (b i : ℂ) • (N i * Y)) * Bᴴ +
          ((∑ i, a i * b i : ℝ):ℂ) • (A * Y * Bᴴ)) := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Complex.ofReal_sum, Finset.sum_smul,
    ← Finset.sum_add_distrib]
  apply Fintype.sum_congr
  intro i
  have ha : N i * A = A * N i + (a i : ℂ) • A := by
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp (hA i)
  have hb : N i * B = B * N i + (b i : ℂ) • B := by
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp (hB i)
  rw [Matrix.mul_assoc (N i) (A * Y * Bᴴ), Matrix.mul_assoc (A * Y) Bᴴ,
    ← conjTranspose_mul, hb, ← Matrix.mul_assoc (N i), ← Matrix.mul_assoc (N i),
    ha, conjTranspose_add, conjTranspose_mul, conjTranspose_smul, (hN i).eq,
    Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm,
    smul_add, smul_smul, mul_comm (b i : ℂ) (a i : ℂ), Matrix.mul_assoc]
  abel

lemma gen_pair (K Y A B : Mat ι) (N : α → Mat ι) (U : ℝ) (a b : α → ℝ)
    (hK : K.IsHermitian) (hN : ∀ i, (N i).IsHermitian)
    (hA : ∀ i, N i * A - A * N i = (a i : ℂ) • A)
    (hB : ∀ i, N i * B - B * N i = (b i : ℂ) • B) :
    gen K N U (A * Y * Bᴴ) =
      A * gen K N U Y * Bᴴ + (K*A - A*K) * Y * Bᴴ + A * Y * (K*B - B*K)ᴴ -
        (U:ℂ) • (A * (∑ i, (a i : ℂ) • (Y * N i)) * Bᴴ +
          A * (∑ i, (b i : ℂ) • (N i * Y)) * Bᴴ +
          ((∑ i, a i * b i : ℝ):ℂ) • (A * Y * Bᴴ)) := by
  rw [gen_apply, gen_apply, gen_interaction Y A B N a b hN hA hB,
    conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hK.eq]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, smul_add,
    smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc]
  abel

variable [DecidableEq α]

def diffSign (p q i : α) : ℝ :=
  (if i = p then 1 else 0) - (if i = q then 1 else 0)

def linkPhi (p q r s : α) : ℝ := diffSign r s p - diffSign r s q

omit [Fintype ι] in
lemma diffSign_sum (p q : α) (F : α → Mat ι) :
    (∑ i, (diffSign p q i : ℂ) • F i) = F p - F q := by
  simp [diffSign, sub_smul, Finset.sum_sub_distrib, ite_smul]

lemma linkPhi_eq (p q r s : α) :
    (∑ i, diffSign p q i * diffSign r s i) = linkPhi p q r s := by
  have h (i : α) : diffSign p q i = (if i = p then 1 else 0) - (if i = q then 1 else 0) := rfl
  simp only [linkPhi, h, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
    zero_mul, Fintype.sum_ite_eq']

lemma gen_link (K Y A B : Mat ι) (N : α → Mat ι) (U : ℝ) (p q r s : α)
    (hK : K.IsHermitian) (hN : ∀ i, (N i).IsHermitian)
    (hA : ∀ i, N i * A - A * N i = (diffSign p q i : ℂ) • A)
    (hB : ∀ i, N i * B - B * N i = (diffSign r s i : ℂ) • B) :
    gen K N U (A * Y * Bᴴ) =
      A * gen K N U Y * Bᴴ + (K*A - A*K) * Y * Bᴴ + A * Y * (K*B - B*K)ᴴ -
        (U:ℂ) • ((A * Y * (B * N p)ᴴ - A * Y * (B * N q)ᴴ) +
          (A * N r * Y * Bᴴ - A * N s * Y * Bᴴ) +
          (linkPhi p q r s : ℂ) • (A * Y * Bᴴ)) := by
  rw [gen_pair K Y A B N U _ _ hK hN hA hB, linkPhi_eq,
    diffSign_sum p q (fun i => Y * N i), diffSign_sum r s (fun i => N i * Y)]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, conjTranspose_mul, (hN _).eq]

end Hubbard.GraphPair.Reflect

namespace Hubbard.GraphPair.Reflect
open Matrix
variable {J S : ℕ → Type} [∀ n, Fintype (J n)] [∀ n, Fintype (S n)]
  [∀ n, DecidableEq (S n)] {K A B X : Track J} {N : ∀ n, S n → Mat (J n)} {U : ℝ}

def Moving (K A : Track J) (N : ∀ n, S n → Mat (J n)) (p q : ∀ n, S n) : Prop :=
  Acts A ∧ Acts (fun n => K n * A n - A n * K n) ∧
  ∀ n i, N n i * A n - A n * N n i = (diffSign (p n) (q n) i : ℂ) • A n

lemma acts_reverse (ha : Acts A) : Acts (fun n => -(A n)ᴴ) := by
  intro Y hy
  constructor
  · simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, Matrix.neg_mul] using
      (ha.adj.left hy).smul (-1)
  · simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, Matrix.neg_mul,
      conjTranspose_neg, conjTranspose_conjTranspose] using (ha.left hy).smul (-1)

omit [∀ n, Fintype (S n)] in
lemma Moving.adj {p q : ∀ n, S n} (ha : Moving K A N p q)
    (hk : ∀ n, (K n).IsHermitian) (hn : ∀ n i, (N n i).IsHermitian) :
    Moving K (fun n => (A n)ᴴ) N q p := by
  refine ⟨ha.1.adj, ?_, ?_⟩
  · simpa only [conjTranspose_sub, conjTranspose_mul, (hk _).eq, neg_sub] using
      acts_reverse ha.2.1
  · intro n i
    have h := congrArg (fun T => -Tᴴ) (ha.2.2 n i)
    simp only [conjTranspose_sub, conjTranspose_mul, (hn _ _).eq, neg_sub,
      conjTranspose_smul, Complex.star_def, Complex.conj_ofReal] at h
    have hs : diffSign (q n) (p n) i = -diffSign (p n) (q n) i := by
      rw [diffSign, diffSign, neg_sub]
    rw [h, hs, Complex.ofReal_neg, neg_smul]

lemma linkPhi_bound {α : Type} [DecidableEq α] (p q r s : α) :
    |linkPhi p q r s| ≤ 2 := by
  have hh (i : α) : |diffSign r s i| ≤ 1 := by
    unfold diffSign
    split <;> split <;> norm_num
  exact (abs_sub _ _).trans ((add_le_add (hh p) (hh q)).trans (by norm_num))

/-- The commutator in Appendix E acts boundedly on arbitrary bounded inputs. -/
theorem commutator_pair {p q r s : ∀ n, S n} (hk : ∀ n, (K n).IsHermitian)
    (hn : ∀ n i, (N n i).IsHermitian) (hc : ∀ i : ∀ n, S n, Acts (fun n => N n (i n)))
    (ha : Moving K A N p q) (hb : Moving K B N r s) (hx : Bounded X) (U : ℝ) :
    Bounded (fun n => gen (K n) (N n) U (A n * X n * (B n)ᴴ) -
      A n * gen (K n) (N n) U (X n) * (B n)ᴴ) := by
  have h := ha.1.sand hb.1 hx
  have he (n : ℕ) := gen_link (K n) (X n) (A n) (B n) (N n) U
    (p n) (q n) (r n) (s n) (hk n) (hn n) (ha.2.2 n) (hb.2.2 n)
  have hcanc {ι : Type} (a b c d : Mat ι) : a+b+c-d-a = b+c-d := by abel
  simp only [he, hcanc]
  have h₁ := (ha.2.1.sand hb.1 hx).add (ha.1.sand hb.2.1 hx)
  have h₂ := (ha.1.sand (hb.1.mul (hc p)) hx).sub (ha.1.sand (hb.1.mul (hc q)) hx)
  have h₃ := ((ha.1.mul (hc r)).sand hb.1 hx).sub ((ha.1.mul (hc s)).sand hb.1 hx)
  have h₄ := h.scale (fun n => linkPhi_bound (p n) (q n) (r n) (s n))
  exact h₁.sub (((h₂.add h₃).add h₄).smul U)

end Hubbard.GraphPair.Reflect

namespace Hubbard.GraphPair.Reflect
open Matrix Filter Finset
open scoped Topology ComplexOrder
variable {J S : ℕ → Type} [∀ n, Fintype (J n)]
variable {H : ∀ n, Mat (J n) →ₗ[ℂ] Mat (J n)} {X Y A B : Track J}

lemma Bounded.sum {α : Type} [Fintype α] {f : α → Track J}
    (h : ∀ i, Bounded (f i)) : Bounded (fun n => ∑ i, f i n) := by
  classical
  suffices hh : ∀ s : Finset α, Bounded (fun n => ∑ i ∈ s, f i n) from hh univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨0,fun _ => by simp [ip]⟩
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a).add ih

/-- Uniform boundedness of the commutator with the sandwich map. -/
def Stable (H : ∀ n, Mat (J n) →ₗ[ℂ] Mat (J n)) (A : Track J) : Prop :=
  ∀ X : Track J, Bounded X →
    Bounded (fun n => H n (A n * X n * (A n)ᴴ) - A n * H n (X n) * (A n)ᴴ)

lemma Stable.mul (ha : Stable H A) (hb : Stable H B) (hA : Acts A) (hB : Acts B) :
    Stable H (fun n => A n * B n) := by
  intro X hx
  simpa only [conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
    sub_add_sub_cancel] using (ha _ (hB.sand hB hx)).add (hA.sand hA (hb _ hx))

variable [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
variable {K : Track J} {N : ∀ n, S n → Mat (J n)} {U : ℝ}

def Short (K A : Track J) (N : ∀ n, S n → Mat (J n)) : Prop :=
    ∃ d : ℕ, ∃ B C : Fin d → Track J,
      (∀ a, ∃ p q, Moving K (B a) N p q) ∧ (∀ a, ∃ p q, Moving K (C a) N p q) ∧
      ∀ n, A n = (∑ a, B a n) - ∑ a, C a n

omit [∀ n, Fintype (S n)] in
lemma Short.adj (ha : Short K A N) (hk : ∀ n, (K n).IsHermitian)
    (hn : ∀ n i, (N n i).IsHermitian) : Short K (fun n => (A n)ᴴ) N := by
  obtain ⟨d,B,C,hb,hc,he⟩ := ha
  refine ⟨d,fun a n => (B a n)ᴴ, fun a n => (C a n)ᴴ,?_,?_,?_⟩
  · intro a
    obtain ⟨p,q,h⟩ := hb a
    exact ⟨q,p,h.adj hk hn⟩
  · intro a
    obtain ⟨p,q,h⟩ := hc a
    exact ⟨q,p,h.adj hk hn⟩
  · intro n
    simp only [he, conjTranspose_sub, conjTranspose_sum]

lemma Short.stable (ha : Short K A N) (hk : ∀ n, (K n).IsHermitian)
    (hn : ∀ n i, (N n i).IsHermitian) (hc : ∀ i : ∀ n, S n, Acts (fun n => N n (i n))) :
    Stable (fun n => gen (K n) (N n) U) A := by
  intro X hx
  obtain ⟨d,B,C,hb,hd,he⟩ := ha
  have aux {F G : Fin d → Track J} (hf : ∀ a, ∃ p q, Moving K (F a) N p q)
      (hg : ∀ a, ∃ p q, Moving K (G a) N p q) :
      Bounded (fun n => gen (K n) (N n) U ((∑ a, F a n) * X n * (∑ b, G b n)ᴴ) -
        (∑ a, F a n) * gen (K n) (N n) U (X n) * (∑ b, G b n)ᴴ) := by
    simp only [conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum, map_sum,
      ← Finset.sum_sub_distrib]
    apply Bounded.sum
    intro i
    apply Bounded.sum
    intro j
    obtain ⟨p,q,hi⟩ := hf j
    obtain ⟨r,s,hj⟩ := hg i
    exact commutator_pair hk hn hc hi hj hx U
  have h := ((aux hb hb).sub (aux hb hd)).sub ((aux hd hb).sub (aux hd hd))
  simp only [he,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,map_sub]
  convert h using 1
  funext n
  abel

omit [∀ n, Fintype (S n)] in
lemma Short.test (ha : Short K A N) (X Y : Track J)
    (h : ∀ B : Track J, ∀ p q, Moving K B N p q →
      Tendsto (fun n => tau (X n) (Y n) (A n) (B n)) atTop (𝓝 0)) :
    Null X Y A := by
  obtain ⟨d,B,C,hb,hc,he⟩ := ha
  have aux {F : Fin d → Track J} (hf : ∀ a, ∃ p q, Moving K (F a) N p q) :
      Tendsto (fun n => tau (X n) (Y n) (A n) (∑ a, F a n)) atTop (𝓝 0) := by
    simp only [tau,conjTranspose_sum,Matrix.mul_sum,ip_sum]
    have ht (i : Fin d) (_ : i ∈ univ) :
        Tendsto (fun n => tau (X n) (Y n) (A n) (F i n)) atTop (𝓝 0) := by
      obtain ⟨p,q,hi⟩ := hf i
      exact h (F i) p q hi
    simpa only [sum_const_zero,tau] using tendsto_finsetSum univ ht
  have hh := (aux hb).sub (aux hc)
  have heq (n : ℕ) : tau (X n) (Y n) (A n) (A n) =
      tau (X n) (Y n) (A n) (∑ a, B a n) - tau (X n) (Y n) (A n) (∑ a, C a n) := by
    rw [← tau_sub_right, ← he]
  unfold Null
  simp_rw [heq]
  simpa only [sub_zero] using hh

end Hubbard.GraphPair.Reflect

namespace Hubbard.GraphPair.Reflect
open Matrix SpinBasis
variable {L : Graph Δ}

abbrev Doubling (L : Graph Δ) := SpinSet L ⊕ SpinSet L

def dblLink (i j : Site L) : Mat (Doubling L) := dup (link i j)

def dblK (L : Graph Δ) (U E : ℝ) : Mat (Doubling L) := dup (centered L U E)

def movement (U E : ℝ) (i j : Site L) : Mat (Doubling L) :=
  dblK L U E * dblLink i j - dblLink i j * dblK L U E

lemma dup_mul {ι : Type} [Fintype ι] (A B : Mat ι) : dup A * dup B = dup (A*B) := by
  simp [dup, fromBlocks_multiply]

lemma dup_sub {ι : Type} (A B : Mat ι) : dup A - dup B = dup (A-B) := by
  ext i j
  cases i <;> cases j <;> simp [dup]

lemma dblLink_adj (i j : Site L) : (dblLink i j)ᴴ = dblLink j i := by
  simp [dblLink, dup, fromBlocks_conjTranspose, link_adj]

lemma dblK_hermitian (L : Graph Δ) (U E : ℝ) : (dblK L U E).IsHermitian :=
  dup_hermitian (centered_hermitian _ _ _)

lemma movement_adj (U E : ℝ) (i j : Site L) :
    (movement U E i j)ᴴ = -(movement U E j i) := by
  simp only [movement, conjTranspose_sub, conjTranspose_mul, dblLink_adj,
    (dblK_hermitian _ _ _).eq, neg_sub]

lemma occ_source (i j : Site L) : occ i * link i j = link i j := by
  ext a b
  rw [occ,diagonal_mul,link,oneCre_mul]
  by_cases h : i ∈ a <;> simp [h,occVal]

lemma occ_target (i j : Site L) (h : j ≠ i) : occ j * link i j = 0 := by
  ext a b
  rw [occ,diagonal_mul,link,oneCre_mul,oneAnn_apply]
  by_cases h' : j ∈ a <;> simp [occVal,h,h']

lemma extract (U E : ℝ) (i j k : Site L) (hk : k ≠ i)
    (hki : hopping k i = 1) (hkj : k ≠ j) :
    let M := centered L U E * link i j - link i j * centered L U E
    link k j = occ k * M * occ k - occ k * M := by
  intro M
  have ha :
      occ k * (∑ l, ((-hopping l i : ℝ) : ℂ) • link l j) -
       (∑ l, ((-hopping l i : ℝ) : ℂ) • link l j) * occ k = -link k j := by
    simp only [← link_self, Matrix.mul_sum, Matrix.sum_mul, smul_mul_assoc, mul_smul_comm,
      ← Finset.sum_sub_distrib, ← smul_sub, link_bracket, ite_eq_right hkj.symm, sub_zero,
      smul_ite, smul_zero, Fintype.sum_ite_eq, hki]
    simp
  have hb :
      occ k * (∑ l, ((-hopping j l : ℝ) : ℂ) • link i l) -
       (∑ l, ((-hopping j l : ℝ) : ℂ) • link i l) * occ k =
       -(((-hopping j k : ℝ):ℂ) • link i k) := by
    simp only [← link_self, Matrix.mul_sum, Matrix.sum_mul, smul_mul_assoc, mul_smul_comm,
      ← Finset.sum_sub_distrib, ← smul_sub, link_bracket, ite_eq_right hk, zero_sub,
      smul_neg, smul_ite, smul_zero, Finset.sum_neg_distrib, Fintype.sum_ite_eq']
  have he : occ k * M - M * occ k =
      -link k j - -(((-hopping j k : ℝ):ℂ) • link i k) := by
    unfold M
    rw [centered_link, Matrix.mul_sub, Matrix.sub_mul, sub_sub_sub_comm, ha, hb]
  calc
    _ = -(occ k * (occ k * M - M * occ k)) := by
      rw [he, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_neg, occ_source, mul_smul_comm,
        occ_target i k hk, smul_zero]
      simp
    _ = _ := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, occ_sq, ← Matrix.mul_assoc, neg_sub]

lemma edge_identity (U E : ℝ) (i j k : Site L) (hk : k ≠ i) (hki : hopping k i = 1)
    (hkj : k ≠ j) :
    dblLink k j = dblLink k k * movement U E i j * dblLink k k - dblLink k k * movement U E i j := by
  simp only [dblLink, movement, dblK, dup_mul, dup_sub, link_self]
  exact congrArg dup (extract U E i j k hk hki hkj)

lemma dup_bound {ι : Type} [Fintype ι] {A : Mat ι} {C : ℝ}
    (h : ∀ X, ip (A * X) (A * X) ≤ C * ip X X) (X : Mat (ι ⊕ ι)) :
    ip (dup A * X) (dup A * X) ≤ C * ip X X := by
  rw [← fromBlocks_toBlocks X, dup, fromBlocks_multiply]
  simp only [Matrix.zero_mul, zero_add, add_zero, ip_blocks, mul_add]
  exact add_le_add (add_le_add (add_le_add (h _) (h _)) (h _)) (h _)

lemma dblLink_left (i j : Site L) (X : Mat (Doubling L)) :
    ip (dblLink i j * X) (dblLink i j * X) ≤ ip X X := by
  have hh (A : Mat (SpinSet L)) : ip (link i j * A) (link i j * A) ≤ 1 * ip A A := by
    rw [one_mul]
    exact link_left _ _ _
  exact (dup_bound hh X).trans_eq (one_mul _)

abbrev dblOcc (L : Graph Δ) (i : Site L) := dup (occ i)
abbrev dblH (U E : ℝ) (L : Graph Δ) := gen (dblK L U E) (dblOcc L) U
end Hubbard.GraphPair.Reflect
/-! ## Resolvent estimates for positive matrices of small energy -/
namespace Hubbard.GraphPair.Reflect
open Matrix Filter
open scoped Topology ComplexOrder

section Finite
variable {ι : Type} [Fintype ι] {H : Mat ι →ₗ[ℂ] Mat ι} {X : Mat ι} {t : ℝ}

lemma positive_resolvent [DecidableEq ι] (hp : Positive H) (ho : Off H)
    (hs : ∀ Z, H Zᴴ = (H Z)ᴴ) (hx : X.PosSemidef) (ht : 0 < t) :
    ∃ P : Mat ι, P.PosSemidef ∧ (t:ℂ) • H P = X-P ∧
      ip (X-P) (X-P) ≤ t * ip X (H X) := by
  let F := (t:ℂ) • H
  have hF : Positive F := by
    constructor
    · intro A B
      change ip A ((t:ℂ) • H B) = ip ((t:ℂ) • H A) B
      rw [ip_smul, ip_comm ((t:ℂ) • _), ip_smul, hp.1, ip_comm B]
    · intro A
      change 0 ≤ ip A ((t:ℂ) • H A)
      rw [ip_smul]
      exact mul_nonneg ht.le (hp.2 _)
  have hoff : Off F := by
    intro A B ha hb hab
    change ip A ((t:ℂ) • H B) ≤ 0
    rw [ip_smul]
    exact mul_nonpos_of_nonneg_of_nonpos ht.le (ho A B ha hb hab)
  have hstar (Z : Mat ι) : F Zᴴ = (F Z)ᴴ := by
    simp only [F, LinearMap.smul_apply, hs, conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal]
  obtain ⟨P,hP,he,hb⟩ := psd_smooth hF hoff hstar hx
  have h := (le_add_of_nonneg_right (hF.2 P)).trans hb
  change ip (X-P) (X-P) ≤ ip X ((t:ℂ) • H X) at h
  rw [ip_smul] at h
  change (t:ℂ) • H P = X-P at he
  exact ⟨P,hP,he,h⟩

/-- For F = G + U N this is K = [G,T] + U N T in Lemma E5. -/
def defect (F G T : Mat ι →ₗ[ℂ] Mat ι) : Mat ι →ₗ[ℂ] Mat ι :=
  F.comp T - T.comp G

omit [Fintype ι] in
lemma defect_apply (F G T : Mat ι →ₗ[ℂ] Mat ι) (Z : Mat ι) :
    defect F G T Z = F (T Z) - T (G Z) := rfl

/-- Pair the resolvent identity with X and Y, where P = R_b X and Q = R₀ Y. -/
lemma resolvent_test {Y P Q : Mat ι} {F G : Mat ι →ₗ[ℂ] Mat ι}
    (T : Mat ι →ₗ[ℂ] Mat ι) (hp : Positive F)
    (he : (t:ℂ) • F P = X-P) (hf : (t:ℂ) • G Q = Y-Q) :
    t * ip P (defect F G T Q) = ip X (T Q) - ip P (T Y) := by
  rw [defect_apply, ip_sub_right, mul_sub, hp.1, ip_comm (F P), ← ip_smul, he,
    ip_comm, ip_sub_left, ← ip_smul, ← map_smul, hf, map_sub, ip_sub_right]
  ring

lemma resolvent_contract {P : Mat ι} (hp : Positive H) (ht : 0 < t)
    (he : (t:ℂ) • H P = X-P) : ip P P ≤ ip X X := by
  have h : 0 ≤ ip P (X-P) := by
    rw [← he, ip_smul]
    exact mul_nonneg ht.le (hp.2 P)
  have hc := ip_nonneg (X-P)
  rw [ip_sub_right] at h
  rw [ip_sub_left,ip_sub_right,ip_sub_right, ip_comm X P] at hc
  linarith only [h,hc]

/-- R₀ X − R_U X = t U R_U N R₀ X. Use contractivity twice and N² = N. -/
lemma resolvent_difference {D P R : Mat ι} {F G : Mat ι →ₗ[ℂ] Mat ι} {U : ℝ}
    (hd : D.IsHermitian) (hD : D * D = D) (hp : Positive G) (hp' : Positive F)
    (hF : F = remove G U D) (ht : 0 < t)
    (hR : (t:ℂ) • G R = X-R) (hP : (t:ℂ) • F P = X-P) :
    ip (R-P) (R-P) ≤ (t*U)^2 * ip X X := by
  have he : (t:ℂ) • F (R-P) = (t:ℂ) • ((U:ℂ) • sandwich D R) - (R-P) := by
    rw [map_sub, smul_sub, hP, hF, remove_apply, smul_add, hR]
    abel
  have h := resolvent_contract hp' ht he
  rw [ip_smul, ip_smul, ip_comm ((t:ℂ) • _), ip_smul, ip_smul] at h
  have hproj : ip (sandwich D R) (sandwich D R) ≤ ip R R := by
    have hs : sandwich D (sandwich D R) = sandwich D R := by
      simp only [sandwich_apply, hd.eq, ← Matrix.mul_assoc, hD]
      rw [Matrix.mul_assoc,hD]
    have hn := ip_nonneg (R - sandwich D R)
    rw [ip_sub_left, ip_sub_right, ip_sub_right, ip_comm (sandwich D R) R,
      ← (projection_positive hd hD).1, hs] at hn
    rw [← (projection_positive hd hD).1, hs]
    linarith only [hn]
  refine h.trans ?_
  convert mul_le_mul_of_nonneg_left (hproj.trans (resolvent_contract hp ht hR))
    (sq_nonneg (t*U)) using 1
  ring

end Finite

open scoped Matrix.Norms.Frobenius in
lemma max_ip {ι : Type} [Fintype ι] (H : Mat ι →ₗ[ℂ] Mat ι) :
    ∃ M : Mat ι, ip M M ≤ 1 ∧ ∀ W, ip (H W) (H W) ≤ ip (H M) (H M) * ip W W := by
  have he (M : Mat ι) : ip M M = ‖M‖ ^ 2 := by
    rw [ip_self, frobSq_eq_sum, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (by positivity)]
    simp only [Real.rpow_two]
  obtain ⟨M,hM,hmax⟩ := (isCompact_closedBall (0 : Mat ι) 1).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr zero_le_one) H.continuous_of_finiteDimensional.norm.continuousOn
  rw [Metric.mem_closedBall, dist_zero_right] at hM
  refine ⟨M, by rw [he]; simpa using pow_le_pow_left₀ (norm_nonneg _) hM 2, fun W => ?_⟩
  rw [he, he, he, ← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  by_cases hw : W = 0
  · simp [hw]
  have hw' := norm_pos_iff.mpr hw
  have hunit : (‖W‖:ℂ)⁻¹ • W ∈ Metric.closedBall (0 : Mat ι) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hw'.ne']
  have h : ‖H ((‖W‖:ℂ)⁻¹ • W)‖ ≤ ‖H M‖ := hmax hunit
  rw [map_smul, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), inv_mul_le_iff₀ hw', mul_comm] at h
  exact h

variable {J S : ℕ → Type} [∀ n, Fintype (J n)]
  {G F T : ∀ n, Mat (J n) →ₗ[ℂ] Mat (J n)}
  {X Y P Q A : Track J} {U : ℝ}

/-- A sequence of linear maps on the varying matrix spaces sends each
uniformly bounded sequence to one that is uniformly bounded. -/
def UniformMap (T : ∀ n, Mat (J n) →ₗ[ℂ] Mat (J n)) : Prop :=
  ∀ Z : Track J, Bounded Z → Bounded (fun n => T n (Z n))

/-- The uniform estimate obtained by applying the map to a maximizer in each unit ball. -/
lemma UniformMap.bound (h : UniformMap T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n Z, ip (T n Z) (T n Z) ≤ C * ip Z Z := by
  choose M hM hm using fun n => max_ip (T n)
  obtain ⟨C,hC⟩ := h M ⟨1,hM⟩
  exact ⟨C, (ip_nonneg _).trans (hC 0), fun n Z =>
    (hm n Z).trans (mul_le_mul_of_nonneg_right (hC n) (ip_nonneg Z))⟩

lemma UniformMap.close (h : UniformMap T) (hy : Close Y Q) :
    Close (fun n => T n (Y n)) (fun n => T n (Q n)) := by
  obtain ⟨C,_,hC⟩ := h.bound
  unfold Close at hy ⊢
  simp only [← map_sub]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using hy.const_mul C :
      Tendsto (fun n => C * ip (Y n-Q n) (Y n-Q n)) atTop (𝓝 0))
    (fun _ => ip_nonneg _) (fun n => hC n _)

lemma UniformMap.pair (h : UniformMap T) (hx : Bounded X) (hq : Bounded Q)
    (hX : Close X P) (hY : Close Y Q) :
    Tendsto (fun n => ip (P n) (T n (Q n)) - ip (X n) (T n (Y n))) atTop (𝓝 0) := by
  have h₁ := ip_vanish hX (h Q hq)
  have h₂ := ip_vanish (h.close hY) hx
  have he (n : ℕ) : ip (P n) (T n (Q n)) - ip (X n) (T n (Y n)) =
      -(ip (X n-P n) (T n (Q n)) + ip (T n (Y n) - T n (Q n)) (X n)) := by
    rw [ip_sub_left, ip_comm (T n (Y n) - T n (Q n)), ip_sub_right]
    ring
  simp_rw [he]
  simpa only [zero_add, neg_zero] using (h₁.add h₂).neg

variable [∀ n, DecidableEq (J n)]

/-- At fixed t, the unperturbed resolvent tends to the identity on the inputs. -/
lemma resolve_approx {t : ℝ} (ht : 0 < t) (hx : Approx G X)
    (hp : ∀ n, Positive (G n)) (ho : ∀ n, Off (G n))
    (hs : ∀ n Z, G n Zᴴ = (G n Z)ᴴ) :
    ∃ R : Track J, (∀ n, (t:ℂ) • G n (R n) = X n-R n) ∧ Bounded R ∧ Close X R := by
  choose R _ he hb using fun n => positive_resolvent (hp n) (ho n) (hs n) (hx.1 n) ht
  obtain ⟨C,hC⟩ := hx.bounded
  refine ⟨R,he,⟨C,fun n => (resolvent_contract (hp n) ht (he n)).trans (hC n)⟩,?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using hx.2.2.const_mul t :
      Tendsto (fun n => t * ip (X n) (G n (X n))) atTop (𝓝 0))
    (fun _ => ip_nonneg _) hb

/-- Lemma E4. Pair the two unperturbed resolvents at t = 1. -/
lemma resolvent_stationary (hx : Approx G X) (hy : Approx G Y)
    (hp : ∀ n, Positive (G n)) (ho : ∀ n, Off (G n))
    (hs : ∀ n Z, G n Zᴴ = (G n Z)ᴴ) (hT : UniformMap T)
    (hC : UniformMap (fun n => defect (G n) (G n) (T n))) :
    Tendsto (fun n => ip (X n) (defect (G n) (G n) (T n) (Y n))) atTop (𝓝 0) := by
  obtain ⟨R,he,_,hX⟩ := resolve_approx one_pos hx hp ho hs
  obtain ⟨Q,hf,hq,hY⟩ := resolve_approx one_pos hy hp ho hs
  have h₁ := ip_vanish hX (hT Y hy.bounded)
  have h₂ := ip_vanish (hT.close hY) hx.bounded
  have h₃ := hC.pair hx.bounded hq hX hY
  have heq (n : ℕ) : ip (X n) (defect (G n) (G n) (T n) (Y n)) =
      ip (X n-R n) (T n (Y n)) - ip (T n (Y n) - T n (Q n)) (X n) -
      (ip (R n) (defect (G n) (G n) (T n) (Q n)) -
       ip (X n) (defect (G n) (G n) (T n) (Y n))) := by
    have h := resolvent_test (T n) (hp n) (he n) (hf n)
    rw [one_mul] at h
    rw [ip_sub_left, ip_comm (T n (Y n) - T n (Q n)), ip_sub_right, h]
    ring
  have h := (h₁.sub h₂).sub h₃
  rw [sub_zero, sub_zero] at h
  exact h.congr (fun n => (heq n).symm)

/-- Lemma E5. First take the large-graph limit at fixed t > 0. The residual
error after division by U is at most t C, where C is independent of t. -/
lemma project_aux {D : Track J} (hu : 0 < U)
    (hx : Approx G X) (hy : Approx G Y) (h0 : Null X Y A) (ha : Acts A)
    (hr : Stable G A) (hc : Acts D)
    (hd : ∀ n, (D n).IsHermitian) (hD : ∀ n, D n * D n = D n)
    (hp : ∀ n, Positive (G n)) (ho : ∀ n, Off (G n))
    (hs : ∀ n Z, G n Zᴴ = (G n Z)ᴴ)
    (hp' : ∀ n, Positive (F n)) (ho' : ∀ n, Off (F n))
    (hs' : ∀ n Z, F n Zᴴ = (F n Z)ᴴ)
    (hF : ∀ n, F n = remove (G n) U (D n)) :
    Null X Y (fun n => D n * A n) := by
  let T (n : ℕ) := sandwich (A n)
  let K (n : ℕ) := defect (F n) (G n) (T n)
  let θ (n : ℕ) := tau (X n) (Y n) (D n * A n) (D n * A n)
  have hT : UniformMap T := by
    intro Z hz
    simp only [T, sandwich_apply]
    exact ha.sand ha hz
  have hcomm : UniformMap (fun n => defect (G n) (G n) (T n)) := by
    intro Z hz
    simp only [defect_apply, T, sandwich_apply]
    exact hr Z hz
  have he (n : ℕ) (Z : Mat (J n)) : K n Z =
      defect (G n) (G n) (T n) Z + (U:ℂ) • sandwich (D n) (T n Z) := by
    rw [show K n = defect (F n) (G n) (T n) from rfl, defect_apply, hF, remove_apply,
      defect_apply, add_sub_right_comm]
  have hK : UniformMap K := by
    intro Z hz
    simp only [he, sandwich_apply]
    exact (hcomm Z hz).add ((hc.sand hc (hT Z hz)).smul U)
  obtain ⟨B,hB,hb⟩ := hK.bound
  let cStar := Real.sqrt B
  let C := 4*cStar
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hstat := resolvent_stationary hx hy hp ho hs hT hcomm
  have hθ (n : ℕ) : ip (X n) (K n (Y n)) =
      ip (X n) (defect (G n) (G n) (T n) (Y n)) + U * θ n := by
    rw [he, ip_add_right, ip_smul]
    simp only [θ, tau, T, sandwich_apply, conjTranspose_mul, Matrix.mul_assoc]
  -- The limsup bound for every fixed t > 0, expressed by eventual inequalities.
  have hlimsup (t : ℝ) (ht : 0 < t) (b : ℝ) (hb' : t*U*C < b) :
      ∀ᶠ n in atTop, U * θ n < b := by
    obtain ⟨R,hR,_,hX⟩ := resolve_approx ht hx hp ho hs
    obtain ⟨Q,hQ,hq,hY⟩ := resolve_approx ht hy hp ho hs
    choose P _ hP _ using fun n => positive_resolvent (hp' n) (ho' n) (hs' n) (hx.1 n) ht
    -- The discarded term is ⟨P,T Y⟩ = ⟨X,R_U T Y⟩ ≥ 0.
    have htest (n : ℕ) : ip (P n) (K n (Q n)) ≤ ip (X n) (T n (Q n)) / t := by
      obtain ⟨Z,hZ,hz,_⟩ := positive_resolvent (hp' n) (ho' n) (hs' n)
        (sandwich_psd (A n) (hy.1 n)) ht
      have hself : ip (P n) (T n (Y n)) = ip (X n) Z := by
        have hh := resolvent_test LinearMap.id (hp' n) (hP n) hz
        simp only [defect_apply, LinearMap.id_apply, sub_self, ip, trace_zero,
          Complex.zero_re, mul_zero] at hh
        exact (sub_eq_zero.mp hh.symm).symm
      rw [le_div_iff₀ ht, mul_comm, show K n = defect (F n) (G n) (T n) from rfl,
        resolvent_test (T n) (hp' n) (hP n) (hQ n), hself]
      exact sub_le_self _ (ip_psd (hx.1 n) hZ)
    have hright : Tendsto (fun n => ip (X n) (T n (Q n)) / t) atTop (𝓝 0) := by
      have h := ip_vanish (hT.close hY) hx.bounded
      have hnull : Tendsto (fun n => ip (X n) (T n (Y n))) atTop (𝓝 0) := by
        simpa only [T, sandwich_apply, Null, tau] using h0
      simp only [ip_comm (_ - _) (X _), ip_sub_right] at h
      simpa only [sub_sub_cancel, sub_zero, zero_div] using (hnull.sub h).div_const t
    -- Contractivity gives the t U C bound on the change of the left resolvent.
    have hdiff (n : ℕ) : |ip (R n-P n) (K n (Q n))| ≤ t*U*(4*cStar) := by
      apply abs_le_of_sq_le_sq _ (by positivity)
      refine (ip_cauchy _ _).trans ?_
      have h₁ := (resolvent_difference (hd n) (hD n) (hp n) (hp' n) (hF n) ht
        (hR n) (hP n)).trans (mul_le_mul_of_nonneg_left (hx.2.1 n).le (sq_nonneg _))
      have h₂ := (hb n (Q n)).trans (mul_le_mul_of_nonneg_left
        ((resolvent_contract (hp n) ht (hQ n)).trans (hy.2.1 n).le) hB)
      have hsq : (t*U*(4*cStar))^2 = ((t*U)^2 * 4) * (B * 4) := by
        rw [mul_pow (t*U), mul_pow (4:ℝ), show cStar^2 = B from Real.sq_sqrt hB]
        ring
      rw [hsq]
      exact mul_le_mul h₁ h₂ (ip_nonneg _) (by positivity)
    have hleft : Tendsto (fun n => ip (R n) (K n (Q n)) - U * θ n) atTop (𝓝 0) := by
      have h := (hK.pair hx.bounded hq hX hY).add hstat
      rw [add_zero] at h
      apply h.congr
      intro n
      rw [hθ]
      ring
    have hlim : Tendsto (fun n => ip (X n) (T n (Q n)) / t -
        (ip (R n) (K n (Q n)) - U * θ n) + t*U*C) atTop (𝓝 (t*U*C)) := by
      simpa only [sub_zero, zero_add] using (hright.sub hleft).add_const (t*U*C)
    filter_upwards [hlim.eventually_lt_const hb'] with n hn
    have hh := (abs_le.mp (hdiff n)).2
    rw [ip_sub_left] at hh
    change _ ≤ t*U*C at hh
    linarith only [hh, htest n, hn]
  -- Now let t be arbitrarily small. Strict positivity of U is needed here.
  unfold Null
  rw [Metric.tendsto_nhds]
  intro ε hε
  let t := ε / (C+1)
  have ht : 0 < t := by unfold t; positivity
  have hsmall : t*U*C < U*ε := by
    rw [mul_comm t U, mul_assoc]
    apply mul_lt_mul_of_pos_left _ hu
    unfold t
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  filter_upwards [hlimsup t ht _ hsmall] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tau_nonneg (hx.1 n) (hy.1 n) _)]
  exact lt_of_mul_lt_mul_left hn hu.le

variable [∀ n, Fintype (S n)] {K : Track J} {N : ∀ n, S n → Mat (J n)}

/-- Nullity under left multiplication by an occupation projection,
proved directly for approximate positive inputs. -/
theorem resolvent_project (hu : 0 < U)
    (hk : ∀ n, (K n).IsHermitian) (hn : ∀ n i, (N n i).IsHermitian)
    (hs : ∀ n i, N n i * N n i = N n i)
    (hp : ∀ n, Positive (gen (K n) (N n) U))
    (hx : Approx (fun n => gen (K n) (N n) U) X)
    (hy : Approx (fun n => gen (K n) (N n) U) Y)
    (h0 : Null X Y A) (ha : Acts A) (hr : Stable (fun n => gen (K n) (N n) U) A)
    (i : ∀ n, S n) (hc : Acts (fun n => N n (i n))) :
    Null X Y (fun n => N n (i n) * A n) := by
  let F := fun n => remove (gen (K n) (N n) U) U (N n (i n))
  refine project_aux (F:=F) hu hx hy h0 ha hr hc
    (fun n => hn n (i n)) (fun n => hs n (i n)) hp (fun _ => gen_off hu.le _ _)
    (fun n => gen_star (hk n) (hn n))
    (fun n => remove_positive (hp n) hu.le (hn n (i n)) (hs n (i n)))
    (fun n => remove_off hu.le (K n) (N n) (i n)) ?_ (fun _ => rfl)
  intro n Z
  simp only [F, remove_apply, gen_star (hk n) (hn n), sandwich_apply, conjTranspose_add,
    conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

end Hubbard.GraphPair.Reflect

/-! ## Stationarity and propagation of vanishing overlaps -/
namespace Hubbard.GraphPair.Reflect
open Matrix Filter
open scoped Topology

lemma gen_link_identity {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α]
    (K X Y A B : Mat ι) (N : α → Mat ι) (U : ℝ) (p q r s : α)
    (hK : K.IsHermitian) (hN : ∀ i, (N i).IsHermitian)
    (hA : ∀ i, N i * A - A * N i = (diffSign p q i : ℂ) • A)
    (hB : ∀ i, N i * B - B * N i = (diffSign r s i : ℂ) • B) :
    tau X Y (K*A - A*K) B =
      ip X (gen K N U (A * Y * Bᴴ) - A * gen K N U Y * Bᴴ) -
        tau X Y A (K*B - B*K) +
        U * ((tau X Y A (B * N p) - tau X Y A (B * N q)) +
          (tau X Y (A * N r) B - tau X Y (A * N s) B) +
          linkPhi p q r s * tau X Y A B) := by
  rw [gen_link K Y A B N U p q r s hK hN hA hB, ip_sub_right, ip_sub_right, ip_add_right, ip_add_right,
    ip_smul, ip_add_right, ip_add_right,
    ip_sub_right, ip_sub_right, ip_smul]
  unfold tau
  abel

variable {J S : ℕ → Type} [∀ n, Fintype (J n)] [∀ n, Fintype (S n)]
  [∀ n, DecidableEq (S n)] {K A B X Y : Track J} {N : ∀ n, S n → Mat (J n)} {U : ℝ}

omit [∀ n, Fintype (S n)] in
lemma linkPhi_limit (p q r s : ∀ n, S n)
    {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => linkPhi (p n) (q n) (r n) (s n) * f n) atTop (𝓝 0) := by
  apply vanishes_sq (show Tendsto (fun n => 2^2 * f n ^ 2) atTop (𝓝 0) by
    simpa using (hf.pow 2).const_mul (2^2:ℝ))
  intro n
  rw [mul_pow, ← sq_abs (linkPhi _ _ _ _)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (linkPhi_bound _ _ _ _) 2) (sq_nonneg _)

theorem stationary [∀ n, DecidableEq (J n)] {p q r s : ∀ n, S n} (hu : 0 < U)
    (hk : ∀ n, (K n).IsHermitian)
    (hn : ∀ n i, (N n i).IsHermitian) (hc : ∀ i : ∀ n, S n, Acts (fun n => N n (i n)))
    (ha : Moving K A N p q) (hb : Moving K B N r s)
    (hp : ∀ n, Positive (gen (K n) (N n) U))
    (hx : Approx (fun n => gen (K n) (N n) U) X)
    (hy : Approx (fun n => gen (K n) (N n) U) Y)
    (h0 : Null X Y A)
    (hr : ∀ i : ∀ n, S n, Null X Y (fun n => A n * N n (i n))) :
    Tendsto (fun n => tau (X n) (Y n) (K n * A n - A n * K n) (B n)) atTop (𝓝 0) := by
  let T (n : ℕ) := (LinearMap.mulLeft ℂ (A n)).comp (LinearMap.mulRight ℂ (B n)ᴴ)
  have heT (n : ℕ) (Z : Mat (J n)) : T n Z = A n * Z * (B n)ᴴ := (Matrix.mul_assoc _ _ _).symm
  have h₁ := resolvent_stationary (T:=T) hx hy hp (fun _ => gen_off hu.le _ _)
    (fun n => gen_star (hk n) (hn n))
    (fun Z hz => by simp only [heT]; exact ha.1.sand hb.1 hz)
    (fun Z hz => by simp only [defect_apply, heT]; exact commutator_pair hk hn hc ha hb hz U)
  simp only [defect_apply, heT] at h₁
  have h₃ := h0.test hx hy hb.2.1
  have h₄ := (h0.test hx hy (hb.1.mul (hc p))).sub (h0.test hx hy (hb.1.mul (hc q)))
  have h₅ := ((hr r).test hx hy hb.1).sub ((hr s).test hx hy hb.1)
  have h₆ := linkPhi_limit p q r s (h0.test hx hy hb.1)
  have he (n : ℕ) := gen_link_identity (K n) (X n) (Y n) (A n) (B n) (N n) U
    (p n) (q n) (r n) (s n) (hk n) (hn n) (ha.2.2 n) (hb.2.2 n)
  simp only [he]
  simpa only [sub_zero,add_zero,mul_zero] using
    ((h₁.sub h₃).add (((h₄.add h₅).add h₆).const_mul U))

end Hubbard.GraphPair.Reflect

namespace Hubbard.GraphPair.Reflect
open Matrix Filter
open scoped Topology ComplexOrder

section General
variable {J S : ℕ → Type} [∀ n, Fintype (J n)]
  {G : ∀ n, Mat (J n) →ₗ[ℂ] Mat (J n)} {K A B X Y : Track J}

lemma adj_approx (hx : Approx G X) (hy : Approx G Y) (ha : Null X Y A) :
    Null Y X (fun n => (A n)ᴴ) := by
  unfold Null at ha ⊢
  simp_rw [← tau_swap (hx.1 _) (hy.1 _)]
  exact ha

lemma sub_approx (hx : Approx G X) (hy : Approx G Y)
    (ha : Null X Y A) (hb : Null X Y B) : Null X Y (fun n => A n - B n) := by
  unfold Null at ha hb ⊢
  have hh : Tendsto (fun n => tau (X n) (Y n) (A n) (B n)) atTop (𝓝 0) := by
    apply vanishes_sq (g:=fun n => tau (X n) (Y n) (A n) (A n) * tau (X n) (Y n) (B n) (B n))
    · simpa only [zero_mul] using ha.mul hb
    exact fun n => tau_cauchy (hx.1 n) (hy.1 n) _ _
  simp only [tau_sub_left,tau_sub_right,tau_symm (hx.1 _) (hy.1 _) (B _) (A _)]
  simpa only [sub_zero] using (ha.sub hh).sub (hh.sub hb)

variable [∀ n, DecidableEq (J n)] [∀ n, Fintype (S n)]
  {U : ℝ} {N : ∀ n, S n → Mat (J n)}

lemma project_right (hu : 0 < U)
    (hk : ∀ n, (K n).IsHermitian) (hn : ∀ n i, (N n i).IsHermitian)
    (hs : ∀ n i, N n i * N n i = N n i)
    (hp : ∀ n, Positive (gen (K n) (N n) U))
    (hx : Approx (fun n => gen (K n) (N n) U) X)
    (hy : Approx (fun n => gen (K n) (N n) U) Y)
    (ha : Null X Y A) (hb : Acts A)
    (hr : Stable (fun n => gen (K n) (N n) U) (fun n => (A n)ᴴ))
    (i : ∀ n, S n) (hc : Acts (fun n => N n (i n))) :
    Null X Y (fun n => A n * N n (i n)) := by
  have hh := resolvent_project hu hk hn hs hp hy hx (adj_approx hx hy ha) hb.adj hr i hc
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose,(hn _ _).eq] using adj_approx hy hx hh

variable [∀ n, DecidableEq (S n)]

lemma move_approx {p q : ∀ n, S n} (hu : 0 < U)
    (hk : ∀ n, (K n).IsHermitian) (hn : ∀ n i, (N n i).IsHermitian)
    (hs : ∀ n i, N n i * N n i = N n i)
    (hc : ∀ i : ∀ n, S n, Acts (fun n => N n (i n)))
    (hp : ∀ n, Positive (gen (K n) (N n) U))
    (hx : Approx (fun n => gen (K n) (N n) U) X)
    (hy : Approx (fun n => gen (K n) (N n) U) Y)
    (ha : Null X Y A) (hm : Moving K A N p q)
    (hd : Short K (fun n => K n * A n - A n * K n) N) :
    Null X Y (fun n => K n * A n - A n * K n) := by
  let H := fun n => gen (K n) (N n) U
  have hr : Stable H (fun n => (A n)ᴴ) :=
    fun _ h => commutator_pair hk hn hc (hm.adj hk hn) (hm.adj hk hn) h U
  have hrgt (i : ∀ n, S n) := project_right hu hk hn hs hp hx hy ha hm.1 hr i (hc i)
  apply hd.test X Y
  intro B r s hb
  exact stationary hu hk hn hc hm hb hp hx hy ha hrgt

end General

end Hubbard.GraphPair.Reflect
/-! ## Applying the block inequalities to low-energy vectors -/
namespace Hubbard.GraphPair.Reflect
open Matrix SpinBasis Filter
open scoped Topology ComplexOrder
variable {L : Graph Δ} {U : ℝ} {x z : State L}

def excess (U : ℝ) (x z : State L) : ℝ := dotR z (grand U z) - dotR x (grand U x)

def blockPlus (z : State L) (P Q : Mat (SpinSet L)) :=
  fromBlocks P (adjusted z) (adjusted z)ᴴ Q
def blockMinus (z : State L) (P Q : Mat (SpinSet L)) :=
  fromBlocks P (-adjusted z) (-(adjusted z)ᴴ) Q

structure SpinPolar (U : ℝ) (x z : State L) (P Q : Mat (SpinSet L)) : Prop where
  hp : P.PosSemidef
  hq : Q.PosSemidef
  hp1 : ip P P = 1
  hq1 : ip Q Q = 1
  factors : ∃ A B : Mat (SpinSet L), adjusted z = A * Bᴴ ∧ P = A * Aᴴ ∧ Q = B * Bᴴ
  hx : (blockPlus z P Q).PosSemidef
  hy : (blockMinus z P Q).PosSemidef
  h0 : blockPlus z P Q * blockMinus z P Q = 0
  hx1 : ip (blockPlus z P Q) (blockPlus z P Q) = 4
  hy1 : ip (blockMinus z P Q) (blockMinus z P Q) = 4
  hxe : ip (blockPlus z P Q) (dblH U (dotR x (grand U x)) L (blockPlus z P Q)) ≤ 4 * excess U x z
  hye : ip (blockMinus z P Q) (dblH U (dotR x (grand U x)) L (blockMinus z P Q)) ≤ 4 * excess U x z

lemma excess_nonneg (hu : 0 < U) (he : L.Bipartite) (hg : GroundState U x)
    (hz : overlap z z = 1) : 0 ≤ excess U x z := by
  have h := (gen_positive he hu hg).2 (adjusted z)
  rwa [adjusted_energy he, normalized_dot hz, mul_one] at h

theorem spin_polar (hu : 0 < U) (he : L.Bipartite) (x : State L) (hz : overlap z z = 1) :
    ∃ P Q, SpinPolar U x z P Q := by
  have hc : ip (adjusted z) (adjusted z) = 1 := (adjusted_ip _ _).trans (normalized_dot hz)
  obtain ⟨P,Q,hp,hq,hp1,hq1,hf,hx,hy,h0,hx1,hy1,hxe,hye,_⟩ :=
    dup_polar (centered_hermitian L U (dotR x (grand U x))) occ_hermitian (gen_off hu.le _ _) (adjusted z)
  rw [adjusted_energy he, normalized_dot hz, mul_one] at hxe hye
  rw [hc, mul_one] at hx1 hy1
  exact ⟨P,Q,hp,hq,hp1.trans hc,hq1.trans hc,hf,hx,hy,h0,hx1,hy1,hxe,hye⟩

end Hubbard.GraphPair.Reflect
