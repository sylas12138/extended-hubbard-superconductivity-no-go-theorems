module
public import NoGo.Original.Window
@[expose] public section
/-!
# Uniform local polynomials and bounded complex changes of coefficients

The site functions may vary arbitrarily along a sequence of systems. Only the number
of syntactic operations and bounds on coefficients must stay fixed. No distance
condition is imposed in Local. ShortPoly requires a fixed bound on each individual
bilinear. Uses the matrix representation and Hilbert–Schmidt estimates of
B. Fauseweh, FullDensity.lean (see Upstream.lean).
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended
open Matrix Filter Finset
open scoped Topology ComplexOrder

section ComplexScale
variable {ι : Type} [Fintype ι]

lemma ip_cscale (z : ℂ) (A : Mat ι) :
    ip (z • A) (z • A) = ‖z‖^2 * ip A A := by
  rw [ip, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, trace_smul,
    smul_eq_mul]
  simp only [ip,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

lemma tau_cscale (X Y A : Mat ι) (z : ℂ) :
    tau X Y (z • A) (z • A) = ‖z‖^2 * tau X Y A A := by
  rw [tau, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ip_smul]
  rfl

variable {J : ℕ → Type} [∀ n, Fintype (J n)] {A X Y : Track J}
  {c : ℕ → ℂ} {M : ℝ}

lemma cscale_bounded (ha : Bounded A) (hc : ∀ n, ‖c n‖ ≤ M) :
    Bounded (fun n => c n • A n) := by
  obtain ⟨C,hC⟩ := ha
  refine ⟨M^2*C,fun n => ?_⟩
  rw [ip_cscale]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hc n) 2) (hC n)
    (ip_nonneg _) (sq_nonneg _)

lemma cscale_acts (ha : Acts A) (hc : ∀ n, ‖c n‖ ≤ M) :
    Acts (fun n => c n • A n) := by
  intro Z hz
  simp only [Matrix.smul_mul, conjTranspose_smul]
  exact ⟨cscale_bounded (ha.left hz) hc,
    cscale_bounded (c:=fun n => star (c n)) (M:=M) (ha.adj.left hz)
      (fun n => by simpa using hc n)⟩

lemma cscale_null (hx : ∀ n, (X n).PosSemidef) (hy : ∀ n, (Y n).PosSemidef)
    (ha : Null X Y A) (hc : ∀ n, ‖c n‖ ≤ M) : Null X Y (fun n => c n • A n) := by
  unfold Null at ha ⊢
  simp only [tau_cscale]
  have hh := ha.const_mul (M^2)
  rw [mul_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun n => mul_nonneg (sq_nonneg _) (tau_nonneg (hx n) (hy n) _))
    (fun n => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc n) 2)
      (tau_nonneg (hx n) (hy n) _))
end ComplexScale

variable {Δ : ℕ}
abbrev Profiles (L : ℕ → Graph Δ) := ∀ n, Site (L n)
abbrev Blocks (L : ℕ → Graph Δ) := Track (fun n => Doubling (L n))
abbrev Generators (L : ℕ → Graph Δ) :=
  ∀ n, Mat (Doubling (L n)) →ₗ[ℂ] Mat (Doubling (L n))

variable {L : ℕ → Graph Δ}
def E (i j : Profiles L) : Blocks L := fun n => dblLink (i n) (j n)
def N (i : Profiles L) : Blocks L := E i i

lemma N_eq (i : Profiles L) (n : ℕ) : N i n = dblOcc (L n) (i n) := by
  rw [N,E,dblLink,link_self]

/-- Products need not be normally ordered. -/
inductive Local (L : ℕ → Graph Δ) : Blocks L → Prop
  | one : Local L (fun _ => 1)
  | link (i j : Profiles L) : Local L (E i j)
  | sub {A B} : Local L A → Local L B → Local L (fun n => A n - B n)
  | mul {A B} : Local L A → Local L B → Local L (fun n => A n * B n)
  | scale {A} {c : ℕ → ℂ} {M : ℝ} : Local L A → (∀ n, ‖c n‖ ≤ M) →
      Local L (fun n => c n • A n)

/-- Bounds on the lengths of individual bilinears are sufficient, even in
    polynomials joining widely separated regions. -/
inductive ShortPoly (L : ℕ → Graph Δ) : Blocks L → Prop
  | one : ShortPoly L (fun _ => 1)
  | link (i j : Profiles L) {r : ℕ} : (∀ n, Near r (i n) (j n)) → ShortPoly L (E i j)
  | sub {A B} : ShortPoly L A → ShortPoly L B → ShortPoly L (fun n => A n - B n)
  | mul {A B} : ShortPoly L A → ShortPoly L B → ShortPoly L (fun n => A n * B n)
  | scale {A} {c : ℕ → ℂ} {M : ℝ} : ShortPoly L A → (∀ n, ‖c n‖ ≤ M) →
      ShortPoly L (fun n => c n • A n)

variable {A B : Blocks L}

lemma Local.zero : Local L (fun _ => 0) := by
  simpa only [sub_self] using ((Local.one (L:=L)).sub .one)

lemma Local.add (ha : Local L A) (hb : Local L B) : Local L (fun n => A n + B n) := by
  simpa only [zero_sub, sub_neg_eq_add] using ha.sub (Local.zero.sub hb)

lemma Local.num (i : Profiles L) : Local L (N i) := .link i i

lemma Local.sum {α : Type} [Fintype α] {f : α → Blocks L} (h : ∀ i, Local L (f i)) :
    Local L (fun n => ∑ i, f i n) := by
  classical
  suffices hh : ∀ s : Finset α, Local L (fun n => ∑ i ∈ s, f i n) from hh univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using Local.zero (L:=L)
  | @insert a s ha ih => simpa only [sum_insert ha] using (h a).add ih

lemma Local.adj (ha : Local L A) : Local L (fun n => (A n)ᴴ) := by
  induction ha with
  | one => simp only [conjTranspose_one]; exact .one
  | link i j => simp only [E,dblLink_adj]; exact Local.link (L:=L) j i
  | sub _ _ h k => simp only [conjTranspose_sub]; exact h.sub k
  | mul _ _ h k => simp only [conjTranspose_mul]; exact k.mul h
  | @scale _ c M _ hc h =>
    simp only [conjTranspose_smul]
    exact h.scale (c:=fun n => star (c n)) (M:=M) (fun n => by simpa using hc n)

lemma Local.acts (ha : Local L A) : Acts A := by
  induction ha with
  | one => exact acts_one
  | link i j => exact acts_link i j
  | sub _ _ h k =>
    intro X hx
    simp only [Matrix.sub_mul, conjTranspose_sub]
    exact ⟨(h.left hx).sub (k.left hx), (h.adj.left hx).sub (k.adj.left hx)⟩
  | mul _ _ h k => exact h.mul k
  | scale _ hc h => exact cscale_acts h hc

lemma ShortPoly.zero : ShortPoly L (fun _ => 0) := by
  simpa only [sub_self] using ((ShortPoly.one (L:=L)).sub .one)

lemma ShortPoly.add (ha : ShortPoly L A) (hb : ShortPoly L B) :
    ShortPoly L (fun n => A n + B n) := by
  simpa only [zero_sub, sub_neg_eq_add] using ha.sub (ShortPoly.zero.sub hb)

lemma ShortPoly.sum {α : Type} [Fintype α] {f : α → Blocks L}
    (h : ∀ i, ShortPoly L (f i)) : ShortPoly L (fun n => ∑ i, f i n) := by
  classical
  suffices hh : ∀ s : Finset α, ShortPoly L (fun n => ∑ i ∈ s, f i n) from hh univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using ShortPoly.zero (L:=L)
  | @insert a s ha ih => simpa only [sum_insert ha] using (h a).add ih

lemma ShortPoly.localPoly (ha : ShortPoly L A) : Local L A := by
  induction ha with
  | one => exact .one
  | link i j _ => exact .link i j
  | sub _ _ h k => exact h.sub k
  | mul _ _ h k => exact h.mul k
  | scale _ hc h => exact h.scale hc

end Hubbard.GraphPair.Reflect.Extended
