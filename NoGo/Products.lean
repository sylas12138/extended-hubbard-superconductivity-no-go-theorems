module
public import NoGo.Normal
public import NoGo.Uniform
public import NoGo.Original.Cost
@[expose] public section

/-! # Physical orbital products under the particle–hole map

The right factor is allowed to be completely extended. Its support never
enters an overlap estimate. In the composite case the two orbital arguments
are taken equal, so each physical pair is a spin scalar.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended
open Matrix Finset SpinBasis
open scoped Topology ComplexOrder
variable {Δ R p r : ℕ} {G : Graph Δ} {t u b w : ℝ}

/-- Distinct up and down orbitals are intentional. -/
def channel (f g : Orbital G) : Op G := packet g 1 * packet f 0

def spinFlip (f : Orbital G) : Op G :=
  (∑ j, star (f j) • hole j) * packet f 0

def reflected (g : Orbital G) : Mat (SpinSet G) := field (fun j => g j * (checker j:ℂ))

lemma channel_ph (f g : Orbital G) (x : State G) :
    adjusted (channel f g x) = field f * adjusted x * reflected g := by
  simp only [channel,packet,reflected,field,mul_apply_eq_comp,LinearMap.sum_apply,
    LinearMap.smul_apply,adjusted_sum,adjusted_smul,adjusted_pair,
    Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
  simp only [Finset.smul_sum,smul_smul]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  rw [mul_comm (f j)]

lemma spinFlip_ph (f : Orbital G) (x : State G) :
    adjusted (spinFlip f x) = field f * adjusted x * (field f)ᴴ := by
  simp only [spinFlip,packet,field,mul_apply_eq_comp,LinearMap.sum_apply,
    LinearMap.smul_apply,adjusted_sum,adjusted_smul,adjusted_hole,
    conjTranspose_sum,conjTranspose_smul,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,
    mul_smul_comm,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  rw [mul_comm (f j)]

def channelWord (f g : Fin p → Orbital G) : Op G :=
  (List.ofFn (fun a => channel (f a) (g a))).prod

def signal (f : Fin p → Orbital G) : Op G := channelWord f f

def spinWord (f : Fin p → Orbital G) : Op G :=
  (List.ofFn (fun a => spinFlip (f a))).prod

def rightWord (g : Fin p → Orbital G) : Mat (SpinSet G) :=
  (List.ofFn (fun a => reflected (g a))).reverse.prod

lemma channelWord_succ (f g : Fin (p+1) → Orbital G) :
    channelWord f g = channel (f 0) (g 0) *
      channelWord (fun a : Fin p => f a.succ) (fun a => g a.succ) := by
  simp only [channelWord,List.ofFn_succ,List.prod_cons]

lemma spinWord_succ (f : Fin (p+1) → Orbital G) :
    spinWord f = spinFlip (f 0) * spinWord (fun a : Fin p => f a.succ) := by
  simp only [spinWord,List.ofFn_succ,List.prod_cons]

lemma rightWord_succ (g : Fin (p+1) → Orbital G) :
    rightWord g = rightWord (fun a : Fin p => g a.succ) * reflected (g 0) := by
  simp only [rightWord,List.ofFn_succ,List.reverse_cons,List.prod_append,List.prod_singleton]

theorem channelWord_ph (f g : Fin p → Orbital G) (x : State G) :
    adjusted (channelWord f g x) = word f * adjusted x * rightWord g := by
  induction p with
  | zero => simp [channelWord,word,rightWord]
  | succ p ih =>
    rw [channelWord_succ,mul_apply_eq_comp,channel_ph,ih,word_succ,rightWord_succ]
    simp only [Matrix.mul_assoc]

theorem spinWord_ph (f : Fin p → Orbital G) (x : State G) :
    adjusted (spinWord f x) = word f * adjusted x * (word f)ᴴ := by
  induction p with
  | zero => simp [spinWord,word]
  | succ p ih =>
    rw [spinWord_succ,mul_apply_eq_comp,spinFlip_ph,ih,word_succ]
    simp only [conjTranspose_mul,Matrix.mul_assoc]

lemma mul_contract {ι : Type} [Fintype ι] {A B : Mat ι}
    (ha : MatContract A) (hb : MatContract B) : MatContract (A*B) := by
  intro X
  rw [conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_assoc]
  exact ⟨(ha _).1.trans (hb X).1,(hb _).2.trans (ha X).2⟩

theorem right_contraction (g : Fin p → Orbital G)
    (hg : ∀ a, (∑ i, ‖g a i‖^2) ≤ 1) : MatContract (rightWord g) := by
  induction p with
  | zero => intro X; simp [rightWord]
  | succ p ih =>
    rw [rightWord_succ]
    refine mul_contract (ih _ (fun a => hg a.succ)) (matrix_field ?_)
    simpa only [norm_mul,SpinBound.checker_norm,mul_one] using hg 0

theorem channel_estimate {K : Mat (Site G)} {W : Matrix (Site G) (Site G) ℝ}
    {x z : State G} {P Q : Mat (SpinSet G)} (hp : WPolar K W x z P Q)
    (f g : Fin p → Orbital G) (hg : ∀ a, (∑ i, ‖g a i‖^2) ≤ 1) :
    ‖overlap z (channelWord f g z)‖^2 ≤ ip P (word f * P * (word f)ᴴ) := by
  rw [← adjusted_overlap,channelWord_ph]
  exact reflect_contract hp.factors hp.hq1 _ _ (right_contraction g hg)

end Hubbard.GraphPair.Reflect.Extended
