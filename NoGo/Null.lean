module
public import NoGo.Motion
@[expose] public section
/-! # The null space for non-diagonal interactions

This file proves the left/right multiplication and commutator steps (E5,E6)
for the extended generator. No spectral gap is used. -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended
open Matrix Filter Finset
open scoped Topology ComplexOrder
variable {Δ R : ℕ} {t u b w : ℝ} {L : ℕ → Graph Δ}
variable {C : Sequence L t u b w R} {e : ℕ → ℝ}
variable {A B X Y : Blocks L}

/-- Matrix hypotheses obtained from a sequence of low-excess polar blocks. -/
structure Low (C : Sequence L t u b w R) (e : ℕ → ℝ) (X Y : Blocks L) : Prop where
  bpos : 0 < b
  pos : ∀ n, Positive (H C e n)
  x : Approx (H C e) X
  y : Approx (H C e) Y

lemma Low.swap (h : Low C e X Y) : Low C e Y X := ⟨h.bpos,h.pos,h.y,h.x⟩

lemma H_off (C : Sequence L t u b w R) (e : ℕ → ℝ) (hb : 0 < b) (n : ℕ) :
    Off (H C e n) := wgen_off (psd_of_gap hb.le (C n).wGap) _ _

lemma H_star (C : Sequence L t u b w R) (e : ℕ → ℝ) (hb : 0 < b)
    (n : ℕ) (Z : Mat (Doubling (L n))) : H C e n Zᴴ = (H C e n Z)ᴴ :=
  wgen_star (T_herm C e hb n) (psd_of_gap hb.le (C n).wGap).isHermitian _

lemma N_herm (i : Profiles L) (n : ℕ) : (N i n).IsHermitian := by
  rw [N_eq]; exact dup_hermitian (occ_hermitian _)

lemma N_sq (i : Profiles L) (n : ℕ) : N i n * N i n = N i n := by
  rw [N_eq]; exact dblOcc_sq _ _

/-- Removing one density projection costs any fixed subgap b, no matter
    how many off-site couplings are present. -/
lemma Low.left (h : Low C e X Y) (ha : Local L A) (hz : Null X Y A) (i : Profiles L) :
    Null X Y (fun n => N i n * A n) := by
  let F : Generators L := fun n => remove (H C e n) b (N i n)
  refine project_aux (F:=F) h.bpos h.x h.y hz ha.acts (ha.stable C e h.bpos)
    (Local.num i).acts (N_herm i) (N_sq i) h.pos (H_off C e h.bpos) (H_star C e h.bpos)
    (fun n => remove_positive (h.pos n) h.bpos.le (N_herm i n) (N_sq i n)) ?_ ?_ (fun _ => rfl)
  · intro n
    unfold F
    rw [N_eq]
    exact wremove_off h.bpos.le (C n).wGap _ _ _
  intro n Z
  simp only [F,remove_apply,H_star C e h.bpos,sandwich_apply,conjTranspose_add,
    conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,conjTranspose_mul,
    conjTranspose_conjTranspose,Matrix.mul_assoc]

lemma Low.right (h : Low C e X Y) (ha : Local L A) (hz : Null X Y A) (i : Profiles L) :
    Null X Y (fun n => A n * N i n) := by
  have hh := h.swap.left ha.adj (adj_approx h.x h.y hz) i
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose,(N_herm i _).eq]
    using adj_approx h.y h.x hh

lemma Low.test (h : Low C e X Y) (ha : Local L A) (hb : Local L B) (hz : Null X Y A) :
    Tendsto (fun n => tau (X n) (Y n) (motion C e A n) (B n)) atTop (𝓝 0) := by
  let F : Generators L := fun n =>
    (LinearMap.mulLeft ℂ (A n)).comp (LinearMap.mulRight ℂ (B n)ᴴ)
  have hf (n : ℕ) (Z : Mat (Doubling (L n))) : F n Z = A n * Z * (B n)ᴴ :=
    (Matrix.mul_assoc (A n) Z (B n)ᴴ).symm
  have hma := ha.motion_local C e
  have hmb := hb.motion_local C e
  have h₁ := resolvent_stationary (T:=F) h.x h.y h.pos (H_off C e h.bpos) (H_star C e h.bpos)
    (fun Z hZ => by simp only [hf]; exact ha.acts.sand hb.acts hZ)
    (fun Z hZ => by
      simp only [defect_apply,hf]
      exact comm_bounds C e h.bpos ha hb hma hmb hZ)
  have h₂ := hz.test h.x h.y hmb.acts
  have h₃ := interaction_test C e h.x h.y ha hb (h.left ha hz) (h.right ha hz)
  simp only [defect_apply,hf,defect_eq C e h.bpos A B Y,ip_sub_right,ip_add_right] at h₁
  simpa only [tau,sub_add_cancel,add_sub_cancel_right,sub_zero,zero_add] using (h₁.add h₃).sub h₂

lemma Low.moved (h : Low C e X Y) (ha : Local L A) (hz : Null X Y A) :
    Null X Y (motion C e A) := h.test ha (ha.motion_local C e) hz

end Hubbard.GraphPair.Reflect.Extended
