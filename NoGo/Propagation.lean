module
public import NoGo.Null
@[expose] public section
/-! # From an infinitesimal null space to every bounded product of short links

The key observation is the derivation identity for [T,N_i]A. Only [T,⋅]
is first known to preserve the null subspace. The identity proves left
multiplication by [T,N_i] preserves it too. Double commutation then gives
both orientations of each edge, which are separated by the projection N_j.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended
open Matrix Filter
open scoped Topology ComplexOrder
variable {Δ R : ℕ} {t u b w : ℝ} {L : ℕ → Graph Δ}
variable {C : Sequence L t u b w R} {e : ℕ → ℝ}
variable {A B X Y : Blocks L}

def Preserves (X Y A : Blocks L) : Prop :=
  Local L A ∧ ∀ B : Blocks L, Local L B → Null X Y B → Null X Y (fun n => A n * B n)

lemma Preserves.one : Preserves X Y (fun _ => 1) := by
  refine ⟨.one,?_⟩
  intro B _ hz
  simpa only [Matrix.one_mul] using hz

lemma Preserves.mul (ha : Preserves X Y A) (hb : Preserves X Y B) :
    Preserves X Y (fun n => A n * B n) := by
  refine ⟨ha.1.mul hb.1,?_⟩
  intro D hd hz
  simp only [Matrix.mul_assoc]
  exact ha.2 _ (hb.1.mul hd) (hb.2 D hd hz)

lemma Preserves.sub (ha : Preserves X Y A) (hb : Preserves X Y B) (h : Low C e X Y) :
    Preserves X Y (fun n => A n - B n) := by
  refine ⟨ha.1.sub hb.1,?_⟩
  intro D hd hz
  simp only [Matrix.sub_mul]
  exact sub_approx h.x h.y (ha.2 D hd hz) (hb.2 D hd hz)

lemma Preserves.scale (ha : Preserves X Y A) (h : Low C e X Y) {c : ℕ → ℂ} {M : ℝ}
    (hc : ∀ n, ‖c n‖ ≤ M) : Preserves X Y (fun n => c n • A n) := by
  refine ⟨ha.1.scale hc,?_⟩
  intro D hd hz
  simp only [Matrix.smul_mul]
  exact cscale_null h.x.1 h.y.1 (ha.2 D hd hz) hc

lemma Preserves.lie (ha : Preserves X Y A) (hb : Preserves X Y B) (h : Low C e X Y) :
    Preserves X Y (fun n => diff (A n) (B n)) :=
  (ha.mul hb).sub (hb.mul ha) h

lemma Low.num (h : Low C e X Y) (i : Profiles L) : Preserves X Y (N i) :=
  ⟨Local.num i,fun _ ha hz => h.left ha hz i⟩

lemma Low.velocity (h : Low C e X Y) (i : Profiles L) :
    Preserves X Y (motion C e (N i)) := by
  refine ⟨(Local.num i).motion_local C e,?_⟩
  intro A ha hz
  have h1 := h.moved ((Local.num i).mul ha) (h.left ha hz i)
  have h2 := h.left (ha.motion_local C e) (h.moved ha hz) i
  have he (n : ℕ) : motion C e (N i) n * A n =
      motion C e (fun n => N i n * A n) n - N i n * motion C e A n := by
    unfold motion diff
    noncomm_ring
  simp only [he]
  exact sub_approx h.x h.y h1 h2

/-- Site equality can vary along the sequence. The equality branch uses
    projection directly, so a diagonal matrix element is never divided by. -/
lemma Low.edge (h : Low C e X Y) (ht : 0 < t) (i j : Profiles L)
    (he : ∀ n, i n = j n ∨ j n ∈ (L n).adj (i n)) : Preserves X Y (E i j) := by
  have hP := (h.num i).mul ((h.num i).lie (h.velocity j) h)
  let c := fun n => if i n = j n then (0:ℂ) else ((C n).K (i n) (j n))⁻¹
  have hc (n : ℕ) : ‖c n‖ ≤ t⁻¹ := by
    unfold c
    split
    · rw [norm_zero]; positivity
    next hn =>
      rw [norm_inv]
      simpa only [one_div] using one_div_le_one_div_of_le ht ((C n).kedge _ _ ((he n).resolve_left hn))
  have hp := hP.scale h hc
  refine ⟨Local.link i j,?_⟩
  intro B hb hz
  refine null_choice (h.left hb hz i) (hp.2 B hb hz) ?_
  intro n
  by_cases hn : i n = j n
  · left; simp only [E,N,hn]
  right
  have hk := ht.trans_le ((C n).kedge _ _ ((he n).resolve_left hn))
  have hk' := norm_pos_iff.mp hk
  simp only [c,ite_eq_right hn,motion,N_eq,T,isolate _ _ _ _ _ hn,E,
    inv_smul_smul₀ hk']


lemma Low.path (h : Low C e X Y) (ht : 0 < t) (i j : Profiles L) {r : ℕ}
    (hd : ∀ n, Near r (i n) (j n)) : Preserves X Y (E i j) := by
  induction r generalizing i with
  | zero =>
    have hij : i = j := funext (fun n => by simpa only [Near] using hd n)
    rw [hij]
    exact h.num j
  | succ r ih =>
    have prev (n : ℕ) : ∃ k : Site (L n), Near r k (j n) ∧
        (i n = k ∨ k ∈ (L n).adj (i n)) := by
      have h' := hd n
      rw [Near] at h'
      rcases h' with hij|⟨k,hk,hkj⟩
      · exact ⟨j n,Near.refl _ _,Or.inl hij⟩
      · exact ⟨k,hkj,Or.inr hk⟩
    choose k hkj hik using prev
    have hP := (h.edge ht i k hik).lie (ih k hkj) h
    refine ⟨Local.link i j,?_⟩
    intro B hb hz
    refine null_choice (h.left hb hz j) (hP.2 B hb hz) ?_
    intro n
    by_cases hj : j n = i n
    · left; simp only [N,E,hj]
    right
    simp only [E,diff,dblLink_bracket,ite_true,ite_eq_right hj,sub_zero]

lemma Low.poly (h : Low C e X Y) (ht : 0 < t) (ha : ShortPoly L A) :
    Preserves X Y A := by
  induction ha with
  | one => exact .one
  | link i j hd => exact h.path ht i j hd
  | sub _ _ h1 h2 => exact h1.sub h2 h
  | mul _ _ h1 h2 => exact h1.mul h2
  | scale _ hc h1 => exact h1.scale h hc

/-- The strengthened local overlap lemma. No uniformity of phases,
    translation invariance, or extensive spectral gap required. -/
theorem local_overlap (ht : 0 < t) (hb : 0 < b) (hp : ∀ n, Positive (H C e n))
    (hx : Approx (H C e) X) (hy : Approx (H C e) Y) (h0 : Null X Y (fun _ => 1))
    (ha : ShortPoly L A) : Null X Y A := by
  have h : Low C e X Y := ⟨hb,hp,hx,hy⟩
  simpa only [Matrix.mul_one] using (h.poly ht ha).2 _ Local.one h0

end Hubbard.GraphPair.Reflect.Extended
