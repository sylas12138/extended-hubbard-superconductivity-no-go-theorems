module
public import NoGo.WeakModes
public import NoGo.WeakPeierls

@[expose] public section

/-!
# Uniform finite-volume charge bound near the symmetry point

The two scalar inputs here are the physical second variation with
gauge invariance and a lower bound on the fourth variation. The latter
is derived from augmented quantum kernels separately. There is no
assumed comparison with a spin stiffness at nonzero breaking.
-/

noncomputable section
namespace Hubbard.Ward.Weak
open Finset Torus
variable {L n u v : ℕ} [NeZero L] {γ C D β a : ℝ} {R : Form (Edge L)}

def Fourth {I : Type} [Fintype I] (R : Form (Edge L)) (γ D : ℝ) (f : I → Cell L → ℂ) : Prop :=
  -(D * hs (fun i => aug γ (f i))) ≤
    ∑ i, ∑ j, (square L).paired R (f i) (star (f i)) (star (f j)) (f j)

def budget (C D : ℝ) : ℝ := D * (648 * cap^2) + C * (1152 * cap)

theorem budget_nn (hc : 0 ≤ C) (hd : 0 ≤ D) : 0 ≤ budget C D := by
  have := cap_nonneg
  unfold budget
  positivity

theorem family_bound (hr : (square L).Response R C) (hd : 0 ≤ D)
    (hu : 1 ≤ u) (hv : 8*v ≤ L) (hn : n ≤ u) (huv : u ≤ v)
    (hg : 0 ≤ γ) (hg' : γ*L ≤ 2*u)
    (hq : Fourth R γ D (mode (u:=u) (v:=v) n)) :
    weight L u v ^ 2 * diagR R (probe L n) ≤ (64 * budget C D) * harmonicBand u v := by
  have hb := Links.family hr (mode (u:=u) (v:=v) n) (fun i => amp (rad i.1))
    (mode_bound hu hv hn) hq
  rw [exact_profile hu hv hn huv,diagR_scaling] at hb
  have h := hb.trans (add_le_add (mul_le_mul_of_nonneg_left (profile_hs hu hv hn hg hg') hd)
    (mul_le_mul_of_nonneg_left (profile_cost hu hv hn hg hg') hr.posC))
  unfold budget
  linarith only [h]

/-- The floor suffices because the gradient estimates allow γ L ≤ 2u. -/
def lower (L n : ℕ) (γ : ℝ) := max (max 1 n) ⌊γ*L⌋₊

def cut (L n : ℕ) (γ : ℝ) := max γ (finiteCut L n)

omit [NeZero L] in
theorem lower_spec (hg : 0 ≤ γ) :
    1 ≤ lower L n γ ∧ n ≤ lower L n γ ∧ γ*L ≤ 2*(lower L n γ:ℝ) ∧
    (lower L n γ:ℝ) ≤ max (max 1 (n:ℝ)) (γ*L) := by
  have h1 : 1 ≤ lower L n γ := (le_max_left _ _).trans (le_max_left _ _)
  have hn : n ≤ lower L n γ := (le_max_right _ _).trans (le_max_left _ _)
  have hl : ⌊γ*L⌋₊ ≤ lower L n γ := le_max_right _ _
  refine ⟨h1,hn,?_,?_⟩
  · have hr : (1:ℝ) ≤ lower L n γ := by exact_mod_cast h1
    have ht : (⌊γ*L⌋₊:ℝ) ≤ lower L n γ := by exact_mod_cast hl
    linarith only [Nat.lt_floor_add_one (γ*L),ht,hr]
  · unfold lower
    push_cast
    exact max_le_max le_rfl (Nat.floor_le (by positivity))

theorem cut_pos (L n : ℕ) [NeZero L] (γ : ℝ) : 0 < cut L n γ := by
  have hl : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  exact lt_of_lt_of_le (by unfold finiteCut; positivity) (le_max_right _ _)

theorem lower_cut (hg : 0 ≤ γ) :
    (lower L n γ:ℝ) / L ≤ cut L n γ := by
  unfold cut finiteCut
  rw [div_le_iff₀ (by exact_mod_cast NeZero.pos L : (0:ℝ) < L),
    max_mul_of_nonneg _ _ (Nat.cast_nonneg _),div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne L),
    max_comm]
  exact (lower_spec hg).2.2.2

def testAt (L n : ℕ) [NeZero L] (γ : ℝ) :=
  mode (L:=L) (u:=lower L n γ) (v:=L/8) n

theorem small (hr : (square L).Response R C) (hd : 0 ≤ D) (hg : 0 ≤ γ)
    (hq : 16 * lower L n γ ≤ L → Fourth R γ D (testAt L n γ)) :
    LogBound (17 * budget C D) (cut L n γ) (diagR R (probe L n)) := by
  let u := lower L n γ
  obtain ⟨hu,hn,hg',_⟩ := lower_spec (L:=L) (n:=n) hg
  have hl : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  have hp : (0:ℝ) < u := by exact_mod_cast (show 0 < u from hu)
  have hx := cut_pos L n γ
  refine ⟨hx,fun ht => ?_⟩
  have hcut : (u:ℝ) / L ≤ cut L n γ := lower_cut hg
  have h16 : 16 * u ≤ L := by
    have h : 16 * (u:ℝ) ≤ L := by linarith only [(div_le_iff₀ hl).mp (hcut.trans ht)]
    exact_mod_cast h
  have hv : 8 * (L / 8) ≤ L := by omega
  have huv : u ≤ L / 8 := by omega
  have hlog : 0 ≤ Real.log (1 / cut L n γ) :=
    Real.log_nonneg ((one_le_div hx).mpr (by linarith))
  have htop : 1 + Real.log (1 / cut L n γ) ≤ 17 * harmonicBand u (L/8) := by
    apply le_trans _ (infrared_log hu h16)
    apply add_le_add_right (Real.log_le_log (by positivity) _)
    rw [one_div]
    exact (inv_le_comm₀ hx (by positivity)).mpr (by rwa [inv_div])
  have hk := budget_nn hr.posC hd
  have hf := family_bound hr hd hu hv hn huv hg hg' (hq h16)
  have hh := log_from_family (by positivity : 0 ≤ 64 * budget C D)
    (harmonic_lower (u:=u) (v:=L/8) hu (by omega))
    (weight_lower hu hv) (by positivity) htop hf
  rwa [show 17 * (64 * budget C D) / 64 = 17 * budget C D by ring] at hh

def boundConst (C D : ℝ) := 17 * budget C D + 64*C

theorem boundConst_nn (hc : 0 ≤ C) (hd : 0 ≤ D) : 0 ≤ boundConst C D := by
  have := budget_nn hc hd
  unfold boundConst
  positivity

theorem finite_response (hr : (square L).Response R C) (hd : 0 ≤ D) (hg : 0 ≤ γ)
    (h1 : cut L n γ ≤ 1)
    (hq : 16 * lower L n γ ≤ L → Fourth R γ D (testAt L n γ)) :
    diagR R (probe L n) ≤ boundConst C D / (1 + Real.log (1 / cut L n γ)) := by
  have hx := cut_pos L n γ
  have hlog : 0 ≤ Real.log (1 / cut L n γ) := Real.log_nonneg ((one_le_div hx).mpr h1)
  have hp : 0 < 1 + Real.log (1 / cut L n γ) := by positivity
  rcases le_total (cut L n γ) (1/16) with h|h
  · apply ((small hr hd hg hq).2 h).trans
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg (by norm_num) hr.posC)) hp.le
  · have he : 1 + Real.log (1 / cut L n γ) ≤ 16 := by
      have h16 : 1 / cut L n γ ≤ 16 := (div_le_iff₀ hx).mpr (by linarith)
      linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / cut L n γ), h16]
    apply ((hr.upper _).trans (mul_le_mul_of_nonneg_left (probe_sq n) hr.posC)).trans
    rw [le_div_iff₀ hp,boundConst]
    linarith only [budget_nn hr.posC hd,mul_le_mul_of_nonneg_left he hr.posC]

/-- The factor four is the squared electron generator normalization in
the Nambu doublet. A separate lemma below the response layer must
identify the charge curvature with this second variation. -/
structure Volume (β γ C D : ℝ) (L n : ℕ) [NeZero L] (a : ℝ) where
  R : Form (Edge L)
  response : (square L).Response R C
  physical : β * a = 4 * diagR R (probe L n)
  fourth : 16 * lower L n γ ≤ L → Fourth R γ D (testAt L n γ)

def chargeConst (β C D : ℝ) := 4 * boundConst C D / β

theorem chargeConst_nn (hb : 0 < β) (hc : 0 ≤ C) (hd : 0 ≤ D) :
    0 ≤ chargeConst β C D := by
  have := boundConst_nn hc hd
  unfold chargeConst
  positivity

theorem finite_charge (hb : 0 < β) (hd : 0 ≤ D) (hg : 0 ≤ γ) (h1 : cut L n γ ≤ 1)
    (vol : Volume β γ C D L n a) :
    a ≤ chargeConst β C D / (1 + Real.log (1 / cut L n γ)) := by
  rw [chargeConst,div_right_comm,le_div_iff₀ hb,mul_comm,vol.physical,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (finite_response vol.response hd hg h1 vol.fourth)
    (by norm_num)

theorem charge_log (hb : 0 < β) (hd : 0 ≤ D) (hg : 0 ≤ γ)
    (vol : Volume β γ C D L n a) :
    LogBound (chargeConst β C D) (cut L n γ) a :=
  ⟨cut_pos _ _ _,fun h => finite_charge hb hd hg (by linarith) vol⟩

#print axioms family_bound
#print axioms small
#print axioms finite_charge
#print axioms charge_log
end Hubbard.Ward.Weak
