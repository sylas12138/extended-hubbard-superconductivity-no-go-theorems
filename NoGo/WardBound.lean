module

public import NoGo.WardProfile

@[expose] public section

/-!
# Finite-volume spin and charge bound from Ward inputs

This theorem starts with the second-variation gauge input and a fourth
family lower bound on the specified modes. The rest of the finite-size
logarithmic estimate is proved, including character sums and the two
different limit orders. It does not assume a sign for R.
-/

noncomputable section
namespace Hubbard.Ward

def FourthLower {V E I : Type} [Fintype E] [Fintype I]
    (G : Links V E) (R : Form E) (D : ℝ) (f : I → V → ℂ) : Prop :=
  -(D * hs (fun i => G.d (f i))) ≤
    ∑ i, ∑ j, G.paired R (f i) (star (f i)) (star (f j)) (f j)

namespace Torus

variable {L u v : ℕ} [NeZero L]
variable {R : Form (Bond L)} {C D : ℝ}

/-- Coefficient before division by the square of the Ward weight. -/
def budget (C D : ℝ) : ℝ := D * (324 * gradCap^2) + C * (288 * gradCap)

theorem budget_nonneg (hc : 0 ≤ C) (hd : 0 ≤ D) : 0 ≤ budget C D := by
  have := gradCap_nonneg
  unfold budget
  positivity

theorem family_bound (hr : (G L).Response R C) (hd : 0 ≤ D)
    (hu : 1 ≤ u) (hv : 8*v ≤ L) (n : ℕ) (hn : n ≤ u)
    (hq : FourthLower (G L) R D (test (u:=u) (v:=v) n)) :
    weight L u v ^ 2 * diagR R (probe L n) ≤ budget C D * harmonicBand u v := by
  have hb := Links.family hr (test (u:=u) (v:=v) n) (fun i => amp (rad i))
    (test_bound n) hq
  rw [exact_profile,diagR_scaling] at hb
  apply hb.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (profile_hs hu hv n hn) hd)
    (mul_le_mul_of_nonneg_left (profile_cost hu n hn) hr.posC)).trans
  exact le_of_eq (by unfold budget; ring)

theorem log_from_family {r K H s t : ℝ} (hk : 0 ≤ K) (hh : 1/2 ≤ H)
    (hs : 8 * H ≤ s) (ht : 0 < t) (hupper : t ≤ 17 * H)
    (hf : s ^ 2 * r ≤ K * H) : r ≤ (17 * K / 64) / t := by
  rcases le_total r 0 with h|h
  · exact h.trans (by positivity)
  have hh' : 0 < H := by linarith
  have he := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hs 2) h).trans hf
  have hnew : 64 * H * r ≤ K := by
    apply le_of_mul_le_mul_right _ hh'
    linarith only [he]
  apply (le_div_iff₀ ht).mpr
  apply (mul_le_mul_of_nonneg_left hupper h).trans
  linarith only [hnew]

/-- The spin response estimate before multiplying by β⁻¹. -/
theorem finite_response (hr : (G L).Response R C) (hd : 0 ≤ D) (n : ℕ)
    (hq : 16 * max 1 n ≤ L →
      FourthLower (G L) R D (test (u:=max 1 n) (v:=L/8) n)) :
    LogBound (17 * budget C D / 64) (finiteCut L n) (diagR R (probe L n)) := by
  let u := max 1 n
  have hu : 1 ≤ u := le_max_left _ _
  have hn : n ≤ u := le_max_right _ _
  have hu' : (0:ℝ) < u := by exact_mod_cast (show 0 < u from hu)
  have hl : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  have he : finiteCut L n = (u:ℝ) / L := by simp [finiteCut,u]
  rw [he]
  refine ⟨by positivity,fun hx => ?_⟩
  have h16 : 16 * u ≤ L := by
    have h : 16 * (u:ℝ) ≤ L := by linarith only [(div_le_iff₀ hl).mp hx]
    exact_mod_cast h
  rw [one_div, inv_div]
  have hv : 8 * (L / 8) ≤ L := by omega
  have hlog : 0 ≤ Real.log ((L:ℝ) / u) :=
    Real.log_nonneg ((one_le_div hu').mpr (by exact_mod_cast (show u ≤ L by omega)))
  exact log_from_family (budget_nonneg hr.posC hd)
    (harmonic_lower (v:=L/8) hu (by omega))
    (weight_lower hu hv) (by positivity) (infrared_log hu h16)
    (family_bound hr hd hu hv n hn (hq h16))

def spinConst (β C D : ℝ) := (17 * budget C D / 64) / β

theorem spinConst_nonneg {β : ℝ} (hb : 0 < β) (hc : 0 ≤ C) (hd : 0 ≤ D) :
    0 ≤ spinConst β C D := by
  unfold spinConst
  have := budget_nonneg hc hd
  positivity

theorem finite_spin (hr : (G L).Response R C) (hd : 0 ≤ D) (n : ℕ)
    (hq : 16 * max 1 n ≤ L →
      FourthLower (G L) R D (test (u:=max 1 n) (v:=L/8) n))
    {β rs : ℝ} (hb : 0 < β) (hspin : β * rs = diagR R (probe L n)) :
    LogBound (spinConst β C D) (finiteCut L n) rs := by
  have h := finite_response hr hd n hq
  rw [← hspin] at h
  refine ⟨h.1,fun hx => ?_⟩
  rw [spinConst,div_right_comm]
  apply (le_div_iff₀ hb).mpr
  rw [mul_comm]
  exact h.2 hx

/-- Exact inputs used by the infrared part of the proof. The generating
Hamiltonian, response derivatives and fourth contact estimates still have
to be supplied. The real response r is the charge free-energy curvature. -/
structure Volume (β C D : ℝ) (L n : ℕ) [NeZero L] (r : ℝ) where
  response : Form (Bond L)
  spin : ℝ
  Zc : ℝ → ℝ
  Zs : ℝ → ℝ
  chargePos : ∀ t, 0 < Zc t
  spinPos : ∀ t, 0 < Zs t
  zero : Zc 0 = Zs 0
  reflected : ∀ t, Zs (-2 * t) ^ 2 ≤ Zc t * Zc (-t)
  chargeCurv : Curvature (free β Zc) r
  spinCurv : Curvature (free β Zs) spin
  second : (G L).Response response C
  spinEq : β * spin = diagR response (probe L n)
  fourth : 16 * max 1 n ≤ L →
    FourthLower (G L) response D (test (u:=max 1 n) (v:=L/8) n)

variable {β r : ℝ} {n : ℕ}

theorem finite_charge (hb : 0 < β) (hd : 0 ≤ D) (data : Volume β C D L n r) :
    LogBound (4 * spinConst β C D) (finiteCut L n) r :=
  (finite_spin data.second hd n data.fourth hb data.spinEq).transfer
    (charge_spin_of_compare hb data.chargePos data.spinPos data.zero
      data.reflected data.chargeCurv data.spinCurv)

open Filter Topology

/-- Uniform, or any admissible sequence approaching zero frequency.
No lower bound is required for this extended-real limsup. -/
theorem charge_single {ι : Type*} {l : Filter ι} [l.NeBot]
    (hb : 0 < β) (hc : 0 ≤ C) (hd : 0 ≤ D)
    {size mode : ι → ℕ} [∀ i, NeZero (size i)] {a : ι → ℝ}
    (hL : Tendsto size l atTop)
    (hn : Tendsto (fun i => (mode i:ℝ) / size i) l (𝓝 0))
    (h : ∀ᶠ i in l, Nonempty (Volume β C D (size i) (mode i) (a i))) :
    limsup (fun i => (a i : EReal)) l ≤ 0 := by
  apply single_IR (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (spinConst_nonneg hb hc hd))
    (finiteCut_tendsto le_rfl hL hn)
  exact h.mono fun i hi => finite_charge hb hd hi.some

/-- The thermodynamic limsup at fixed frequency followed by the
long-wavelength limsup. q is measured in cycles per lattice spacing.
Both derivatives of the free energy have already been taken at each
finite size. -/
theorem charge_iterated {ι κ : Type*} {l : Filter ι} [l.NeBot]
    {m : Filter κ} [m.NeBot]
    (hb : 0 < β) (hc : 0 ≤ C) (hd : 0 ≤ D)
    {size mode : ι → κ → ℕ} [∀ i k, NeZero (size i k)] {a : ι → κ → ℝ}
    {q : ι → ℝ} (hq : Tendsto q l (𝓝 0))
    (hq0 : ∀ᶠ i in l, 0 ≤ q i)
    (hL : ∀ᶠ i in l, Tendsto (size i) m atTop)
    (hn : ∀ᶠ i in l, Tendsto (fun k => (mode i k:ℝ) / size i k) m (𝓝 (q i)))
    (h : ∀ᶠ i in l, ∀ᶠ k in m, Nonempty (Volume β C D (size i k) (mode i k) (a i k))) :
    limsup (fun i => limsup (fun k => (a i k : EReal)) m) l ≤ 0 := by
  apply iterated_IR (x:=fun i k => finiteCut (size i k) (mode i k))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (spinConst_nonneg hb hc hd)) hq
  · filter_upwards [hq0,hL,hn] with i hi hl hm
    exact finiteCut_tendsto hi hl hm
  · exact h.mono fun i hi => hi.mono fun k hk => finite_charge hb hd hk.some

#print axioms finite_response
#print axioms finite_charge
#print axioms charge_single
#print axioms charge_iterated

end Torus
end Hubbard.Ward
