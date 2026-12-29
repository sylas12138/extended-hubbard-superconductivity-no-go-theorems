module

public import NoGo.Physical

@[expose] public section
noncomputable section

namespace Hubbard.GraphPair.Reflect
open Matrix SpinBasis Finset
open scoped MatrixOrder ComplexOrder

variable {Δ : ℕ} {L : Graph Δ}

/- Adapted in part from §§ B, E of Fauseweh, FullDensity.lean, CC BY 4.0.
Here we prove the canonical-to-full implication for the centered extended
model and arbitrary flux. No prior spectral gap or sector equality is used. -/

def Canonical (H : Op L) (x : State L) : Prop :=
  Admissible x ∧ ∀ v : State L, Admissible v → dotR x (H x) ≤ dotR v (H v)

def AtBottom (H : Op L) (x : State L) : Prop :=
  ∀ v : State L, overlap v v = 1 → dotR x (H x) ≤ dotR v (H v)

variable {H : Op L} {x y : State L}

lemma AtBottom.bound (h : AtBottom H y) (v : State L) :
    dotR y (H y) * dotR v v ≤ dotR v (H v) := by
  by_cases hv : v = 0
  · simp [hv, dotR, overlap]
  have hp := dotR_pos hv
  have h' := h _ (unit_overlap hp)
  rw [unit_scale _ hp] at h'
  exact (le_div_iff₀ hp).mp h'

lemma AtBottom.stationary (h : AtBottom H y)
    (hsym : ∀ a b, dotR a (H b) = dotR b (H a)) (hy : overlap y y = 1) (v : State L) :
    dotR v (H y) = dotR y (H y) * dotR v y := by
  let b := dotR v (H y) - dotR y (H y) * dotR v y
  let c := dotR v (H v) - dotR y (H y) * dotR v v
  have hn (t : ℝ) : 0 ≤ c + t * (2 * b) := by
    have h' := h.bound (v + (t : ℂ) • y)
    simp only [map_add, map_smul, dotR_add, dr_add_left, dr_left, dotR_rmul,
      normalized_dot hy, hsym y v, dotR_comm y v] at h'
    unfold c b
    linarith
  apply sub_eq_zero.mp
  change b = 0
  by_contra hb
  have h' := hn ((-c - 1) / (2 * b))
  rw [div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hb)] at h'
  linarith

theorem AtBottom.equation (h : AtBottom H y)
    (hsym : ∀ a b, dotR a (H b) = dotR b (H a)) (hy : overlap y y = 1) :
    H y = (dotR y (H y) : ℂ) • y := by
  let v := H y - (dotR y (H y) : ℂ) • y
  have hz : dotR v v = 0 := by
    change dotR v (H y - (dotR y (H y) : ℂ) • y) = 0
    rw [dr_sub, dotR_rmul, h.stationary hsym hy v, sub_self]
  exact sub_eq_zero.mp (show v = 0 from by_contra fun hn => (dotR_pos hn).ne' hz)

lemma canonical_piece (hx : Canonical H x) (hy : overlap y y = 1)
    (hs : ∃ S, S.card = L.n ∧ y S ≠ 0) (hmin : AtBottom H y)
    (hsym : ∀ a b, dotR a (H b) = dotR b (H a))
    (hsec : ∀ v, Sector L.n v → Sector L.n (H v)) :
    dotR x (H x) ≤ dotR y (H y) := by
  let v : State L := fun S => if S.card = L.n then y S else 0
  have hv : Sector L.n v := by
    intro S hh
    by_contra hn
    simp [v, hn] at hh
  have hp : 0 < dotR v v := by
    apply dotR_pos
    obtain ⟨S, hS, h⟩ := hs
    intro he
    exact h (by simpa [v, hS] using congrFun he S)
  have he (z : State L) (hz : Sector L.n z) : dotR z y = dotR z v := by
    rw [dotR, dotR, overlap, overlap]
    congr 1
    apply Fintype.sum_congr
    intro S
    by_cases h : z S = 0
    · simp [h]
    · simp [v, hz S h]
  have ht := hmin.stationary hsym hy v
  rw [hsym, dotR_comm y, he _ (hsec v hv), dotR_comm _ v, he _ hv] at ht
  have hu := hx.2 _ ⟨unit_overlap hp, unit_sector hv⟩
  rwa [unit_scale H hp, ht, mul_div_cancel_right₀ _ hp.ne'] at hu

variable {K : Mat (Site L)} {W : Matrix (Site L) (Site L) ℝ}

lemma competitor (hb : L.Bipartite) (hs : Supported K)
    (hk : K.IsHermitian) (hw : W.PosSemidef) (v : State L) (hv : overlap v v = 1) :
    ∃ y : State L, overlap y y = 1 ∧ (∃ S, S.card = L.n ∧ y S ≠ 0) ∧
      dotR y (phys K K W y) ≤ dotR v (phys K K W v) := by
  let A := wT K W 0
  let G := wgen A occ W
  have he (z : State L) :
      ip (transform L z) (G (transform L z)) = dotR z (phys K K W z) := by
    unfold G A
    rw [ph hb hs hw.isHermitian]
    simp only [Complex.ofReal_zero, zero_smul, sub_zero, transform_ip]
  obtain ⟨P,Q,hp,hq,hp1,hq1,_,_,_,_,_,_,_,_,h⟩ :=
    wdup_polar (N:=occ) (wT_hermitian hk hw.isHermitian 0) hw (transform L v)
  have hc := (transform_ip v v).trans (normalized_dot hv)
  have small : ∃ Z : Mat (SpinSet L), Z.PosSemidef ∧ ip Z Z = 1 ∧
      ip Z (G Z) ≤ dotR v (phys K K W v) := by
    change ip P (G P) + ip Q (G Q) ≤ 2 * ip (transform L v) (G (transform L v)) at h
    rw [he] at h
    by_cases hP : ip P (G P) ≤ dotR v (phys K K W v)
    · exact ⟨P,hp,hp1.trans hc,hP⟩
    exact ⟨Q,hq,hq1.trans hc,by linarith only [h,hP]⟩
  obtain ⟨Z,hZ,h1,hle⟩ := small
  obtain ⟨a,ha⟩ := nonzero_diag hZ h1
  obtain ⟨y,rfl⟩ := (transform L).surjective Z
  rw [transform_ip] at h1
  rw [he] at hle
  exact ⟨y,by rw [ov_self,h1,Complex.ofReal_one],transform_diag y a ha,hle⟩


/-- For every canonical minimizer at half filling, all charged
competitors (in the whole Fock space) have at least the same energy.
No parity or sublattice population restriction. -/
theorem canonical_bottom (hb : L.Bipartite) (hs : Supported K) (hk : K.IsHermitian)
    (hw : W.PosSemidef) (hx : Canonical (phys K K W) x) :
    AtBottom (phys K K W) x := by
  let H := phys K K W
  have hcont : Continuous (fun v : State L => dotR v (H v)) :=
    Complex.continuous_re.comp (continuous_overlap_map continuous_id
      H.continuous_of_finiteDimensional)
  obtain ⟨v,hv,hm⟩ := (compact_all L).exists_isMinOn ⟨x,hx.1.1⟩ hcont.continuousOn
  obtain ⟨y,hy,hs',he⟩ := competitor hb hs hk hw v hv
  have hy' : AtBottom H y := fun w h => he.trans (isMinOn_iff.mp hm w h)
  intro w h
  exact (canonical_piece hx hy hs' hy' (phys_symm hk hk hw.isHermitian)
     (fun _ hv => phys_sector _ _ _ hv)).trans (hy' w h)

def e0 (K : Mat (Site L)) (W : Matrix (Site L) (Site L) ℝ) (x : State L) : ℝ :=
  dotR x (phys K K W x)

def deltaE (K : Mat (Site L)) (W : Matrix (Site L) (Site L) ℝ) (x z : State L) : ℝ :=
  e0 K W z - e0 K W x

theorem wgen_positive (hb : L.Bipartite) (hs : Supported K) (hk : K.IsHermitian)
    (hw : W.PosSemidef) (hx : Canonical (phys K K W) x) :
    Positive (wgen (wT K W (e0 K W x)) occ W) := by
  constructor
  · intro A B
    obtain ⟨v,rfl⟩ := (transform L).surjective A
    obtain ⟨w,rfl⟩ := (transform L).surjective B
    rw [ph hb hs hw.isHermitian,ph hb hs hw.isHermitian, transform_ip, transform_ip,
      dotR_comm (_-_) w, dr_sub, dr_sub, dotR_rmul, dotR_rmul,
      phys_symm hk hk hw.isHermitian v w, dotR_comm v w]
  · intro A
    obtain ⟨v,rfl⟩ := (transform L).surjective A
    rw [ph hb hs hw.isHermitian, transform_ip, dr_sub, dotR_rmul, sub_nonneg]
    exact (canonical_bottom hb hs hk hw hx).bound v

def wDoubled (K : Mat (Site L)) (W : Matrix (Site L) (Site L) ℝ) (E : ℝ) :=
  wgen (dup (wT K W E)) (dblOcc L) W

theorem doubled_positive (hb : L.Bipartite) (hs : Supported K) (hk : K.IsHermitian)
    (hw : W.PosSemidef) (hx : Canonical (phys K K W) x) :
    Positive (wDoubled K W (e0 K W x)) :=
  wdup_positive (wgen_positive hb hs hk hw hx)

structure WPolar (K : Mat (Site L)) (W : Matrix (Site L) (Site L) ℝ)
    (x z : State L) (P Q : Mat (SpinSet L)) : Prop where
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
  hxe : ip (blockPlus z P Q) (wDoubled K W (e0 K W x) (blockPlus z P Q)) ≤ 4 * deltaE K W x z
  hye : ip (blockMinus z P Q) (wDoubled K W (e0 K W x) (blockMinus z P Q)) ≤ 4 * deltaE K W x z

theorem wpolar (hb : L.Bipartite) (hs : Supported K) (hk : K.IsHermitian)
    (hw : W.PosSemidef) (x : State L) {z : State L} (hz : overlap z z = 1) :
    ∃ P Q, WPolar K W x z P Q := by
  have hc : ip (adjusted z) (adjusted z) = 1 := (adjusted_ip _ _).trans (normalized_dot hz)
  obtain ⟨P,Q,hp,hq,hp1,hq1,hf,hx,hy,h0,hx1,hy1,hxe,hye,_⟩ :=
    wdup_polar (N:=occ) (wT_hermitian hk hw.isHermitian (e0 K W x)) hw (adjusted z)
  rw [adjusted_wenergy hb hs hw.isHermitian, normalized_dot hz, mul_one] at hxe hye
  rw [hc, mul_one] at hx1 hy1
  exact ⟨P,Q,hp,hq,hp1.trans hc,hq1.trans hc,hf,hx,hy,h0,hx1,hy1,hxe,hye⟩

end Hubbard.GraphPair.Reflect

