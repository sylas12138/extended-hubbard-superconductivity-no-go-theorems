module
public import NoGo.DressedCAR
@[expose] public section

/-!
# PR 110 §3. Dressed local charged SU(2) scalars synthesize in `Bundle.Synth`

Every uniformly bounded family of local even operators with nonzero even lowering
charge `2*k` and exact SU(2) spin invariance belongs uniformly to `Bundle.Synth D r k`
at the *same* support radius `r` and with no minimum-volume restriction.

Combining `dressed_synth` with `small_of_synth` (`NoGo.TripletSynthesis`) and
`Law.strong` / `Law.gram_small` (`NoGo.TripletReadout`) yields the full dressed-scalar
no-go theorem (PR 110 Theorem A) on arbitrary bounded-degree bipartite graphs.
-/

noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset Equiv Rotation
variable {Δ r R : ℕ} {l u b w : ℝ}

section Synthesis
variable {D : Bundle Δ}

private lemma synth_doubleCre {M : ℕ} (loc : Fin M → D.Loc r) (L : List (Fin M)) :
    D.Synth r (-(L.length : ℤ))
      (fun i => (L.map (fun a => dag (onsitePair (loc a i).val))).prod) := by
  induction L with
  | nil =>
    convert Bundle.Synth.one (D := D) (r := r) using 1
    · simp
    · funext i; simp
  | cons a L ih =>
    have ha : D.Synth r (-1) (fun i => dag (onsitePair (loc a i).val)) := by
      simpa [adj, weight] using synth_onsite (loc a) true
    have hmul := ha.mul ih
    convert hmul using 1
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring
    · funext i; simp [Pi.mul_apply]

private lemma synth_doubleAnn {M : ℕ} (loc : Fin M → D.Loc r) (L : List (Fin M)) :
    D.Synth r (L.length : ℤ)
      (fun i => (L.map (fun a => onsitePair (loc a i).val)).prod) := by
  induction L with
  | nil =>
    convert Bundle.Synth.one (D := D) (r := r) using 1
    funext i; simp
  | cons a L ih =>
    have ha : D.Synth r 1 (fun i => onsitePair (loc a i).val) := by
      simpa [adj, weight] using synth_onsite (loc a) false
    have hmul := ha.mul ih
    convert hmul using 1
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring
    · funext i; simp [Pi.mul_apply]

private lemma sum_weight_legPat {M : ℕ} (P : Profile M) :
    (∑ m : Fin (legCount P), weight (legPat P m)) =
      ((a1List P).length : ℤ) - ((c1List P).length : ℤ) := by
  change (∑ m : Fin ((c1List P).length + (a1List P).length), weight (legPat P m)) = _
  rw [Fin.sum_univ_add]
  have h1 : (∑ m : Fin (c1List P).length,
      weight (legPat P (Fin.castAdd (a1List P).length m))) = -((c1List P).length : ℤ) := by
    have hconst : ∀ m : Fin (c1List P).length,
        weight (legPat P (Fin.castAdd (a1List P).length m)) = -1 := fun m => by
      simp [legPat, m.isLt, weight]
    simp [hconst]
  have h2 : (∑ m : Fin (a1List P).length,
      weight (legPat P (Fin.natAdd (c1List P).length m))) = ((a1List P).length : ℤ) := by
    have hconst : ∀ m : Fin (a1List P).length,
        weight (legPat P (Fin.natAdd (c1List P).length m)) = 1 := fun m => by
      simp [legPat, weight]
    simp [hconst]
  rw [h1, h2]; ring

/-- General bundle synthesis theorem for arbitrary local charged SU(2) scalars
with uniform operator norm bound `C ≥ 0`. Only `Central` outside `ball r (D.center i)`
is needed for locality. -/
theorem bundle_dressed_synth_of_bound {k : ℤ} {A : D.Ops} {C : ℝ} (hC : 0 ≤ C)
    (haway : ∀ i j, j ∉ ball r (D.center i) → Central (A i) j)
    (hbnd : ∀ i, OpBound (A i) C)
    (hgrade : ∀ i, Grade (2 * k) (A i))
    (hscalar : ∀ i, Scalar (A i)) :
    D.Synth r k A := by
  classical
  let M : ℕ := ballBound Δ r
  have hex (i : D.I) : Nonempty (SiteEnum (ball r (D.center i)) M) :=
    exists_siteEnum (D.center i) (ball r (D.center i)) (ball_card r (D.center i))
  let E : ∀ i : D.I, SiteEnum (ball r (D.center i)) M := fun i => Classical.choice (hex i)
  let loc : Fin M → D.Loc r := fun a i =>
    if h : a.val < (ball r (D.center i)).card then
      ⟨(E i).sites a, mem_ball.mp ((E i).mem_of_lt a h)⟩
    else
      ⟨D.center i, Near.refl r (D.center i)⟩
  have hloc_eq (i : D.I) (a : Fin M) (ha : a.val < (ball r (D.center i)).card) :
      (loc a i).val = (E i).sites a := by
    simp [loc, ha]
  have hprof_eq (i : D.I) (P : Profile M) (hAct : Active (ball r (D.center i)).card P)
      (σ : Spins (legCount P)) :
      profMono (fun a => (loc a i).val) P σ = profMono (E i).sites P σ := by
    have hlt1 : ∀ a : Fin M, P.1 a ≠ 0 → a.val < (ball r (D.center i)).card := by
      intro a ha; by_contra hge; exact ha (hAct a (Nat.le_of_not_lt hge)).1
    have hlt2 : ∀ a : Fin M, P.2 a ≠ 0 → a.val < (ball r (D.center i)).card := by
      intro a ha; by_contra hge; exact ha (hAct a (Nat.le_of_not_lt hge)).2
    unfold profMono doubleCre doubleAnn psiWord
    congr 1
    · congr 1
      · congr 1
        refine List.map_congr_left fun a ha => ?_
        have hp : P.1 a = 2 := mem_c2List ha
        dsimp only
        rw [hloc_eq i a (hlt1 a (by rw [hp]; decide))]
      · congr 2
        funext m
        dsimp only
        congr 1
        unfold legIdx
        split_ifs with hm
        · have hp : P.1 (c1List P)[m.val] = 1 := mem_c1List (List.getElem_mem hm)
          rw [hloc_eq i _ (hlt1 _ (by rw [hp]; decide))]
        · have hm' : m.val - (c1List P).length < (a1List P).length := by
            have := m.isLt; unfold legCount at this; omega
          have hp : P.2 (a1List P)[m.val - (c1List P).length] = 1 :=
            mem_a1List (List.getElem_mem hm')
          rw [hloc_eq i _ (hlt2 _ (by rw [hp]; decide))]
    · congr 1
      refine List.map_congr_left fun a ha => ?_
      have hp : P.2 a = 2 := mem_a2List ha
      dsimp only
      rw [hloc_eq i a (hlt2 a (by rw [hp]; decide))]
  have hexp (i : D.I) :=
    local_profile_expand (E i) hC (haway i) (hbnd i) (hgrade i) (hscalar i)
  choose c hExp hBound hAct0 hGrade0 hInv using hexp
  have hA_eq : A = ∑ P : Profile M,
      (fun i => ∑ σ : Spins (legCount P), c i P σ • profMono (fun a => (loc a i).val) P σ) := by
    funext i
    rw [Finset.sum_apply, hExp i]
    refine sum_congr rfl fun P _ => sum_congr rfl fun σ _ => ?_
    by_cases hAct : Active (ball r (D.center i)).card P
    · rw [hprof_eq i P hAct σ]
    · rw [hAct0 i P σ hAct, zero_smul, zero_smul]
  rw [hA_eq]
  refine Bundle.Synth.sum fun P => ?_
  by_cases hgp : profGrade P = 2 * k
  · let p : ℕ := legCount P / 2
    have h2p : legCount P = 2 * p := legCount_even_of_grade hgp
    let eqv : Fin (2 * p) ≃ Fin (legCount P) := finCongr h2p.symm
    let e' : Fin (2 * p) → Bool := fun m => legPat P (eqv m)
    let y' : Fin (2 * p) → D.Loc r := fun m => loc (legIdx P (eqv m))
    let c' : ∀ _ : D.I, Spins (2 * p) → ℂ := fun i σ => c i P (σ ∘ eqv.symm)
    have hInv' (i : D.I) : SpinInvariant (c' i) := by
      intro S τ
      have hi := hInv i P S (τ ∘ eqv.symm)
      rw [← Equiv.sum_comp (Equiv.arrowCongr eqv (Equiv.refl Spin))] at hi
      refine Eq.trans ?_ hi
      refine sum_congr rfl fun σ _ => ?_
      have hσ : Equiv.arrowCongr eqv (Equiv.refl Spin) σ = σ ∘ eqv.symm := rfl
      rw [hσ]
      congr 1
      exact ((Equiv.prod_comp eqv (fun m => S.entry ((σ ∘ eqv.symm) m) ((τ ∘ eqv.symm) m))).symm.trans
        (prod_congr rfl fun m _ => by simp)).symm
    have hBound' : ∀ i σ, ‖c' i σ‖ ≤ (4 : ℝ) ^ M * C := fun i σ => hBound i P (σ ∘ eqv.symm)
    have hCre : D.Synth r (-((c2List P).length : ℤ))
        (fun i => doubleCre (fun a => (loc a i).val) P) :=
      synth_doubleCre loc (c2List P)
    have hAnn : D.Synth r ((a2List P).length : ℤ)
        (fun i => doubleAnn (fun a => (loc a i).val) P) :=
      synth_doubleAnn loc (a2List P)
    have hMid : D.Synth r (halfExcess e')
        (fun i => ∑ σ : Spins (2 * p), c' i σ • psiWord e' (fun m => (y' m i).val) σ) :=
      synth_spinInvariant p e' y' c' hInv' hBound'
    have hcharge : -((c2List P).length : ℤ) + halfExcess e' + ((a2List P).length : ℤ) = k := by
      apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
      have hsum_e' : (∑ m : Fin (2 * p), weight (e' m)) =
          ((a1List P).length : ℤ) - ((c1List P).length : ℤ) := by
        calc (∑ m : Fin (2 * p), weight (e' m))
            = ∑ m : Fin (legCount P), weight (legPat P m) := Equiv.sum_comp eqv (fun m => weight (legPat P m))
          _ = ((a1List P).length : ℤ) - ((c1List P).length : ℤ) := sum_weight_legPat P
      have h2 := two_mul_halfExcess e'
      rw [hsum_e'] at h2
      unfold profGrade at hgp
      linarith
    have hprod := (hCre.mul hMid).mul hAnn
    rw [hcharge] at hprod
    convert hprod using 1
    funext i
    simp only [Pi.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    symm
    refine Fintype.sum_equiv (Equiv.arrowCongr eqv (Equiv.refl Spin)) _ _ fun σ => ?_
    have hσeq : (Equiv.arrowCongr eqv (Equiv.refl Spin) σ) = σ ∘ eqv.symm := rfl
    rw [hσeq]
    congr 1
    unfold profMono
    congr 1
    congr 1
    unfold psiWord
    congr 1
    apply List.ext_getElem
    · simp [h2p]
    · intro j hj1 hj2
      simp only [List.getElem_ofFn, e', y', Function.comp_apply, eqv, finCongr_apply,
        Fin.cast_mk, finCongr_symm]
  · convert Bundle.Synth.zero (D := D) (r := r) k using 1
    funext i
    simp only [Pi.zero_apply]
    refine sum_eq_zero fun σ _ => ?_
    rw [hGrade0 i P σ hgp, zero_smul]

/-- Bundle synthesis theorem for `LocalUnit` charged SU(2) scalars. -/
theorem bundle_dressed_synth {k : ℤ} {A : D.Ops}
    (hloc : ∀ i, LocalUnit (D.center i) r (A i))
    (hgrade : ∀ i, Grade (2 * k) (A i))
    (hscalar : ∀ i, Scalar (A i)) :
    D.Synth r k A :=
  bundle_dressed_synth_of_bound zero_le_one (fun i j hj => (hloc i).loc.away j hj)
    (fun i => (hloc i).bnd) hgrade hscalar

end Synthesis

/-! ## PR 110 §3 + §4 + §5: Dressed-scalar no-go theorems -/

/-- Every allowed operator in `dressed Δ r k` synthesizes uniformly in `Bundle.Synth`. -/
theorem dressed_synth (Δ r : ℕ) (k : ℤ) :
    Bundle.Synth (context (dressed Δ r k).tag) r k (dressed Δ r k).X :=
  bundle_dressed_synth
    (fun e => e.2.2.property.1)
    (fun e => e.2.2.property.2.1)
    (fun e => e.2.2.property.2.2)

/-- Uniform vanishing of long-segment means for arbitrary local charged dressed SU(2) scalars. -/
theorem dressed_quiet (Δ r R : ℕ) {k : ℤ} (hk : k ≠ 0)
    {l u b w : ℝ} (hl : 0 < l) (hb : 0 < b) :
    (dressed Δ r k).QuietMeans R l u b w :=
  small_of_synth R hl hb (dressed_synth Δ r k) hk

/-- Strong L² vanishing of long-segment averages on arbitrary low-energy states. -/
theorem dressed_strong (Δ r R : ℕ) {k : ℤ} (hk : k ≠ 0)
    {l u b w : ℝ} (hl : 0 < l) (hb : 0 < b) {σ : ℝ} (hσ : 0 < σ) :
    ∃ N : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ {G : Graph Δ} (C : Couplings G l u b w R)
      (x z : State G) (i : Site G) (F : Site G → Op G) {m : ℕ},
      (∀ j, (dressed Δ r k).allows G j (F j)) →
      N ≤ m → m ≤ G.n → G.Bipartite → Canonical (phys C.K C.K C.W) x →
      overlap z z = 1 → deltaE C.K C.W x z ≤ ε →
      dotR (lineOp F m i z) (lineOp F m i z) < σ :=
  (dressed Δ r k).strong (dressed_quiet Δ r R hk hl hb) hb hσ

/-- Uniform `λ_max(G) / V → 0` for the Gram matrix of any local charged dressed SU(2) scalar family
in any half-filled canonical ground state (PR 110 Theorem A). -/
theorem dressed_gram_small (Δ r R : ℕ) {k : ℤ} (hk : k ≠ 0)
    {l u b w : ℝ} (hl : 0 < l) (hb : 0 < b) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x : State G)
      (F : Site G → Op G), N ≤ G.n → G.Bipartite → Canonical (phys C.K C.K C.W) x →
      (∀ j, (dressed Δ r k).allows G j (F j)) →
      0 ≤ occupation F x ∧ occupation F x / G.n < ρ :=
  (dressed Δ r k).gram_small (dressed_quiet Δ r R hk hl hb) hb hρ

/-- Contracting two families transforming under the same unitary representation
gives a `Scalar` operator (for assembling dressed scalars such as `C_I = ∑ T_m R†_m`). -/
lemma Scalar.of_cov_unitary {J : Type} [Fintype J] [DecidableEq J] {G : Graph Δ}
    {U : Frame → J → J → ℂ} {X Y : J → Op G}
    (hunit : ∀ (S : Frame) (j k : J), (∑ i, star (U S i j) * U S i k) = if j = k then 1 else 0)
    (hX : ∀ (S : Frame) (W : Op G), Implements (spin G) S.matrix W → Cov W (U S) X)
    (hY : ∀ (S : Frame) (W : Op G), Implements (spin G) S.matrix W → Cov W (U S) Y) :
    Scalar (∑ i, X i * dag (Y i)) := by
  intro S W hw
  have hx := hX S W hw
  have hy := (hY S W hw).star hw.unitary
  unfold Commute SemiconjBy
  rw [Finset.sum_mul, Finset.mul_sum]
  have hterm (i : J) : X i * dag (Y i) * W =
      ∑ k : J, ∑ j : J, (star (U S i k) * U S i j) • (W * (X j * dag (Y k))) := by
    rw [mul_assoc, hy i, Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_smul_comm, ← mul_assoc, hx i, Finset.sum_mul, Finset.smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, smul_smul, mul_assoc]
  simp only [hterm]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  simp only [← Finset.sum_smul, hunit S k, ite_smul, one_smul, zero_smul, sum_ite_eq,
    mem_univ, ite_true]

#print axioms bundle_dressed_synth_of_bound
#print axioms bundle_dressed_synth
#print axioms dressed_synth
#print axioms dressed_quiet
#print axioms dressed_strong
#print axioms dressed_gram_small
end Hubbard.GraphPair.Reflect.Extended.Triplet
