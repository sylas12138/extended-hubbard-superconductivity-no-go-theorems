module
public import NoGo.Propagation
public import NoGo.Ground
@[expose] public section
/-! # From the centered, half-filled Hubbard ground state to uniform local overlap

The uniformity proof is by contradiction, as in the single-link argument
in FullDensity.lean lines 4555–4582 by B. Fauseweh (CC BY 4.0).
The class of permitted matrix observables below can include products of
arbitrary fixed degree. The sector minimizer, excitation energy and matrix
polar factors all refer to the actual spinful Hamiltonian.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended
open Matrix Filter
open scoped Topology ComplexOrder
variable {Δ R : ℕ} {t u b w : ℝ}

section Sequences
variable {L : ℕ → Graph Δ} {C : Sequence L t u b w R}
variable {x z : ∀ n, State (L n)} {P Q : Track (fun n => SpinSet (L n))}


theorem polar_overlap (ht : 0 < t) (hb : 0 < b) (he : ∀ n, (L n).Bipartite)
    (hg : ∀ n, Canonical (phys (C n).K (C n).K (C n).W) (x n))
    (h : ∀ n, WPolar (C n).K (C n).W (x n) (z n) (P n) (Q n))
    (hE : Tendsto (fun n => deltaE (C n).K (C n).W (x n) (z n)) atTop (𝓝 0))
    {A : Blocks L} (ha : ShortPoly L A) :
    Null (fun n => blockPlus (z n) (P n) (Q n)) (fun n => blockMinus (z n) (P n) (Q n)) A := by
  let e := fun n => e0 (C n).K (C n).W (x n)
  let G := H C e
  have hp (n : ℕ) : Positive (G n) :=
    doubled_positive (he n) (C n).kzero (C n).kHerm (psd_of_gap hb.le (C n).wGap) (hg n)
  have app (Z : Blocks L) (hz : ∀ n, (Z n).PosSemidef)
      (hm : ∀ n, ip (Z n) (Z n) = 4)
      (hd : ∀ n, ip (Z n) (G n (Z n)) ≤ 4 * deltaE (C n).K (C n).W (x n) (z n)) :
      Approx G Z := by
    refine ⟨hz,hm,?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => (hp n).2 _) hd
    simpa using hE.const_mul (4:ℝ)
  refine local_overlap (C:=C) (e:=e) ht hb hp
    (app _ (fun n => (h n).hx) (fun n => (h n).hx1) (fun n => (h n).hxe))
    (app _ (fun n => (h n).hy) (fun n => (h n).hy1) (fun n => (h n).hye)) ?_ ha
  have hz (n : ℕ) : tau (blockPlus (z n) (P n) (Q n)) (blockMinus (z n) (P n) (Q n)) 1 1 = 0 := by
    rw [tau,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,ip,
      (h n).hx.isHermitian.eq,(h n).h0,trace_zero,Complex.zero_re]
  simp only [Null,hz]
  exact tendsto_const_nhds

end Sequences

lemma delta_nonneg {G : Graph Δ} (C : Couplings G t u b w R) (hb : 0 < b)
    {x z : State G} (he : G.Bipartite) (hg : Canonical (phys C.K C.K C.W) x)
    (hz : overlap z z = 1) : 0 ≤ deltaE C.K C.W x z :=
  sub_nonneg.mpr ((canonical_bottom he C.kzero C.kHerm (psd_of_gap hb.le C.wGap) hg) z hz)

/-- Uniform modulus for every predicate defining a fixed-complexity family of local
observables. This is used below with a single edge and with degree-p orbital words. -/
theorem polar_uniform (Δ R : ℕ) {t u b w : ℝ} (ht : 0 < t) (hb : 0 < b)
    (Good : ∀ G : Graph Δ, Mat (Doubling G) → Prop)
    (hshort : ∀ {L : ℕ → Graph Δ} {A : Blocks L}, (∀ n, Good (L n) (A n)) → ShortPoly L A)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {G : Graph Δ} (C : Couplings G t u b w R)
      (x z : State G) (P Q : Mat (SpinSet G)) (A : Mat (Doubling G)),
      G.Bipartite → Canonical (phys C.K C.K C.W) x → overlap z z = 1 →
      deltaE C.K C.W x z ≤ ε → WPolar C.K C.W x z P Q → Good G A →
      tau (blockPlus z P Q) (blockMinus z P Q) A A ≤ δ := by
  by_contra! h
  choose L C x z P Q A he hg hz hx hp hr hh using
    fun n : ℕ => h (1 / ((n:ℝ)+1)) (by positivity)
  have ht' : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hE : Tendsto (fun n => deltaE (C n).K (C n).W (x n) (z n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop ht')
      (fun n => delta_nonneg (C n) hb (he n) (hg n) (hz n)) hx
  have ha := polar_overlap (C:=C) ht hb he hg hp hE (hshort hr)
  unfold Null at ha
  obtain ⟨n,hn⟩ := (ha.eventually (gt_mem_nhds hd)).exists
  exact hn.not_ge (hh n).le

theorem link_uniform (Δ R : ℕ) {t u b w : ℝ} (ht : 0 < t) (hb : 0 < b)
    (r : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {L : Graph Δ} (C : Couplings L t u b w R) (x z : State L)
      (P Q : Mat (SpinSet L)) (i j : Site L), L.Bipartite →
      Canonical (phys C.K C.K C.W) x → overlap z z = 1 → deltaE C.K C.W x z ≤ ε →
      WPolar C.K C.W x z P Q → Near r i j →
      tau (blockPlus z P Q) (blockMinus z P Q) (dblLink i j) (dblLink i j) ≤ δ := by
  let Good := fun (G : Graph Δ) (A : Mat (Doubling G)) =>
    ∃ i j : Site G, Near r i j ∧ A = dblLink i j
  have hshort {L : ℕ → Graph Δ} {A : Blocks L} (h : ∀ n, Good (L n) (A n)) : ShortPoly L A := by
    choose i j hr he using h
    rw [show A = E i j from funext he]
    exact ShortPoly.link i j hr
  obtain ⟨ε,hε,hh⟩ := polar_uniform Δ R (u:=u) (w:=w) ht hb Good hshort hd
  exact ⟨ε,hε,fun C x z P Q i j he hg hz hE hp hr =>
    hh C x z P Q _ he hg hz hE hp ⟨i,j,hr,rfl⟩⟩

end Hubbard.GraphPair.Reflect.Extended
