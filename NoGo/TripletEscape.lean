module
public import NoGo.TripletGram
public import NoGo.TripletBarrier
@[expose] public section

/-!
# Uniform segment test and the unrestricted triplet problem
We use the fixed-radius result with one radius selected *before* the graph.
All ordered pairs and all three spin components are included.  The dual vector
is shared by the near and far pieces. No claim of a uniform rate in the radius.
The passage from one cut to all longer cuts follows TripletBarrier.mixed_small.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Matrix Finset Filter SpinBound Measurement
open scoped ComplexOrder Topology
variable {Δ R r : ℕ} {G : Graph Δ} {l u b w : ℝ}

/-- Even noncanonical trial vectors are tested, with total excitation energy. -/
theorem component_cut (Δ R r : ℕ) {l u b w σ : ℝ}
    (hl : 0 < l) (hb : 0 < b) (hσ : 0 < σ) :
    ∃ m : ℕ, 0 < m ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x z : State G) (i : Site G)
        (F : TripFamily G r) (a : Index), m ≤ G.n → G.Bipartite →
        Canonical (phys C.K C.K C.W) x → overlap z z = 1 → deltaE C.K C.W x z ≤ ε →
        dotR z (lineOp (F.D a) m i z) < σ := by
  by_contra! h
  refine triplet_no_start Δ R r (l := l) (u := u) (b := b) (w := w)
    (c0 := σ^2) hl hb (by positivity) ?_
  intro m hm ε hε
  obtain ⟨G,C,x,z,i,F,a,hG,he,hg,hz,hE,hv⟩ := h m hm ε hε
  refine ⟨G,C,x,z,i,F,hG,he,hg,hz,hE,?_⟩
  have hle : σ ≤ ‖expect (lineOp (F.D a) m i) z‖ :=
    hv.trans (Complex.re_le_norm _)
  exact (pow_le_pow_left₀ hσ.le hle 2).trans
    (single_le_sum (f := fun j => ‖expect (lineOp (F.D j) m i) z‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ a))

theorem component_uniform (Δ R r : ℕ) {l u b w σ : ℝ}
    (hl : 0 < l) (hb : 0 < b) (hσ : 0 < σ) :
    ∃ N : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x z : State G) (i : Site G)
        (F : TripFamily G r) (a : Index) {m : ℕ}, N ≤ m → m ≤ G.n → G.Bipartite →
        Canonical (phys C.K C.K C.W) x → overlap z z = 1 → deltaE C.K C.W x z ≤ ε →
        dotR z (lineOp (F.D a) m i z) < σ := by
  obtain ⟨j,hj,ε,hε,hcut⟩ := component_cut Δ R r (u:=u) (w:=w) hl hb (half_pos hσ)
  obtain ⟨N,hN⟩ := exists_nat_gt ((j:ℝ)/(σ/2))
  refine ⟨N+j, ε, hε, ?_⟩
  intro G C x z i F a m hm hG he hg hz hx
  let f (k : ℕ) := dotR z (F.D a (lineSite i k) z)
  have hf (k : ℕ) : f k ≤ 1 :=
    (le_abs_self _).trans (mean_bound (contract_of_bound (F.D_unit a _).bnd) hz)
  have hh (p : ℕ) : (∑ k ∈ range j, f (p+k)) ≤ j*(σ/2) := by
    have h := hcut C x z (lineSite i p) F a (by omega) he hg hz hx
    rw [lineOp_dot,inv_mul_lt_iff₀ (by positivity : (0:ℝ)<j)] at h
    rw [← Fin.sum_univ_eq_sum_range]
    refine le_trans ?_ h.le
    exact le_of_eq (sum_congr rfl (fun k _ => by unfold f; rw [Nat.add_comm,lineSite_add]))
  have hp : 0 < m := by omega
  rw [lineOp_dot,inv_mul_lt_iff₀ (by positivity : (0:ℝ)<m)]
  change ∑ k : Fin m, f k < _
  rw [Fin.sum_univ_eq_sum_range]
  have h := cut_to_long f hj (half_pos hσ).le hf hh m 0
  simp only [zero_add] at h
  have ht := (div_lt_iff₀ (half_pos hσ)).mp
    (hN.trans_le (Nat.cast_le.mpr (by omega : N ≤ m)))
  linarith only [h,ht]

abbrev AllMode (G : Graph Δ) := (Site G × Site G) × Fin 3

def allBonds (G : Graph Δ) (p : AllMode G) : Op G :=
  tripletPair p.1.1 p.1.2 p.2

lemma all_nonempty (G : Graph Δ) : (univ : Finset (AllMode G)).Nonempty :=
  ⟨((⟨0,G.pos⟩,⟨0,G.pos⟩),0),mem_univ _⟩

def unrestricted (x : State G) : ℝ := largest (allBonds G) (all_nonempty G) x

def tailMass (r : ℕ) (x v : State G) : ℝ :=
  ∑ p : AllMode G,
    if p.1.2 ∈ ball r p.1.1 then 0 else ‖overlap v (allBonds G p x)‖^2

lemma split_mass (r : ℕ) (x v : State G) :
    (∑ p : AllMode G, ‖overlap v (allBonds G p x)‖^2) =
    (∑ p : TripletMode G r, ‖overlap v (tripletBonds G r p x)‖^2) + tailMass r x v := by
  let f (q : Site G × Site G) := ∑ s : Fin 3, ‖overlap v (tripletPair q.1 q.2 s x)‖^2
  have he : (∑ p : RangePair G r, f p.val) =
      ∑ q : Site G × Site G, if q.2 ∈ ball r q.1 then f q else 0 := by
    rw [← Finset.sum_subtype (univ.filter (fun q : Site G × Site G => q.2 ∈ ball r q.1))
      (fun q => by simp) f, sum_filter]
  unfold tailMass
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs =>
    lhs
    rw [Fintype.sum_prod_type]
  conv_rhs =>
    rhs
    rw [Fintype.sum_prod_type]
  change (∑ q : Site G × Site G, f q) = (∑ p : RangePair G r, f p.val) + _
  rw [he, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro q _
  by_cases h : q.2 ∈ ball r q.1 <;> simp [h, f, allBonds]

lemma near_dual (r : ℕ) (x v : State G) (hv : overlap v v = 1) :
    (∑ p : TripletMode G r, ‖overlap v (tripletBonds G r p x)‖^2) ≤ tripletLambda r x := by
  let c (p : TripletMode G r) := star (overlap v (tripletBonds G r p x))
  let y := ∑ p, c p • (tripletBonds G r p x)
  let t := ∑ p : TripletMode G r, ‖overlap v (tripletBonds G r p x)‖^2
  have ht : dotR v y = t := by
    unfold y t
    rw [dotR_sum]
    refine sum_congr rfl (fun i _ => ?_)
    simp only [c, dotR, ov_smul, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h1 := dot_le_length v y
  rw [ht, length_one hv, one_mul] at h1
  have h2 : dotR y y ≤ tripletLambda r x * t := by
    have hh := gram_rayleigh (tripletBonds G r) (tripletModes_nonempty G r) x c
    simp only [c, norm_star] at hh
    exact hh
  have h0 : 0 ≤ t := sum_nonneg (fun _ _ => sq_nonneg _)
  have h3 := pow_le_pow_left₀ h0 h1 2
  rw [length_sq] at h3
  change t ≤ _
  rcases h0.eq_or_lt with h|h
  · rw [← h]
    exact (gram_dual_majorant (tripletBonds G r) (tripletModes_nonempty G r) x).1
  exact le_of_mul_le_mul_right (by rw [← sq]; exact h3.trans h2) h

/-- A macroscopic violation forces an extensive dual tail past any preassigned
radius, with no assumption on spin orientation or on fixed pair orbitals. -/
theorem far_witness (Δ R r : ℕ) {l u b w ρ : ℝ}
    (hl : 0 < l) (hb : 0 < b) (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x : State G),
      N ≤ G.n → G.Bipartite → Canonical (phys C.K C.K C.W) x →
      ρ * G.n ≤ unrestricted x →
      ∃ v : State G, overlap v v = 1 ∧ (ρ / 2) * G.n < tailMass r x v := by
  obtain ⟨N, hN⟩ := triplet_gram_bound Δ R r (u:=u) (w:=w) hl hb (half_pos hρ)
  refine ⟨N, ?_⟩
  intro G C x hG he hg hmac
  obtain ⟨_,v,hv,hm⟩ := gram_dual_majorant (allBonds G) (all_nonempty G) x
  rw [split_mass r] at hm
  refine ⟨v,hv,?_⟩
  have hnear := (near_dual r x v hv).trans_lt (hN C x hG he hg).2
  change ρ * (G.n : ℝ) ≤ largest (allBonds G) (all_nonempty G) x at hmac
  linarith only [hnear,hmac,hm]

#print axioms component_uniform
#print axioms far_witness
end Hubbard.GraphPair.Reflect.Extended.Triplet
