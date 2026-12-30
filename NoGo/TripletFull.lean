module
public import NoGo.TripletUnrestricted
public import NoGo.PairGram
@[expose] public section

/-!
# Complete two-particle density matrix of the extended half-filled model

The singlet convention uses a coefficient of 1/2. Its contribution to the
transition weight of the ordered spin-orbital Gram matrix is thus doubled.
The decomposition uses a common final vector, without any hypothesis that
the singlet-triplet off-diagonal block in the initial state vanishes.
-/

noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset Filter Rotation
open scoped ComplexOrder Topology
variable {Δ R : ℕ} {G : Graph Δ} {l u b w : ℝ}

private lemma opposite_spin_norm (a b : ℂ) :
    ‖a‖^2 + ‖b‖^2 =
      2 * ‖(1/2 : ℂ) * (a-b)‖^2 + ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (a+b)‖^2 := by
  have hp : ‖a+b‖^2 + ‖a-b‖^2 = 2 * (‖a‖^2 + ‖b‖^2) := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
      Complex.add_im,Complex.sub_re,Complex.sub_im]
    ring
  rw [norm_mul,norm_mul,mul_pow,mul_pow,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),inv_pow,Real.sq_sqrt (by norm_num)]
  norm_num [norm_div]
  linarith only [hp]

lemma transition_spin_split (x v : State G) (i j : Site G) :
    (∑ s : Spin, ∑ t : Spin, ‖amplitude x v s t i j‖^2) =
      2 * ‖overlap v (singletBond i j x)‖^2 +
        ∑ a : Fin 3, ‖overlap v (tripletPair i j a x)‖^2 := by
  simp only [Spin, Fin.sum_univ_three, Fin.sum_univ_two, tripletPair, singletBond,
    LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    mul_apply_eq_comp, ov_smul, ov_add, ov_sub, amplitude]
  linarith only [opposite_spin_norm (overlap v (ann (j,1) (ann (i,0) x)))
    (overlap v (ann (j,0) (ann (i,1) x)))]

theorem transition_weight_split (x v : State G) :
    transitionWeight x v =
      2 * (∑ p, ‖overlap v (Singlet.bonds G p x)‖^2) +
      ∑ p, ‖overlap v (allBonds G p x)‖^2 := by
  unfold transitionWeight
  simp only [PairIndex,Mode,AllMode,Fintype.sum_prod_type]
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => transition_spin_split x v i j


private lemma dual_weight_le {ι : Type} [Fintype ι] [DecidableEq ι] (O : ι → Op G)
    (hn : (univ : Finset ι).Nonempty) (x v : State G) (hv : overlap v v = 1) :
    (∑ p, ‖overlap v (O p x)‖^2) ≤ largest O hn x := by
  let c (p : ι) := star (overlap v (O p x))
  let y := ∑ p, c p • O p x
  let t := ∑ p, ‖overlap v (O p x)‖^2
  have ht : dotR v y = t := by
    unfold y t
    rw [dotR_sum]
    refine sum_congr rfl (fun i _ => ?_)
    simp only [c, dotR, ov_smul, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h1 := dot_le_length v y
  rw [ht, length_one hv, one_mul] at h1
  have h2 : dotR y y ≤ largest O hn x * t := by
    have hh := gram_rayleigh O hn x c
    simp only [c,norm_star] at hh
    exact hh
  have h0 : 0 ≤ t := sum_nonneg (fun _ _ => sq_nonneg _)
  have h3 := pow_le_pow_left₀ h0 h1 2
  rw [length_sq] at h3
  change t ≤ _
  rcases h0.eq_or_lt with h|h
  · rw [← h]
    exact (gram_dual_majorant O hn x).1
  exact le_of_mul_le_mul_right (by rw [← sq]; exact h3.trans h2) h

theorem full_pair_le_channels (x : State G) :
    largestFullEigenvalue x ≤ 2 * Singlet.lambda x + unrestricted x := by
  obtain ⟨v,hv,he⟩ := (fullPairGram_dual x).1
  rw [← he, transition_weight_split]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (dual_weight_le (Singlet.bonds G) (Singlet.pairs_nonempty G) x v hv) zero_le_two)
    (dual_weight_le (allBonds G) (all_nonempty G) x v hv)


/-- Uniform over all allowed couplings and all half-filled canonical ground
vectors. The two orbitals carry arbitrary spin and arbitrary separation. -/
theorem unrestricted_full_gram_bound (Δ R : ℕ) {l u b w ρ : ℝ}
    (hl : 0 < l) (hb : 0 < b) (hρ : 0 < ρ) :
    ∃ V : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x : State G),
      V ≤ G.n → G.Bipartite → Canonical (phys C.K C.K C.W) x →
      0 ≤ largestFullEigenvalue x ∧ largestFullEigenvalue x < ρ * G.n := by
  have h3 : 0 < ρ/3 := by positivity
  obtain ⟨A,hA⟩ := Singlet.eigenvalue_bound Δ R (u₀:=u) (w₀:=w) hl hb h3
  obtain ⟨B,hB⟩ := unrestricted_triplet_gram_bound Δ R (u:=u) (w:=w) hl hb h3
  refine ⟨max A B,?_⟩
  intro G C x hV he hg
  obtain ⟨ha,hb'⟩ := max_le_iff.mp hV
  have hs := (hA C ha he x hg).2
  have ht := (hB C x hb' he hg).2
  exact ⟨largestFullEigenvalue_nonneg x,(full_pair_le_channels x).trans_lt
    (by linarith only [hs,ht])⟩

/-- No mixing of the spin and spatial coefficients can evade the uniform bound. -/
theorem unrestricted_full_form_bound (Δ R : ℕ) {l u b w ρ : ℝ}
    (hl : 0 < l) (hb : 0 < b) (hρ : 0 < ρ) :
    ∃ V : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x : State G),
      V ≤ G.n → G.Bipartite → Canonical (phys C.K C.K C.W) x →
      ∀ a : PairIndex G → ℂ,
        dotR (combination x a) (combination x a) ≤ ρ * (G.n : ℝ) * ∑ p, ‖a p‖^2 := by
  obtain ⟨V,hV⟩ := unrestricted_full_gram_bound Δ R (u:=u) (w:=w) hl hb hρ
  refine ⟨V,?_⟩
  intro G C x hG he hg a
  exact (fullPairGram_rayleigh x a).trans
    (mul_le_mul_of_nonneg_right (hV C x hG he hg).2.le (by positivity))


/-- The supremum over the entire set of normalized half-filled ground vectors
obeys Yang's absence criterion along every admissible thermodynamic sequence. -/
theorem unrestricted_full_gram_limit (hl : 0 < l) (hb : 0 < b)
    (G : ℕ → Graph Δ) (C : ∀ n, Couplings (G n) l u b w R)
    (he : ∀ n, (G n).Bipartite) (hG : Tendsto (fun n => (G n).n) atTop atTop) :
    Tendsto (fun n =>
      sSup {y : ℝ | ∃ x : State (G n), Canonical (phys (C n).K (C n).K (C n).W) x ∧
        y = largestFullEigenvalue x} / ((G n).n : ℝ)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨N, hN⟩ := unrestricted_full_gram_bound Δ R (u:=u) (w:=w) hl hb (half_pos hε)
  filter_upwards [hG.eventually (eventually_ge_atTop N)] with n hn
  obtain ⟨x,hx⟩ := Singlet.canonical_exists (phys (C n).K (C n).K (C n).W)
  refine normalized_sup_bound (Nat.cast_pos.mpr (G n).pos) hε ⟨_,x,hx,rfl⟩ ?_
  rintro y ⟨z,hz,rfl⟩
  exact (hN (C n) z hn (he n) hz).imp_right (fun h => h.le)

#print axioms transition_weight_split
#print axioms full_pair_le_channels
#print axioms unrestricted_full_gram_bound
#print axioms unrestricted_full_form_bound
#print axioms unrestricted_full_gram_limit
end Hubbard.GraphPair.Reflect.Extended.Triplet
