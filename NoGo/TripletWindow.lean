module
public import NoGo.TripletEscape
public import NoGo.Upstream
@[expose] public section
/-! # A rectangular CAR contraction across any preassigned buffer -/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset SpinBound Measurement
open scoped ComplexOrder
variable {Δ R r : ℕ} {G : Graph Δ} {l u b w : ℝ}

lemma amplitude_contraction {ι κ : Type} [Fintype ι] [Fintype κ]
    {e : ι → Site G} {f : κ → Site G}
    (he : Function.Injective e) (hf : Function.Injective f)
    (s t : Spin) (x v : State G) (hx : overlap x x = 1) (hv : overlap v v = 1) (z : ι → ℂ) :
    ∑ j, ‖∑ i, z i * amplitude x v s t (e i) (f j)‖^2 ≤ ∑ i, ‖z i‖^2 := by
  let a : ι → Mode G := fun i => (e i,s)
  let c : κ → Mode G := fun j => (f j,t)
  have ha : Function.Injective a := fun _ _ h => he (congrArg Prod.fst h)
  have hc : Function.Injective c := fun _ _ h => hf (congrArg Prod.fst h)
  have h := annihilation_weight hc v (lower a z x)
  have hd := lower_norm ha z x
  rw [normalized_dot hv, one_mul] at h
  rw [normalized_dot hx, mul_one] at hd
  refine le_trans ?_ (h.trans ((le_add_of_nonneg_right (dot_nonneg (upper a z x))).trans hd.le))
  exact le_of_eq (sum_congr rfl (fun j _ => by
    simp only [amplitude, lower, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
      map_smul, ov_sum, ov_smul, a, c]))

lemma spin_mass_bound (x v : State G) (i j : Site G) :
    ∑ s : Fin 3, ‖overlap v (tripletPair i j s x)‖^2 ≤
      ∑ s : Spin, ∑ t : Spin, ‖amplitude x v s t i j‖^2 := by
  have h (a b : ℂ) : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (a+b)‖^2 ≤ ‖a‖^2 + ‖b‖^2 := by
    rw [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num)]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
    nlinarith [sq_nonneg (‖a‖-‖b‖)]
  simp only [Spin, Fin.sum_univ_three, Fin.sum_univ_two, tripletPair, LinearMap.smul_apply,
    LinearMap.add_apply, mul_apply_eq_comp, ov_smul, ov_add, amplitude]
  linarith only [h (overlap v (ann (j,1) (ann (i,0) x)))
                    (overlap v (ann (j,0) (ann (i,1) x)))]

def remoteRow (r : ℕ) (x v : State G) (s t : Spin) (i : Site G) : ℝ :=
  ∑ j : Site G, if j ∈ ball r i then 0 else ‖amplitude x v s t i j‖^2

lemma tail_le_rows (r : ℕ) (x v : State G) :
    tailMass r x v ≤ ∑ s : Spin, ∑ t : Spin, ∑ i, remoteRow r x v s t i := by
  unfold tailMass remoteRow
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i : Site G, ∑ j : Site G, ∑ s : Spin, ∑ t : Spin,
       if j ∈ ball r i then 0 else ‖amplitude x v s t i j‖^2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      by_cases h : j ∈ ball r i
      · simp [h]
      · simpa only [ite_eq_right h, allBonds] using spin_mass_bound x v i j
    _ = _ := by
      simp only [Spin, Fin.sum_univ_two, sum_add_distrib]

lemma large_segment {m : ℕ} (hm : 0 < m) (a : Site G → ℝ) (c : ℝ)
    (h : c * (G.n : ℝ) < ∑ i, a i) :
    ∃ o : Site G, c * (m : ℝ) < ∑ k : Fin m, a (lineSite o k) := by
  have hs (k : Fin m) : (∑ o, a (lineSite o k)) = ∑ i, a i :=
    Equiv.sum_comp (Equiv.ofBijective _ (lineSite_perm k)) a
  by_contra! hn
  have hle := sum_le_sum (s := (univ : Finset (Site G))) (fun i _ => hn i)
  rw [sum_comm] at hle
  simp only [hs, sum_const, card_univ, nsmul_eq_mul, Site, Fintype.card_fin] at hle
  have hlt := mul_lt_mul_of_pos_left h (by positivity : 0 < (m:ℝ))
  linarith only [hle, hlt]

/-- A common column set, with no mode within the buffer of any row. -/
def outside (m b : ℕ) (o : Site G) : Finset (Site G) :=
  univ.filter (fun j => ∀ k : Fin m, j ∉ ball b (lineSite o k))

lemma outside_energy (m B : ℕ) (o : Site G) (x v : State G) (s t : Spin) :
    ∑ k : Fin m, remoteRow (3*m+B) x v s t (lineSite o k) ≤
      ∑ k : Fin m, ∑ j ∈ outside m B o, ‖amplitude x v s t (lineSite o k) j‖^2 := by
  refine sum_le_sum fun k _ => ?_
  rw [outside, sum_filter, remoteRow]
  refine sum_le_sum fun j _ => ?_
  by_cases h : j ∈ ball (3*m+B) (lineSite o k)
  · simp only [ite_eq_left h]
    split <;> positivity
  have ho : ∀ p : Fin m, j ∉ ball B (lineSite o p) := by
    intro p hp
    exact h (mem_ball.mpr (((lineSite_close o k p).mono (by omega : 3*(m-1) ≤ 3*m)).trans
      (mem_ball.mp hp)))
  rw [ite_eq_right h, ite_eq_left ho]

theorem remote_window (Δ R m B : ℕ) (hm : 0 < m) {l u b w ρ : ℝ}
    (hl : 0 < l) (hb : 0 < b) (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ {G : Graph Δ} (C : Couplings G l u b w R) (x : State G),
      N ≤ G.n → G.Bipartite → Canonical (phys C.K C.K C.W) x →
      ρ * G.n ≤ unrestricted x →
      ∃ (v : State G) (s t : Spin) (o : Site G), overlap v v = 1 ∧ m ≤ G.n ∧
        (ρ / 8) * (m : ℝ) <
          ∑ k : Fin m, ∑ j ∈ outside m B o, ‖amplitude x v s t (lineSite o k) j‖^2 := by
  obtain ⟨N,hN⟩ := far_witness Δ R (3*m+B) (u:=u) (w:=w) hl hb hρ
  refine ⟨N+m, ?_⟩
  intro G C x hG he hg hc
  obtain ⟨v,hv,ht⟩ := hN C x (by omega) he hg hc
  have hs : ∃ s t : Spin, (ρ/8) * G.n < ∑ i, remoteRow (3*m+B) x v s t i := by
    by_contra! h
    have hu := sum_le_sum (s := (univ : Finset Spin)) (fun s _ =>
      sum_le_sum (s := (univ : Finset Spin)) (fun t _ => h s t))
    simp only [sum_const, card_univ, Spin, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hu
    have hlt := ht.trans_le (tail_le_rows (3*m+B) x v)
    unfold Spin at hlt
    linarith only [hu,hlt]
  obtain ⟨s,t,ht'⟩ := hs
  obtain ⟨o,ho⟩ := large_segment hm _ _ ht'
  exact ⟨v,s,t,o,hv,by omega,ho.trans_le (outside_energy m B o x v s t)⟩

#print axioms amplitude_contraction
#print axioms remote_window
end Hubbard.GraphPair.Reflect.Extended.Triplet
