module
public import NoGo.Tensor
@[expose] public section

/-! # Invariant tensors of the spin doublet

The proof is elementary. Symmetric tensors of positive degree have no
invariant component, by one-variable polynomial interpolation. The difference
between a tensor and any transposition factors through the alternating form
on those two legs. Iteration gives the spanning assertion for pairings.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended
open Finset Equiv
variable {n p : ℕ}

abbrev Spins (n : ℕ) := Fin n → Spin

def SpinInvariant (c : Spins n → ℂ) : Prop :=
  ∀ (S : Frame) (i : Spins n), (∑ σ, c σ * ∏ k, S.entry (σ k) (i k)) = c i

def eps (a b : Spin) : ℂ :=
  if a=0 then (if b=0 then 0 else 1) else if b=0 then -1 else 0

def matching : (p : ℕ) → Spins (2*p) → ℂ
  | 0, _ => 1
  | p+1, i => eps (i 0) (i 1) * matching p (fun k => i k.succ.succ)

def matched (π : Perm (Fin (2*p))) (i : Spins (2*p)) := matching p (i ∘ π)

lemma sum_spins {β : Type} [AddCommMonoid β] (f : Spins (n+1) → β) :
    (∑ j, f j) = ∑ j : Spin, ∑ k : Spins n, f (Fin.cons j k) := by
  rw [← Fintype.sum_prod_type' (f:=fun (j : Spin) (k : Spins n) => f (Fin.cons j k))]
  exact ((Fin.consEquiv (fun _ : Fin (n+1) => Spin)).sum_comp f).symm

def permSpin (π : Perm (Fin n)) : Perm (Spins n) :=
  ⟨fun i => i ∘ π,fun i => i ∘ π.symm,
    fun i => by funext k; simp, fun i => by funext k; simp⟩

lemma SpinInvariant.permute {c : Spins n → ℂ} (h : SpinInvariant c) (π : Perm (Fin n)) :
    SpinInvariant (fun i => c (i ∘ π)) := by
  intro S i
  dsimp only
  rw [← h S (i ∘ π)]
  conv_rhs => rw [← Equiv.sum_comp (permSpin π)]
  refine sum_congr rfl (fun j _ => ?_)
  exact congrArg (c (j ∘ π) * ·) (Equiv.prod_comp π (fun k => S.entry (j k) (i k))).symm

lemma SpinInvariant.symmetrize {c : Spins n → ℂ} (h : SpinInvariant c) :
    SpinInvariant (fun i => ∑ π : Perm (Fin n), c (i ∘ π)) := by
  intro S i
  simp only [Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl (fun π _ => h.permute π S i)

lemma symmetric_sum (c : Spins n → ℂ) (i : Spins n) (π : Perm (Fin n)) :
    (∑ σ : Perm (Fin n), c ((i ∘ π) ∘ σ)) = ∑ σ : Perm (Fin n), c (i ∘ σ) :=
  Equiv.sum_comp (Equiv.mulLeft π) (fun σ : Perm (Fin n) => c (i ∘ σ))

def upCount (i : Spins n) := Fintype.card {k // i k ≠ 0}

lemma perm_of_upCount {i j : Spins n} (h : upCount i = upCount j) :
    ∃ π : Perm (Fin n), j ∘ π = i := by
  let P := fun k => i k ≠ 0
  let Q := fun k => j k ≠ 0
  have h' : Fintype.card {k // P k} = Fintype.card {k // Q k} := h
  have hc : Fintype.card {k // ¬P k} = Fintype.card {k // ¬Q k} := by
    rw [Fintype.card_subtype_compl P,Fintype.card_subtype_compl Q,h']
  let e := Fintype.equivOfCardEq h'
  let f := Fintype.equivOfCardEq hc
  refine ⟨(sumCompl P).symm.trans ((sumCongr e f).trans (sumCompl Q)),?_⟩
  funext k
  simp only [Function.comp_apply,trans_apply]
  by_cases hk : P k
  · rw [sumCompl_symm_apply_of_pos hk]
    change j (e ⟨k,hk⟩) = i k
    have hj : j (e ⟨k,hk⟩) ≠ 0 := (e ⟨k,hk⟩).property
    have hi : i k ≠ 0 := hk
    exact (show ∀ a b : Spin, a ≠ 0 → b ≠ 0 → a = b by decide) _ _ hj hi
  · rw [sumCompl_symm_apply_of_neg hk]
    change j (f ⟨k,hk⟩) = i k
    exact (not_not.mp (f ⟨k,hk⟩).property).trans (not_not.mp hk).symm

lemma SpinInvariant.pole_zero {c : Spins n → ℂ} (h : SpinInvariant c) (hn : n ≠ 0) :
    c (fun _ => 0) = 0 := by
  let z := Complex.exp (2 * ↑Real.pi * Complex.I / ↑(n+1:ℕ))
  have hz : IsPrimitiveRoot z (n+1) := Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero _)
  let S : Frame := ⟨z,0,by rw [hz.norm'_eq_one (Nat.succ_ne_zero _),norm_zero]; norm_num⟩
  let o : Spins n := fun _ => 0
  have hs := h S o
  rw [sum_eq_single o] at hs
  · have hne := hz.pow_ne_one_of_pos_of_lt hn (Nat.lt_succ_self n)
    have he : c o * z^n = c o := by simpa [S,Frame.entry,o] using hs
    exact (mul_eq_zero.mp (show c o * (z^n-1) = 0 by rw [mul_sub,mul_one,he,sub_self])).resolve_right
      (sub_ne_zero.mpr hne)
  · intro j _ hj
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hj
    have h0 : j k ≠ 0 := hk
    rw [prod_eq_zero (mem_univ k) (show S.entry (j k) (o k) = 0 by simp [Frame.entry,S,h0,o]),
      mul_zero]
  · simp


lemma SpinInvariant.polynomial {c : Spins n → ℂ} (h : SpinInvariant c) (hn : n ≠ 0) :
    (∑ i, Polynomial.C (c i) * Polynomial.X ^ upCount i) = 0 := by
  apply Polynomial.funext
  intro z
  obtain ⟨d,hd⟩ := normalize_frame (a:=1) (b:=z) (Or.inl one_ne_zero)
  rw [mul_one] at hd
  have hd' : d ≠ 0 := by intro e; simp [e] at hd
  let S : Frame := ⟨d,-star (d*z),by rw [norm_neg,norm_star]; exact hd⟩
  have he (i : Spins n) : (∏ k, S.entry (i k) 0) = d^n * z^upCount i := by
    have hp (k : Fin n) : S.entry (i k) 0 = d * (if i k = 0 then 1 else z) := by
      by_cases hk : i k = 0 <;> simp [S,Frame.entry,hk]
    simp only [hp,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    congr 1
    rw [prod_ite]
    simp [upCount,Fintype.card_subtype]
  have hs := h S (fun _ => 0)
  rw [h.pole_zero hn] at hs
  rw [Polynomial.eval_finsetSum,Polynomial.eval_zero]
  apply mul_left_cancel₀ (pow_ne_zero n hd')
  rw [Finset.mul_sum,mul_zero,← hs]
  refine sum_congr rfl (fun i _ => ?_)
  rw [he,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  ring

theorem SpinInvariant.symmetric_zero {c : Spins n → ℂ} (h : SpinInvariant c) (hn : n ≠ 0)
    (hs : ∀ i (π : Perm (Fin n)), c (i ∘ π) = c i) (i : Spins n) :
    c i = 0 := by
  have hpol := congrArg (fun f : Polynomial ℂ => f.coeff (upCount i)) (h.polynomial hn)
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_zero,
    ← sum_filter] at hpol
  let I := univ.filter (fun j : Spins n => upCount i = upCount j)
  have hI : 0 < I.card := card_pos.mpr ⟨i,by simp [I]⟩
  have he : (I.card:ℂ) * c i = 0 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine Eq.trans (sum_congr rfl (fun j hj => ?_)) hpol
    obtain ⟨π,hπ⟩ := perm_of_upCount (mem_filter.mp hj).2
    exact (congrArg c hπ).symm.trans (hs j π)
  exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hI.ne')

theorem SpinInvariant.sum_zero {c : Spins n → ℂ} (h : SpinInvariant c) (hn : n ≠ 0)
    (i : Spins n) : (∑ π : Perm (Fin n), c (i ∘ π)) = 0 :=
  h.symmetrize.symmetric_zero hn (symmetric_sum c) i

def frontSpins (a b : Spin) (i : Spins n) : Spins (n+2) := Fin.cons a (Fin.cons b i)
def backSpins (i : Spins (n+2)) : Spins n := fun k => i k.succ.succ

def contractSpins (c : Spins (n+2) → ℂ) (i : Spins n) : ℂ :=
  c (frontSpins 0 1 i) - c (frontSpins 1 0 i)

lemma Frame.determinant (S : Frame) (a b : Spin) :
    S.entry a 0 * S.entry b 1 - S.entry a 1 * S.entry b 0 = eps a b := by
  have h := S.norm_eq
  rw [Complex.star_def] at h
  fin_cases a <;> fin_cases b <;> norm_num [Frame.entry,eps] <;>
    first | ring1 | linear_combination h | linear_combination -h

lemma split_spins {β : Type} [AddCommMonoid β] (f : Spins (n+2) → β) :
    (∑ j, f j) = ∑ a : Spin, ∑ b : Spin, ∑ k : Spins n, f (frontSpins a b k) := by
  rw [sum_spins]
  exact sum_congr rfl (fun a _ => sum_spins (fun j => f (Fin.cons a j)))

lemma SpinInvariant.contract {c : Spins (n+2) → ℂ} (h : SpinInvariant c) :
    SpinInvariant (contractSpins c) := by
  intro S i
  have hh (σ : Spins (n+2)) :
      c σ * (∏ k, S.entry (σ k) (frontSpins 0 1 i k)) -
      c σ * (∏ k, S.entry (σ k) (frontSpins 1 0 i k)) =
      eps (σ 0) (σ 1) * c σ * ∏ k, S.entry (backSpins σ k) (i k) := by
    rw [← S.determinant]
    simp only [frontSpins,backSpins,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
      Fin.succ_zero_eq_one]
    ring
  conv_rhs => rw [contractSpins,← h S _,← h S (frontSpins 1 0 i),← sum_sub_distrib]
  simp only [hh]
  conv_rhs => rw [split_spins]
  simp [contractSpins,backSpins,frontSpins,Fin.sum_univ_two,eps,add_mul,sum_add_distrib,
    sub_eq_add_neg]


lemma choose_front {a b : Fin (n+2)} (hab : a ≠ b) :
    ∃ π : Perm (Fin (n+2)), π 0 = a ∧ π 1 = b := by
  have hne : 0 ≠ (swap 0 a) b := by
    intro h
    have he := congrArg (swap 0 a) h
    rw [swap_apply_left,swap_apply_self] at he
    exact hab he
  refine ⟨swap 0 a * swap 1 (swap 0 a b),?_,?_⟩
  · rw [Perm.mul_apply,swap_apply_of_ne_of_ne zero_ne_one hne,swap_apply_left]
  · rw [Perm.mul_apply,swap_apply_left,swap_apply_self]

lemma swap_front {α : Type} (i : Fin (n+2) → α) (π : Perm (Fin (n+2))) :
    ((i ∘ π) ∘ swap 0 1) ∘ π.symm = i ∘ swap (π 0) (π 1) := by
  funext k
  simp only [Function.comp_apply,← π.injective.swap_apply,apply_symm_apply]

lemma front_antisym (c : Spins (n+2) → ℂ) (i : Spins (n+2)) :
    c i - c (i ∘ swap 0 1) = eps (i 0) (i 1) * contractSpins c (backSpins i) := by
  have ha : i = frontSpins (i 0) (i 1) (backSpins i) := by
    funext k
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun j => ?_) k) k <;>
      simp [frontSpins,backSpins]
  have hb : i ∘ swap 0 1 = frontSpins (i 1) (i 0) (backSpins i) := by
    funext k
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun j => ?_) k) k
    · simp [frontSpins]
    · simp [frontSpins]
    · have h : j.succ.succ ≠ 1 := by
        change j.succ.succ ≠ (0:Fin (n+1)).succ
        exact fun e => Fin.succ_ne_zero j (Fin.succ_injective _ e)
      simp [frontSpins,backSpins,swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) h]
  rw [hb]
  conv_lhs => lhs; rw [ha]
  generalize i 0 = a
  generalize i 1 = b
  fin_cases a <;> fin_cases b <;> norm_num [eps,contractSpins]

def keepFirst (π : Perm (Fin n)) : Perm (Fin (n+1)) := Perm.decomposeFin.symm (0,π)

@[simp] lemma keepFirst_zero (π : Perm (Fin n)) : keepFirst π 0 = 0 :=
  Perm.decomposeFin_symm_apply_zero _ _

@[simp] lemma keepFirst_succ (π : Perm (Fin n)) (k : Fin n) :
    keepFirst π k.succ = (π k).succ := by
  simp [keepFirst,Perm.decomposeFin_symm_apply_succ]

lemma matched_extend (π : Perm (Fin (2*p))) (i : Spins (2*(p+1))) :
    matched (p:=p+1) (keepFirst (keepFirst π)) i =
      eps (i 0) (i 1) * matched π (backSpins i) := by
  have h1 : keepFirst (keepFirst π) 1 = 1 := keepFirst_succ _ 0 |>.trans
    (congrArg Fin.succ (keepFirst_zero π))
  simp only [matched,matching,Function.comp_apply,keepFirst_zero,h1,keepFirst_succ]
  rfl

end Hubbard.GraphPair.Reflect.Extended
