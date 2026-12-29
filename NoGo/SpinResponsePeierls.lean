module

public import NoGo.SpinResponsePath

@[expose] public section

/-!
# Weighted Peierls paths, gauge rules, and spin-axis response in an abstract sector

In an arbitrary finite matrix sector `Op ι = Matrix ι ι ℂ`, this module builds
exact Peierls-weighted bond Hamiltonians with arbitrary complex orbital phases
and spin factors `(α_up, α_dn)` (specializing to `(-1/2, 1/2)` for spin and
`(1, 1)` for charge, matching `NoGo/Twist.lean`).

From the abstract unitary gauge rule (`adjointBy (gaugeU α_up α_dn f)`) and
global π spin-flip rule (`adjointBy flipU`), it proves:
- Exact Hermiticity, first and second derivatives along every real link profile `h`,
  with automatic cancellation of mixed-edge second derivatives.
- Exact uniform edge-contact norm bound `‖T_spin β e‖ ≤ β * b`.
- `RealFamily` instantiation yielding `Curvature`, `spinEq`, `Links.Response`,
  and the Gibbs gradient-current bound `Current` for the spin axis.
- Explicit `Curvature` for the charge path without any evenness assumption.
-/

noncomputable section

namespace Hubbard.Ward.SpinResponse

open Hubbard.Ward Hubbard.Ward.Spectral NormedSpace Matrix Finset Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology

section BondCalculus

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Hermitian Peierls bond term `e^{i θ} B + e^{-i θ} Bᴴ`. -/
def bondTerm (θ : ℝ) (B : Op ι) : Op ι :=
  Complex.exp ((θ : ℂ) * Complex.I) • B +
  Complex.exp (-((θ : ℂ) * Complex.I)) • Bᴴ

/-- First `t`-derivative of `s ↦ bondTerm (s * θ) B`. -/
def bondDeriv (θ : ℝ) (B : Op ι) (t : ℝ) : Op ι :=
  ((θ : ℂ) * Complex.I * Complex.exp (((t * θ : ℝ) : ℂ) * Complex.I)) • B +
  (-((θ : ℂ) * Complex.I) * Complex.exp (-(((t * θ : ℝ) : ℂ) * Complex.I))) • Bᴴ

lemma star_exp_real_mul_I (θ : ℝ) :
    star (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp (-((θ : ℂ) * Complex.I)) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring_nf

lemma bondTerm_isHermitian (θ : ℝ) (B : Op ι) : (bondTerm θ B).IsHermitian := by
  have hneg : star (Complex.exp (-((θ : ℂ) * Complex.I))) = Complex.exp ((θ : ℂ) * Complex.I) := by
    simpa [neg_mul] using star_exp_real_mul_I (-θ)
  change star (bondTerm θ B) = bondTerm θ B
  simp only [bondTerm, star_add, star_smul, star_exp_real_mul_I, hneg,
    Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
  rw [add_comm]

lemma bondTerm_zero (B : Op ι) : bondTerm 0 B = B + Bᴴ := by
  simp [bondTerm]

lemma bondTerm_neg (θ : ℝ) (B : Op ι) :
    bondTerm (-θ) B =
      Complex.exp (-((θ : ℂ) * Complex.I)) • B +
      Complex.exp ((θ : ℂ) * Complex.I) • Bᴴ := by
  simp [bondTerm]

lemma adjointBy_bondTerm (U : unitary (Op ι)) (θ φ : ℝ) {B : Op ι}
    (hB : adjointBy U B = Complex.exp ((φ : ℂ) * Complex.I) • B) :
    adjointBy U (bondTerm θ B) = bondTerm (θ + φ) B := by
  have hBstar : adjointBy U Bᴴ = Complex.exp (-((φ : ℂ) * Complex.I)) • Bᴴ := by
    rw [← Matrix.star_eq_conjTranspose, adjointBy_star, hB, star_smul, star_exp_real_mul_I,
      Matrix.star_eq_conjTranspose]
  simp only [bondTerm, map_add, map_smul, hB, hBstar, smul_smul, ← Complex.exp_add]
  congr 2 <;> push_cast <;> ring

private def smulOpCLM (B : Op ι) : ℂ →L[ℝ] Op ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => z • B
      map_add' := fun z w => add_smul z w B
      map_smul' := fun r z => by
        change ((r : ℂ) * z) • B = r • (z • B)
        rw [mul_smul, Complex.coe_smul] }

private lemma hasDerivAt_cexp_real_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * c))
      (c * Complex.exp ((t : ℂ) * c)) t := by
  have h := hasDerivAt_exp_smul_const c t
  have heq : (fun s : ℝ => NormedSpace.exp (s • c)) =
      (fun s : ℝ => Complex.exp ((s : ℂ) * c)) := by
    funext s
    rw [← Complex.exp_eq_exp_ℂ, Complex.real_smul]
  rw [heq, ← Complex.exp_eq_exp_ℂ, Complex.real_smul, mul_comm] at h
  exact h

private lemma hasDerivAt_cexp_smul (c : ℂ) (B : Op ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * c) • B)
      ((c * Complex.exp ((t : ℂ) * c)) • B) t := by
  simpa [Function.comp_def, smulOpCLM] using
    (smulOpCLM B).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_cexp_real_mul c t)

lemma hasDerivAt_bondTerm (θ : ℝ) (B : Op ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ => bondTerm (s * θ) B) (bondDeriv θ B t) t := by
  have h1 := hasDerivAt_cexp_smul ((θ : ℂ) * Complex.I) B t
  have h2 := hasDerivAt_cexp_smul (-((θ : ℂ) * Complex.I)) Bᴴ t
  have hsum : HasDerivAt
      (fun s : ℝ => Complex.exp ((s : ℂ) * ((θ : ℂ) * Complex.I)) • B +
        Complex.exp ((s : ℂ) * -((θ : ℂ) * Complex.I)) • Bᴴ)
      (((θ : ℂ) * Complex.I * Complex.exp ((t : ℂ) * ((θ : ℂ) * Complex.I))) • B +
        (-((θ : ℂ) * Complex.I) * Complex.exp ((t : ℂ) * -((θ : ℂ) * Complex.I))) • Bᴴ) t :=
    h1.add h2
  have hfun : (fun s : ℝ => Complex.exp ((s : ℂ) * ((θ : ℂ) * Complex.I)) • B +
      Complex.exp ((s : ℂ) * -((θ : ℂ) * Complex.I)) • Bᴴ) =
      (fun s : ℝ => bondTerm (s * θ) B) := by
    funext s
    simp only [bondTerm, Complex.ofReal_mul]
    congr 2 <;> ring
  have hval : ((θ : ℂ) * Complex.I * Complex.exp ((t : ℂ) * ((θ : ℂ) * Complex.I))) • B +
      (-((θ : ℂ) * Complex.I) * Complex.exp ((t : ℂ) * -((θ : ℂ) * Complex.I))) • Bᴴ =
      bondDeriv θ B t := by
    simp only [bondDeriv, Complex.ofReal_mul]
    congr 2 <;> ring
  rwa [hfun, hval] at hsum

lemma bondDeriv_zero (θ : ℝ) (B : Op ι) :
    bondDeriv θ B 0 = (θ : ℂ) • (Complex.I • (B - Bᴴ)) := by
  simp only [bondDeriv, zero_mul, Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one,
    smul_sub, smul_smul]
  rw [sub_eq_add_neg, neg_smul]

lemma hasDerivAt_bondDeriv_zero (θ : ℝ) (B : Op ι) :
    HasDerivAt (bondDeriv θ B) (-((θ ^ 2 : ℝ) : ℂ) • (B + Bᴴ)) 0 := by
  let c : ℂ := (θ : ℂ) * Complex.I
  have h1 := hasDerivAt_cexp_smul c (c • B) 0
  have h2 := hasDerivAt_cexp_smul (-c) ((-c) • Bᴴ) 0
  have hsum : HasDerivAt
      (fun s : ℝ => Complex.exp ((s : ℂ) * c) • (c • B) +
        Complex.exp ((s : ℂ) * -c) • ((-c) • Bᴴ))
      ((c * Complex.exp ((0 : ℂ) * c)) • (c • B) +
        (-c * Complex.exp ((0 : ℂ) * -c)) • ((-c) • Bᴴ)) 0 :=
    h1.add h2
  have hfun : (fun s : ℝ => Complex.exp ((s : ℂ) * c) • (c • B) +
      Complex.exp ((s : ℂ) * -c) • ((-c) • Bᴴ)) = bondDeriv θ B := by
    funext s
    simp only [bondDeriv, c, smul_smul, Complex.ofReal_mul]
    congr 1
    · congr 1
      rw [mul_comm (Complex.exp _)]
      congr 1
      congr 1
      ring
    · congr 1
      rw [mul_comm (Complex.exp _)]
      congr 1
      congr 1
      ring
  have hval : (c * Complex.exp ((0 : ℂ) * c)) • (c • B) +
      (-c * Complex.exp ((0 : ℂ) * -c)) • ((-c) • Bᴴ) =
      -((θ ^ 2 : ℝ) : ℂ) • (B + Bᴴ) := by
    simp only [zero_mul, neg_zero, Complex.exp_zero, mul_one, smul_smul, c, neg_mul, mul_neg,
      neg_neg, Complex.ofReal_pow]
    have hc2 : (θ : ℂ) * Complex.I * ((θ : ℂ) * Complex.I) = -((θ : ℂ) ^ 2) := by
      calc
        (θ : ℂ) * Complex.I * ((θ : ℂ) * Complex.I)
            = (θ : ℂ) ^ 2 * (Complex.I * Complex.I) := by ring
        _ = -((θ : ℂ) ^ 2) := by rw [Complex.I_mul_I]; ring
    rw [hc2, neg_smul, neg_smul, ← neg_add, ← smul_add, neg_smul]
  rwa [hfun, hval] at hsum

private def realSmulOpCLM (r : ℝ) : Op ι →L[ℝ] Op ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => r • M
      map_add' := fun M N => smul_add r M N
      map_smul' := fun s M => smul_comm r s M }

private lemma hasDerivAt_real_smul_op (r : ℝ) {F : ℝ → Op ι} {D : Op ι} {t : ℝ}
    (h : HasDerivAt F D t) :
    HasDerivAt (fun s => r • F s) (r • D) t := by
  simpa [Function.comp_def, realSmulOpCLM] using
    (realSmulOpCLM r).hasFDerivAt.comp_hasDerivAt t h

private lemma hasDerivAt_finset_sum {E : Type} (s : Finset E)
    {F : E → ℝ → Op ι} {D : E → Op ι} {t : ℝ}
    (h : ∀ e ∈ s, HasDerivAt (F e) (D e) t) :
    HasDerivAt (fun x => ∑ e ∈ s, F e x) (∑ e ∈ s, D e) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using hasDerivAt_const t (0 : Op ι)
  | @insert e s he ih =>
    have h1 := h e (mem_insert_self e s)
    have h2 := ih fun e' he' => h e' (mem_insert_of_mem he')
    have hadd : HasDerivAt (fun x => F e x + ∑ e' ∈ s, F e' x) (D e + ∑ e' ∈ s, D e') t :=
      h1.add h2
    simpa only [Finset.sum_insert he] using hadd

end BondCalculus

section AbstractPeierls

variable {V E ι : Type} [Fintype E] [Fintype ι] [DecidableEq ι]

/-- Abstract finite-sector spinful hopping+interaction model with Peierls bond operators,
diagonal spin-dependent gauge unitaries, and a global π spin-flip unitary.
Arbitrary complex orbital phases are carried inside `B_up` and `B_dn`. -/
structure AbstractPeierls (G : Links V E) (ι : Type) [Fintype ι] [DecidableEq ι] (b : ℝ) where
  H₀ : Op ι
  B_up : E → Op ι
  B_dn : E → Op ι
  H₀_herm : H₀.IsHermitian
  gaugeU : ℝ → ℝ → (V → ℝ) → unitary (Op ι)
  flipU : unitary (Op ι)
  gauge_H₀ : ∀ α_up α_dn f, adjointBy (gaugeU α_up α_dn f) H₀ = H₀
  gauge_up : ∀ α_up α_dn f e,
    adjointBy (gaugeU α_up α_dn f) (B_up e) =
      Complex.exp (((α_up * dR G f e : ℝ) : ℂ) * Complex.I) • B_up e
  gauge_dn : ∀ α_up α_dn f e,
    adjointBy (gaugeU α_up α_dn f) (B_dn e) =
      Complex.exp (((α_dn * dR G f e : ℝ) : ℂ) * Complex.I) • B_dn e
  flip_H₀ : adjointBy flipU H₀ = H₀
  flip_up : ∀ e, adjointBy flipU (B_up e) = B_dn e
  flip_dn : ∀ e, adjointBy flipU (B_dn e) = B_up e
  pos_b : 0 ≤ b
  bound_up : ∀ e, ‖B_up e‖ ≤ b
  bound_dn : ∀ e, ‖B_dn e‖ ≤ b

namespace AbstractPeierls

variable {G : Links V E} {b : ℝ} (P : AbstractPeierls G ι b)

/-- Peierls-weighted Hamiltonian with spin weights `(α_up, α_dn)` and real link field `h`. -/
def ham (α_up α_dn : ℝ) (h : E → ℝ) : Op ι :=
  P.H₀ + ∑ e, (bondTerm (α_up * h e) (P.B_up e) + bondTerm (α_dn * h e) (P.B_dn e))

/-- Boltzmann exponent `K = -β H` for spin weights `(α_up, α_dn)` and real link field `h`. -/
def K_gen (β α_up α_dn : ℝ) (h : E → ℝ) : Op ι :=
  (-β : ℝ) • P.ham α_up α_dn h

/-- Spin-axis Peierls path with exact `Twist.lean` factors `(-1/2, 1/2)`. -/
def K_spin (β : ℝ) (h : E → ℝ) : Op ι := P.K_gen β (-1 / 2 : ℝ) (1 / 2 : ℝ) h

/-- Charge Peierls path with exact `Twist.lean` factors `(1, 1)`. -/
def K_charge (β : ℝ) (h : E → ℝ) : Op ι := P.K_gen β 1 1 h

/-- First-derivative edge operator `X_e = ∂_{h_e} K|_{h=0}` for weights `(α_up, α_dn)`. -/
def X_gen (β α_up α_dn : ℝ) (e : E) : Op ι :=
  (-β : ℂ) •
    (((α_up : ℂ) • (Complex.I • (P.B_up e - (P.B_up e)ᴴ))) +
     ((α_dn : ℂ) • (Complex.I • (P.B_dn e - (P.B_dn e)ᴴ))))

/-- Second-derivative contact edge operator `T_e = ∂²_{h_e} K|_{h=0}` for weights `(α_up, α_dn)`. -/
def T_gen (β α_up α_dn : ℝ) (e : E) : Op ι :=
  (β : ℂ) •
    ((((α_up ^ 2 : ℝ) : ℂ) • (P.B_up e + (P.B_up e)ᴴ)) +
     (((α_dn ^ 2 : ℝ) : ℂ) • (P.B_dn e + (P.B_dn e)ᴴ)))

def X_spin (β : ℝ) (e : E) : Op ι := P.X_gen β (-1 / 2 : ℝ) (1 / 2 : ℝ) e
def T_spin (β : ℝ) (e : E) : Op ι := P.T_gen β (-1 / 2 : ℝ) (1 / 2 : ℝ) e

/-- Spin partition function along the ray `t ↦ K_spin β (t • h)`. -/
def spinZ (β : ℝ) (h : E → ℝ) (t : ℝ) : ℝ := part (fun s => P.K_spin β (s • h)) t

/-- Charge partition function along the ray `t ↦ K_charge β (t • h)`. -/
def chargeZ (β : ℝ) (h : E → ℝ) (t : ℝ) : ℝ := part (fun s => P.K_charge β (s • h)) t

lemma ham_isHermitian (α_up α_dn : ℝ) (h : E → ℝ) :
    (P.ham α_up α_dn h).IsHermitian := by
  change star (P.ham α_up α_dn h) = P.ham α_up α_dn h
  unfold ham
  rw [star_add, star_sum, Matrix.star_eq_conjTranspose, P.H₀_herm.eq]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  rw [star_add, Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
    (bondTerm_isHermitian _ _).eq, (bondTerm_isHermitian _ _).eq]

lemma K_gen_isHermitian (β α_up α_dn : ℝ) (h : E → ℝ) :
    (P.K_gen β α_up α_dn h).IsHermitian := by
  change star (P.K_gen β α_up α_dn h) = P.K_gen β α_up α_dn h
  rw [K_gen, star_smul, star_trivial, Matrix.star_eq_conjTranspose,
    (P.ham_isHermitian α_up α_dn h).eq]

lemma K_gen_zero (β α_up α_dn : ℝ) :
    P.K_gen β α_up α_dn 0 = (-β : ℝ) • (P.H₀ + ∑ e, ((P.B_up e + (P.B_up e)ᴴ) +
      (P.B_dn e + (P.B_dn e)ᴴ))) := by
  simp [K_gen, ham, bondTerm_zero]

lemma chargeZ_zero_eq_spinZ_zero (β : ℝ) (h : E → ℝ) :
    P.chargeZ β h 0 = P.spinZ β h 0 := by
  simp [chargeZ, spinZ, part, K_charge, K_spin, K_gen_zero]

lemma spinZ_pos [Nonempty ι] (β : ℝ) (h : E → ℝ) (t : ℝ) : 0 < P.spinZ β h t :=
  part_pos (A := fun s => P.K_spin β (s • h)) (P.K_gen_isHermitian β _ _ _)

lemma chargeZ_pos [Nonempty ι] (β : ℝ) (h : E → ℝ) (t : ℝ) : 0 < P.chargeZ β h t :=
  part_pos (A := fun s => P.K_charge β (s • h)) (P.K_gen_isHermitian β _ _ _)

/-- Exact gauge transformation of the Peierls Hamiltonian under `gaugeU`. -/
theorem ham_gauge (α_up α_dn : ℝ) (h : E → ℝ) (f : V → ℝ) :
    P.ham α_up α_dn (h + dR G f) = adjointBy (P.gaugeU α_up α_dn f) (P.ham α_up α_dn h) := by
  unfold ham
  rw [map_add, map_sum, P.gauge_H₀]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  rw [map_add,
    adjointBy_bondTerm _ _ _ (P.gauge_up α_up α_dn f e),
    adjointBy_bondTerm _ _ _ (P.gauge_dn α_up α_dn f e)]
  simp only [Pi.add_apply, mul_add]

theorem K_gen_gauge (β α_up α_dn : ℝ) (h : E → ℝ) (f : V → ℝ) :
    P.K_gen β α_up α_dn (h + dR G f) =
      adjointBy (P.gaugeU α_up α_dn f) (P.K_gen β α_up α_dn h) := by
  rw [K_gen, K_gen, P.ham_gauge, ← Complex.coe_smul, ← Complex.coe_smul, map_smul]

/-- Exact global π spin-flip reversal of the spin-axis Hamiltonian (with arbitrary
complex orbital phases). -/
theorem ham_spin_flip (h : E → ℝ) :
    P.ham (-1 / 2 : ℝ) (1 / 2 : ℝ) (-h) =
      adjointBy P.flipU (P.ham (-1 / 2 : ℝ) (1 / 2 : ℝ) h) := by
  unfold ham
  rw [map_add, map_sum, P.flip_H₀]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  have hup_star : adjointBy P.flipU (P.B_up e)ᴴ = (P.B_dn e)ᴴ := by
    rw [← Matrix.star_eq_conjTranspose, adjointBy_star, P.flip_up, Matrix.star_eq_conjTranspose]
  have hdn_star : adjointBy P.flipU (P.B_dn e)ᴴ = (P.B_up e)ᴴ := by
    rw [← Matrix.star_eq_conjTranspose, adjointBy_star, P.flip_dn, Matrix.star_eq_conjTranspose]
  have h1 : (-1 / 2 : ℝ) * (-h) e = (1 / 2 : ℝ) * h e := by simp [Pi.neg_apply]; ring
  have h2 : (1 / 2 : ℝ) * (-h) e = (-1 / 2 : ℝ) * h e := by simp [Pi.neg_apply]; ring
  rw [h1, h2]
  simp only [map_add, bondTerm, map_smul, P.flip_up, P.flip_dn, hup_star, hdn_star]
  rw [add_comm]

theorem K_spin_flip (β : ℝ) (h : E → ℝ) :
    P.K_spin β (-h) = adjointBy P.flipU (P.K_spin β h) := by
  rw [K_spin, K_spin, K_gen, K_gen, P.ham_spin_flip, ← Complex.coe_smul, ← Complex.coe_smul,
    map_smul]

/-- Exact first and second derivatives of `t ↦ K_gen β α_up α_dn (t • h)`,
with zero mixed-edge second derivatives. -/
theorem K_gen_pathDeriv (β α_up α_dn : ℝ) (h : E → ℝ) :
    ∃ B : ℝ → Op ι,
      (∀ s, HasDerivAt (fun t => P.K_gen β α_up α_dn (t • h)) (B s) s) ∧
      B 0 = ∑ e, (h e : ℂ) • P.X_gen β α_up α_dn e ∧
      HasDerivAt B (∑ e, ((h e ^ 2 : ℝ) : ℂ) • P.T_gen β α_up α_dn e) 0 := by
  let B : ℝ → Op ι := fun t =>
    (-β : ℝ) • ∑ e, (bondDeriv (α_up * h e) (P.B_up e) t +
      bondDeriv (α_dn * h e) (P.B_dn e) t)
  refine ⟨B, ?_, ?_, ?_⟩
  · intro s
    have hsum : HasDerivAt
        (fun t => ∑ e, (bondTerm (t * (α_up * h e)) (P.B_up e) +
          bondTerm (t * (α_dn * h e)) (P.B_dn e)))
        (∑ e, (bondDeriv (α_up * h e) (P.B_up e) s +
          bondDeriv (α_dn * h e) (P.B_dn e) s)) s :=
      hasDerivAt_finset_sum univ fun e _ =>
        (hasDerivAt_bondTerm _ _ s).add (hasDerivAt_bondTerm _ _ s)
    have hham := hsum.const_add P.H₀
    have hK := hasDerivAt_real_smul_op (-β) hham
    have heq : (fun t => (-β : ℝ) • (P.H₀ + ∑ e, (bondTerm (t * (α_up * h e)) (P.B_up e) +
        bondTerm (t * (α_dn * h e)) (P.B_dn e)))) =
        (fun t => P.K_gen β α_up α_dn (t • h)) := by
      funext t
      simp only [K_gen, ham, Pi.smul_apply, smul_eq_mul]
      congr 2
      refine sum_congr rfl fun e _ => ?_
      rw [mul_left_comm t α_up, mul_left_comm t α_dn]
    rwa [heq] at hK
  · simp only [B, bondDeriv_zero, X_gen, Complex.ofReal_mul]
    rw [← Complex.coe_smul, Finset.smul_sum]
    refine sum_congr rfl fun e _ => ?_
    simp only [smul_add, smul_smul, Complex.ofReal_neg]
    congr 1
    · congr 1; ring
    · congr 1; ring
  · have hsum : HasDerivAt
        (fun t => ∑ e, (bondDeriv (α_up * h e) (P.B_up e) t +
          bondDeriv (α_dn * h e) (P.B_dn e) t))
        (∑ e, (-(((α_up * h e) ^ 2 : ℝ) : ℂ) • (P.B_up e + (P.B_up e)ᴴ) +
          -(((α_dn * h e) ^ 2 : ℝ) : ℂ) • (P.B_dn e + (P.B_dn e)ᴴ))) 0 :=
      hasDerivAt_finset_sum univ fun e _ =>
        (hasDerivAt_bondDeriv_zero _ _).add (hasDerivAt_bondDeriv_zero _ _)
    have hB := hasDerivAt_real_smul_op (-β) hsum
    convert hB using 1
    rw [← Complex.coe_smul, Finset.smul_sum]
    refine sum_congr rfl fun e _ => ?_
    simp only [T_gen, mul_pow, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg]
    module

omit [Fintype E] in
/-- Norm bound on the general second-variation contact operator `T_gen`. -/
theorem norm_T_gen_le {β : ℝ} (hβ : 0 ≤ β) (α_up α_dn : ℝ) (e : E) :
    ‖P.T_gen β α_up α_dn e‖ ≤ β * (2 * (α_up ^ 2 + α_dn ^ 2) * b) := by
  have hup : ‖P.B_up e + (P.B_up e)ᴴ‖ ≤ 2 * b := by
    have h1 := norm_add_le (P.B_up e) (P.B_up e)ᴴ
    have h2 : ‖(P.B_up e)ᴴ‖ = ‖P.B_up e‖ := by
      rw [← Matrix.star_eq_conjTranspose, norm_star]
    linarith [P.bound_up e]
  have hdn : ‖P.B_dn e + (P.B_dn e)ᴴ‖ ≤ 2 * b := by
    have h1 := norm_add_le (P.B_dn e) (P.B_dn e)ᴴ
    have h2 : ‖(P.B_dn e)ᴴ‖ = ‖P.B_dn e‖ := by
      rw [← Matrix.star_eq_conjTranspose, norm_star]
    linarith [P.bound_dn e]
  rw [T_gen, norm_smul, Complex.norm_real, Real.norm_of_nonneg hβ]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := mul_le_mul_of_nonneg_left hup (sq_nonneg α_up)
  have h2 := mul_le_mul_of_nonneg_left hdn (sq_nonneg α_dn)
  linarith

omit [Fintype E] in
/-- Exact contact bound `‖T_spin β e‖ ≤ β * b` for spin factors `(-1/2, 1/2)`. -/
theorem norm_T_spin_le {β : ℝ} (hβ : 0 ≤ β) (e : E) :
    ‖P.T_spin β e‖ ≤ β * b := by
  have h := P.norm_T_gen_le hβ (-1 / 2 : ℝ) (1 / 2 : ℝ) e
  have hcoeff : β * (2 * ((-1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) * b) = β * b := by ring
  rwa [hcoeff] at h

/-- Package the spin-axis Peierls family as a `RealFamily` with exact constant `C = β * b`. -/
def spinFamily {β : ℝ} (hβ : 0 ≤ β) : RealFamily G (P.K_spin β) (β * b) where
  X := P.X_spin β
  T := P.T_spin β
  herm := fun h => P.K_gen_isHermitian β (-1 / 2 : ℝ) (1 / 2 : ℝ) h
  pathDeriv := fun h => P.K_gen_pathDeriv β (-1 / 2 : ℝ) (1 / 2 : ℝ) h
  even := fun h => by
    rw [P.K_spin_flip β h, exp_adjointBy, tr_adjointBy]
  gauge := fun h f => by
    simp only [K_spin, P.K_gen_gauge, exp_adjointBy, tr_adjointBy]
  posC := mul_nonneg hβ P.pos_b
  bound := P.norm_T_spin_le hβ

/-- Spin response bilinear form on `E → ℂ`. -/
def spinForm {β : ℝ} (hβ : 0 ≤ β) : Form E := (P.spinFamily hβ).form

/-- Exact spin free-energy curvature for any real link profile `h : E → ℝ`. -/
theorem spin_curvature [Nonempty ι] {β : ℝ} (hβ : 0 ≤ β) (h : E → ℝ) :
    Curvature (free β (P.spinZ β h)) (diagR (P.spinForm hβ) (ofReal h) / β) :=
  (P.spinFamily hβ).ray_curvature β h

/-- Exact `β * spin = diagR R (ofReal h)` identity for `β > 0` and any real profile `h`. -/
theorem spin_eq [Nonempty ι] {β : ℝ} (hβ : 0 < β) (h : E → ℝ) :
    β * (diagR (P.spinForm hβ.le) (ofReal h) / β) = diagR (P.spinForm hβ.le) (ofReal h) :=
  (P.spinFamily hβ.le).spinEq hβ.ne' h

/-- `Links.Response` for the spin-axis form with constant `C = β * b`. -/
theorem spin_linksResponse [Nonempty ι] {β : ℝ} (hβ : 0 ≤ β) :
    G.Response (P.spinForm hβ) (β * b) :=
  (P.spinFamily hβ).linksResponse

/-- Gibbs gradient-current bound `Current` for the spin-axis dressed edge currents. -/
theorem spin_gibbsCurrent [Nonempty ι] {β : ℝ} (hβ : 0 ≤ β) :
    Current G.fields (state (P.spinFamily hβ).eigenvals) (Real.sqrt (2 * (β * b)))
      (fun e => dress (P.spinFamily hβ).eigenvals ((P.spinFamily hβ).X_diag e)) :=
  (P.spinFamily hβ).gibbsCurrent

/-- Explicit charge free-energy curvature value along any real link profile `h`
(valid with arbitrary complex background flux, without assuming `chargeZ` is even). -/
def chargeCurvVal (β : ℝ) (h : E → ℝ) : ℝ :=
  let h0 := P.K_gen_isHermitian β 1 1 ((0 : ℝ) • h)
  let V := star h0.eigenvectorUnitary
  let k := h0.eigenvalues
  let B₀ := adjointBy V (∑ e, (h e : ℂ) • P.X_gen β 1 1 e)
  let T₀ := adjointBy V (∑ e, ((h e ^ 2 : ℝ) : ℂ) • P.T_gen β 1 1 e)
  (-((state k T₀).re + duhamel k B₀ - (state k B₀).re ^ 2)) / β

/-- Exact charge free-energy curvature along any real link profile `h : E → ℝ`. -/
theorem charge_curvature [Nonempty ι] (β : ℝ) (h : E → ℝ) :
    Curvature (free β (P.chargeZ β h)) (P.chargeCurvVal β h) := by
  obtain ⟨B, hB, hB0, hB'⟩ := P.K_gen_pathDeriv β 1 1 h
  have hcurv := part_curvature_eigen β
    (A := fun s => P.K_gen β 1 1 (s • h)) (B := B)
    (T := ∑ e, ((h e ^ 2 : ℝ) : ℂ) • P.T_gen β 1 1 e)
    (fun s => P.K_gen_isHermitian β 1 1 (s • h)) hB hB'
  dsimp only at hcurv
  rw [hB0] at hcurv
  exact hcurv

end AbstractPeierls
end AbstractPeierls

#print axioms AbstractPeierls.ham_gauge
#print axioms AbstractPeierls.K_spin_flip
#print axioms AbstractPeierls.K_gen_pathDeriv
#print axioms AbstractPeierls.spin_curvature
#print axioms AbstractPeierls.spin_linksResponse
#print axioms AbstractPeierls.spin_gibbsCurrent
#print axioms AbstractPeierls.charge_curvature

end Hubbard.Ward.SpinResponse
