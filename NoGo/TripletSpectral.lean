module
public import NoGo.TripletOutcomes
public import NoGo.TripletLRNorm
public import NoGo.LocalityDynamics
@[expose] public section

/-!
# Real-time matrix elements in the finite Fock space

Differentiate a single matrix element between two eigenvectors. The
resulting scalar ODE fixes its phase even when the eigenvalues coincide.
Parseval and the first commutator with the local probe then control the
signed spectral coefficients uniformly in the number of eigenvectors.

The elementary Hermiticity conversion in `herm` follows the first step
of NoGo/Original/Window.lean, `root_shift`, adapted from Benedikt Fauseweh,
FullDensity.lean (CC BY 4.0), https://doi.org/10.5281/zenodo.25394137,
https://creativecommons.org/licenses/by/4.0/.
-/
noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Matrix Finset SpinBound Measurement Hubbard.Ward
open Hubbard.Ward.Locality (heis heis_norm)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {Δ : ℕ} {G : Graph Δ}

namespace TimeFilter

abbrev IndexF (G : Graph Δ) := Finset (Mode G)
abbrev M (G : Graph Δ) := Matrix (IndexF G) (IndexF G) ℂ

theorem herm {H : Op G} (hh : ∀ u v, dotR u (H v) = dotR v (H u)) :
    (LinearMap.toMatrix' H).IsHermitian := by
  apply Matrix.ext
  intro i j
  rw [conjTranspose_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
  have hv (k : Finset (Mode G)) (x : State G) :
      overlap (Pi.single k 1) x = x k := by
    simp [overlap, Pi.single_apply, ite_mul]
  simpa only [hv] using root_overlap H hh (Pi.single i 1) (Pi.single j 1)

theorem adj {H : M G} (x y : State G) :
    overlap (H *ᵥ x) y = overlap x (Hᴴ *ᵥ y) := by
  change star (H *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ Hᴴ *ᵥ y
  rw [star_mulVec,dotProduct_mulVec]

def form (y x : State G) : M G →ₗ[ℝ] ℂ where
  toFun B := overlap y (B *ᵥ x)
  map_add' A B := by simp [add_mulVec,overlap,mul_add,sum_add_distrib]
  map_smul' z A := by
    change overlap y ((z • A) *ᵥ x) = z • overlap y (A *ᵥ x)
    rw [smul_mulVec,← Complex.coe_smul,ov_smul,Complex.real_smul]

theorem cmt_entry {H : M G} (B : M G) (x y : State G) {a b : ℝ}
    (hh : H.IsHermitian) (hx : H *ᵥ x = (a:ℂ) • x) (hy : H *ᵥ y = (b:ℂ) • y) :
    overlap y (Cmt H B *ᵥ x) = ((b-a:ℝ):ℂ) * overlap y (B *ᵥ x) := by
  rw [Cmt,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,hx,mulVec_smul]
  have hu (u v : State G) : overlap y (u - v) = overlap y u - overlap y v := by
    simp [overlap,mul_sub,sum_sub_distrib]
  rw [hu,← show overlap (H *ᵥ y) (B *ᵥ x) = overlap y (H *ᵥ B *ᵥ x) from
    by rw [adj,hh.eq],hy,ov_smul_left,ov_smul,Complex.star_def,Complex.conj_ofReal]
  push_cast
  ring

theorem evolve_entry {H : M G} (B : M G) (x y : State G) {a b : ℝ}
    (hh : H.IsHermitian) (hx : H *ᵥ x = (a:ℂ) • x) (hy : H *ᵥ y = (b:ℂ) • y) (t : ℝ) :
    overlap y (heis H t B *ᵥ x) =
    Complex.exp (((t*(b-a) : ℝ) : ℂ)*Complex.I) * overlap y (B *ᵥ x) := by
  let f := fun u : ℝ => overlap y (heis H u B *ᵥ x)
  let z := Complex.I * ((b-a:ℝ):ℂ)
  have hf (u : ℝ) : HasDerivAt f (z * f u) u := by
    let l : M G →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (form y x)
    have h := l.hasFDerivAt.comp_hasDerivAt u (Locality.hasDerivAt_heis H B u)
    change HasDerivAt f (overlap y ((Complex.I • Cmt H (heis H u B)) *ᵥ x)) u at h
    rw [smul_mulVec,ov_smul,cmt_entry _ _ _ hh hx hy,← mul_assoc] at h
    exact h
  let g := fun v : ℝ => Complex.exp (-z * (v:ℂ)) * f v
  have hd (u : ℝ) : HasDerivAt g 0 u := by
    have hc : HasDerivAt (fun w : ℝ => (w:ℂ)) 1 u := by
      simpa using (hasDerivAt_id' u).ofReal_comp
    have h := (hc.const_mul (-z)).cexp.mul (hf u)
    rw [show Complex.exp (-z * (u:ℂ)) * (-z*1) * f u +
        Complex.exp (-z * (u:ℂ)) * (z * f u) = 0 by ring] at h
    exact h
  have he := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) t 0
  simp only [g,f,Complex.ofReal_zero,mul_zero,Complex.exp_zero,inv_one,one_mul,Locality.heis_zero,
    neg_mul,Complex.exp_neg] at he
  rw [show (((t*(b-a) : ℝ) : ℂ)*Complex.I) = z * (t:ℂ) by unfold z; push_cast; ring]
  rw [← he, mul_inv_cancel_left₀ (Complex.exp_ne_zero _)]

abbrev vec {H : M G} (hh : H.IsHermitian) (i : IndexF G) : State G :=
  (hh.eigenvectorBasis i).ofLp

lemma vec_eigen {H : M G} (hh : H.IsHermitian) (i : IndexF G) :
    H *ᵥ vec hh i = (hh.eigenvalues i : ℂ) • vec hh i := by
  rw [Complex.coe_smul]
  exact hh.mulVec_eigenvectorBasis i

lemma vec_unit {H : M G} (hh : H.IsHermitian) (i : IndexF G) :
    overlap (vec hh i) (vec hh i) = 1 := by
  let v := hh.eigenvectorBasis i
  change star (v.ofLp) ⬝ᵥ v.ofLp = 1
  rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,inner_self_eq_norm_sq_to_K,
    show ‖v‖=1 from hh.eigenvectorBasis.orthonormal.norm_eq_one i]
  norm_num

lemma parseval {H : M G} (hh : H.IsHermitian) (x y : State G) :
    overlap x y = ∑ i, star (overlap (vec hh i) x) * overlap (vec hh i) y := by
  let U : M G := hh.eigenvectorUnitary
  have hp (z : State G) (i : IndexF G) : (Uᴴ *ᵥ z) i = overlap (vec hh i) z := by rfl
  simp_rw [← hp]
  change overlap x y = overlap (Uᴴ *ᵥ x) (Uᴴ *ᵥ y)
  rw [adj,conjTranspose_conjTranspose,mulVec_mulVec,
      show U * Uᴴ = 1 from hh.eigenvectorUnitary.property.2,one_mulVec]

lemma coeff_sq {H : M G} (hh : H.IsHermitian) (x : State G) :
    ∑ i, ‖overlap (vec hh i) x‖ ^ 2 = stateLength x ^ 2 := by
  rw [length_sq, dotR, parseval hh, Complex.re_sum]
  refine sum_congr rfl (fun i _ => ?_)
  simp [Complex.sq_norm, Complex.normSq_apply]

lemma coeff_cs {H : M G} (hh : H.IsHermitian) (x y : State G) :
    ∑ i, ‖overlap (vec hh i) x‖ * ‖overlap (vec hh i) y‖ ≤
      stateLength x * stateLength y := by
  apply le_of_sq_le_sq _ (mul_nonneg (length_nonneg _) (length_nonneg _))
  rw [mul_pow,← coeff_sq hh,← coeff_sq hh y]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma nonneg_gap {H : Op G} {x : State G} (hh : (LinearMap.toMatrix' H).IsHermitian)
    (hg : AtBottom H x) (i : IndexF G) : 0 ≤ hh.eigenvalues i - dotR x (H x) := by
  have h := hg _ (vec_unit hh i)
  have he := vec_eigen hh i
  rw [LinearMap.toMatrix'_mulVec] at he
  rw [he,dotR_rmul,normalized_dot (vec_unit hh i),mul_one] at h
  exact sub_nonneg.mpr h

lemma cmt_abs {H : M G} (hh : H.IsHermitian) (B : M G) (x : State G) {E : ℝ}
    (hx : H *ᵥ x = (E:ℂ) • x) (i : IndexF G) :
    ‖overlap (vec hh i) (Cmt H B *ᵥ x)‖ =
      |hh.eigenvalues i-E| * ‖overlap (vec hh i) (B *ᵥ x)‖ := by
  rw [cmt_entry _ _ _ hh hx (vec_eigen hh i),norm_mul, Complex.norm_real,Real.norm_eq_abs]

lemma mat_vec_bound {B : M G} {x : State G}
    (hx : overlap x x = 1) :
    stateLength (B *ᵥ x) ≤ ‖B‖ := by
  have h := (opBound_iff_matrix (A:=B.mulVecLin) (norm_nonneg B)).mpr
    (by rw [Matrix.toMatrix'_mulVecLin])
  simpa only [Matrix.mulVecLin_apply,length_one hx,mul_one] using h x

lemma mat_mean_bound {B : M G} {x : State G}
    (hx : overlap x x = 1) :
    ‖overlap x (B *ᵥ x)‖ ≤ ‖B‖ := by
  have h := overlap_bound_pair (length_nonneg x) (length_nonneg (B *ᵥ x))
    (length_sq x).symm.le (length_sq (B *ᵥ x)).symm.le
  rw [length_one hx,one_mul] at h
  exact h.trans (mat_vec_bound hx)

lemma mat_cmt_im {S F : M G} (hs : S.IsHermitian) (hf : F.IsHermitian)
    {x : State G} (hx : overlap x x = 1) :
    |(overlap (S *ᵥ x) (F *ᵥ x)).im| ≤ ‖Cmt S F‖ := by
  have h := mat_mean_bound (B:=Cmt S F) hx
  have hu (u v : State G) : overlap x (u - v) = overlap x u - overlap x v := by
    simp [overlap,mul_sub,sum_sub_distrib]
  have he (u v : State G) : overlap v u = star (overlap u v) := by
    simp [overlap,star_sum,mul_comm]
  rw [Cmt,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,hu,
    ← show overlap (S *ᵥ x) (F *ᵥ x) = overlap x (S *ᵥ F *ᵥ x) from by rw [adj,hs.eq],
    ← show overlap (F *ᵥ x) (S *ᵥ x) = overlap x (F *ᵥ S *ᵥ x) from by rw [adj,hf.eq],
    he (S *ᵥ x) (F *ᵥ x)] at h
  have ha := (Complex.abs_im_le_norm _).trans h
  rw [Complex.sub_im,Complex.star_def,Complex.conj_im] at ha
  unfold Cmt
  exact abs_le.mpr ⟨by linarith [(abs_le.mp ha).1, norm_nonneg (S * F - F * S)],
    by linarith [(abs_le.mp ha).2, norm_nonneg (S * F - F * S)]⟩

lemma heis_herm {H F : M G} (hh : H.IsHermitian) (hf : F.IsHermitian) (t : ℝ) :
    (heis H t F).IsHermitian := by
  change star (heis H t F) = heis H t F
  rw [Locality.heis_star hh,Matrix.star_eq_conjTranspose,hf.eq]

lemma heis_cmt_swap {H : M G} (hh : H.IsHermitian) (S F : M G) (t : ℝ) :
    ‖Cmt (heis H t F) S‖ = ‖Cmt (heis H (-t) S) F‖ := by
  rw [← heis_norm hh (-t) (Cmt (heis H t F) S),Locality.heis_cmt,Locality.heis_add,
    neg_add_cancel,Locality.heis_zero]
  unfold Cmt
  exact norm_sub_rev _ _

#print axioms evolve_entry
#print axioms parseval

end TimeFilter
end Hubbard.GraphPair.Reflect.Extended.Triplet
