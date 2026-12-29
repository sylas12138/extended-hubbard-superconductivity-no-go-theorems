module
public import NoGo.WeakJoinSource
@[expose] public section
noncomputable section
namespace Hubbard.Ward.Weak
open Matrix Finset Filter Topology NormedSpace Spectral TraceJet Geometry Bridge Torus
open scoped ContDiff Matrix.Norms.L2Operator
variable {L : ℕ} [NeZero L]
theorem K_diag_realAnalytic (β t t' U_int μ γ : ℝ) :
    ContDiff ℝ ω (K_diag (L := L) β t t' U_int μ γ) := by
  let toDiagCLM : Op (FockL L) →L[ℝ] Op (FockL L) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => toDiag (L := L) β t t' U_int μ ((-β) • X)
        map_add' := fun X Y => by rw [smul_add, map_add]
        map_smul' := fun r X => by
          simp only [RingHom.id_apply, smul_comm r (-β), toDiag_rsmul] }
  have hlinLink (e : Edge L) : ContDiff ℝ ω (fun x : Src (Label L) => linkGen x e) := by
    let φ : Src (Label L) →ₗ[ℝ] M₂ :=
      { toFun := fun x => linkGen x e
        map_add' := fun ⟨x1, x2⟩ ⟨y1, y2⟩ => by simp only [linkGen, Prod.mk_add_mk, Pi.add_apply, add_smul]; abel
        map_smul' := fun r ⟨x1, x2⟩ => by
          simp only [linkGen, Prod.smul_mk, Pi.smul_apply, smul_eq_mul, smul_smul, smul_add,
            RingHom.id_apply] }
    exact φ.toContinuousLinearMap.contDiff
  have hlinSite (z : Cell L) : ContDiff ℝ ω (fun x : Src (Label L) => siteGen γ x z) := by
    let φ : Src (Label L) →ₗ[ℝ] M₂ :=
      { toFun := fun x => siteGen γ x z
        map_add' := fun ⟨x1, x2⟩ ⟨y1, y2⟩ => by
          simp only [siteGen, Prod.mk_add_mk, Pi.add_apply, mul_add, add_smul]; abel
        map_smul' := fun r ⟨x1, x2⟩ => by
          simp only [siteGen, Prod.smul_mk, Pi.smul_apply, smul_eq_mul,
            smul_add, smul_smul, RingHom.id_apply]
          congr 2 <;> ring }
    exact φ.toContinuousLinearMap.contDiff
  have hexpSmooth {f : Src (Label L) → M₂} (hf : ContDiff ℝ ω f) :
      ContDiff ℝ ω (fun x => exp (f x)) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (exp_analytic (f x)).contDiffAt.comp x hf.contDiffAt
  have hbilinSmooth (x y : Cell L) : ContDiff ℝ ω (fun M : M₂ => siteBilin (L := L) x y M) := by
    let φ : M₂ →ₗ[ℝ] Op (FockL L) :=
      { toFun := siteBilin (L := L) x y
        map_add' := siteBilin_add x y
        map_smul' := fun r M => by simpa using siteBilin_rsmul x y r M }
    exact φ.toContinuousLinearMap.contDiff
  have hadjSmooth : ContDiff ℝ ω (fun A : Op (FockL L) => Aᴴ) := by
    let φ : Op (FockL L) →ₗ[ℝ] Op (FockL L) :=
      { toFun := fun A => Aᴴ
        map_add' := Matrix.conjTranspose_add
        map_smul' := fun r A => by simp [Matrix.conjTranspose_smul] }
    exact φ.toContinuousLinearMap.contDiff
  have hedge (e : Edge L) :
      ContDiff ℝ ω (fun x : Src (Label L) => auxHopEdge (L := L) t t' (fun e' => exp (linkGen x e')) (siteGen γ x) e) := by
    have hM : ContDiff ℝ ω (fun x : Src (Label L) =>
        exp (-siteGen γ x e.1) * L0 t t' e.2 * exp (siteGen γ x e.1) * exp (linkGen x e)) :=
      (((hexpSmooth (hlinSite e.1).neg).mul contDiff_const).mul
        (hexpSmooth (hlinSite e.1))).mul (hexpSmooth (hlinLink e))
    have hb := (hbilinSmooth e.1 (e.1 + disp e.2)).comp hM
    exact hb.add (hadjSmooth.comp hb)
  have hsite (z : Cell L) :
      ContDiff ℝ ω (fun x : Src (Label L) => auxSite (L := L) U_int μ (siteGen γ x) z) := by
    have hV : ContDiff ℝ ω (fun x : Src (Label L) =>
        exp (-siteGen γ x z) * V0 μ * exp (siteGen γ x z)) :=
      ((hexpSmooth (hlinSite z).neg).mul contDiff_const).mul (hexpSmooth (hlinSite z))
    exact contDiff_const.add ((hbilinSmooth z z).comp hV)
  have hH : ContDiff ℝ ω (fun x : Src (Label L) =>
      H_aux (L := L) t t' U_int μ (fun e => exp (linkGen x e)) (siteGen γ x)) :=
    (ContDiff.sum fun e _ => hedge e).add (ContDiff.sum fun z _ => hsite z)
  exact toDiagCLM.contDiff.comp hH


#print axioms K_diag_realAnalytic
end Hubbard.Ward.Weak
