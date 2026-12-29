module
public import NoGo.SpinResponseSU2
public import NoGo.SpinResponseTorus
public import NoGo.WardBridgeWard
public import Mathlib.Analysis.Calculus.Deriv.Prod
@[expose] public section
/-! Actual physical SU2 Hubbard gauge model, using the already checked general
Ward bridge instead of duplicating the fourth-order Taylor calculus. -/
set_option maxHeartbeats 3000000
noncomputable section
namespace Hubbard.Ward.SpinResponse
open Hubbard.Ward Hubbard.Ward.Spectral Hubbard.Ward.TraceJet Hubbard.Ward.Geometry
open Hubbard.GraphPair Hubbard.GraphPair.Reflect
open Matrix NormedSpace Finset Filter Topology
open scoped ContDiff Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {Δ : ℕ} {Gph : Graph Δ} {V E : Type} [Fintype E] [DecidableEq E]

private theorem deriv_ray_general {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X→Y} (h : ContDiff ℝ ∞ F) (w : X) :
    deriv (fun t : ℝ => F (t • w)) = fun t => δ w F (t • w) := by
  funext t
  have hl : HasDerivAt (fun s : ℝ => s • w) w t := by
    simpa using (hasDerivAt_id' t).smul_const w
  exact ((h.differentiable (by simp) (t • w)).hasFDerivAt.comp_hasDerivAt t hl).deriv

def genDir (e:E) (i:Fin 3) : Lie E := fun e' j=>if e'=e ∧ j=i then 1 else 0
private def genAxis (i:Fin 3):M₂:=su2 (Pi.single i 1)

private lemma genAxis_sq (i:Fin 3) : genAxis i*genAxis i=(-1/4:ℝ)•(1:M₂) := by
  have h0 : genAxis 0=ax := by simp [genAxis,su2]
  have h1 : genAxis 1=ay := by simp [genAxis,su2]
  have h2 : genAxis 2=az := by simp [genAxis,su2]
  fin_cases i
  · change genAxis 0*genAxis 0=_
    rw [h0]
    ext r s
    fin_cases r <;> fin_cases s <;> norm_num [ax,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Complex.I_mul_I, div_mul_div_comm]
  · change genAxis 1*genAxis 1=_
    rw [h1]
    ext r s
    fin_cases r <;> fin_cases s <;> norm_num [ay,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,div_mul_div_comm]
  · change genAxis 2*genAxis 2=_
    rw [h2]
    ext r s
    fin_cases r <;> fin_cases s <;> norm_num [az,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Complex.I_mul_I,div_mul_div_comm]

private lemma linkExp_genDir (e:E) (i:Fin 3) (t:ℝ) (e':E) :
    linkExp (t • genDir e i) e' = if e'=e then NormedSpace.exp (t • genAxis i) else 1 := by
  unfold linkExp genDir genAxis
  by_cases he:e'=e
  · subst e'
    rw [if_pos rfl]
    congr 1
    rw [← su2_smul]
    congr 1
    funext j
    simp [Pi.smul_apply,Pi.single_apply]
  · simp [he,su2,Pi.smul_apply,NormedSpace.exp_zero]

private lemma linkExp_genDeriv (e:E) (i:Fin 3) (t:ℝ) :
    HasDerivAt (fun t : ℝ => linkExp (t • genDir e i))
      (Pi.single e (NormedSpace.exp (t • genAxis i)*genAxis i)) t := by
  rw [hasDerivAt_pi]
  intro e'
  by_cases h:e'=e
  · subst e'
    simp only [linkExp_genDir,if_pos rfl,Pi.single_eq_same]
    exact hasDerivAt_exp_smul_const (genAxis i) t
  · simp only [linkExp_genDir,if_neg h,Pi.single_eq_of_ne h]
    exact hasDerivAt_const t _

private lemma linkExp_genDeriv2 (e:E) (i:Fin 3) (t:ℝ) :
    HasDerivAt (fun s : ℝ => (Pi.single e (NormedSpace.exp (s • genAxis i)*genAxis i):Config E))
      (Pi.single e (NormedSpace.exp (t • genAxis i)*genAxis i*genAxis i)) t := by
  rw [hasDerivAt_pi]
  intro e'
  by_cases h:e'=e
  · subst e'
    simp_rw [Pi.single_eq_same]
    exact (hasDerivAt_exp_smul_const (genAxis i) t).mul_const _
  · simp_rw [Pi.single_eq_of_ne h]
    exact hasDerivAt_const t _

private lemma su2Hop_single_actual (G : Links V E) (σ : V ≃ Site Gph) (κ:E→ℂ)
    (P:Finset (Mode Gph)→Prop) (e:E) (a:M₂) :
    su2Hop G σ κ P (Pi.single e a) = edgeBlock G σ κ P e a+(edgeBlock G σ κ P e a)ᴴ := by
  unfold su2Hop
  rw [Finset.sum_eq_single e]
  · simp
  · intro e' _ hne
    have h0 : edgeBlock G σ κ P e' 0=0 := by simp [edgeBlock,hopMat]
    simp [Pi.single_eq_of_ne hne,h0]
  · simp

theorem norm_hopMat_one (P : Finset (Mode Gph) → Prop) [DecidablePred P]
    (j k : Site Gph) : ‖hopMat P j k 1‖ ≤ 2 := by
  have he : hopMat P j k 1 = ∑ s : Spin, toMat P (cre (j,s)*ann (k,s)) := by
    unfold hopMat
    simp [Matrix.one_apply,ite_smul,Finset.sum_ite_eq',Finset.sum_ite_eq]
  rw [he]
  exact (norm_sum_le _ _).trans (by
    calc
      _ ≤ ∑ _s:Spin, (1:ℝ) := Finset.sum_le_sum fun s _ => norm_toMat_cre_ann_le_one P _ _
      _ = 2 := by simp)

theorem norm_su2Hop_single_one (G : Links V E) (σ : V ≃ Site Gph) (κ:E→ℂ)
    (P:Finset (Mode Gph)→Prop) [DecidablePred P] (b:ℝ) (hb:0≤b) (hκ:∀ e,‖κ e‖≤b) (e:E) :
    ‖su2Hop G σ κ P (Pi.single e (1:M₂))‖≤4*b := by
  rw [su2Hop_single_actual]
  have hblk : ‖edgeBlock G σ κ P e 1‖≤2*b := by
    rw [edgeBlock,norm_smul,norm_star]
    calc _ ≤ b*2 := mul_le_mul (hκ e) (norm_hopMat_one P _ _) (norm_nonneg _) hb
         _ = _ := by ring
  have h := norm_add_le (edgeBlock G σ κ P e 1) (edgeBlock G σ κ P e 1)ᴴ
  rw [← Matrix.star_eq_conjTranspose,norm_star] at h
  exact (by simpa only [Matrix.star_eq_conjTranspose] using h : ‖edgeBlock G σ κ P e 1 + (edgeBlock G σ κ P e 1)ᴴ‖ ≤ ‖edgeBlock G σ κ P e 1‖ + ‖edgeBlock G σ κ P e 1‖).trans (by linarith)

private theorem su2_lie_edge_second (G : Links V E) (σ : V ≃ Site Gph) (κ:E→ℂ)
    (W:Matrix (Site Gph) (Site Gph) ℝ) (P:Finset (Mode Gph)→Prop) [DecidablePred P]
    (β:ℝ) (e:E) (i:Fin 3) :
    δ (genDir e i) (δ (genDir e i) (fun θ : Lie E=>su2K G σ κ W P β (linkExp θ))) 0 =
      (-β:ℝ) • su2Hop G σ κ P (Pi.single e (genAxis i*genAxis i)) := by
  let F:Lie E→Spectral.Op (SecConfig Gph P):=fun θ=>su2K G σ κ W P β (linkExp θ)
  have hs : ContDiff ℝ ∞ F := ((su2K_contDiff G σ κ W P β).of_le le_top).comp contDiff_linkExp
  have hD (t:ℝ) : HasDerivAt (fun s:ℝ=>F (s • genDir e i))
      ((-β:ℝ) • su2Hop G σ κ P (Pi.single e (NormedSpace.exp (t • genAxis i)*genAxis i))) t :=
    (((su2HopCLM G σ κ P).hasFDerivAt.comp_hasDerivAt t (linkExp_genDeriv e i t)).const_add
      (toMat P (densityInt W))).const_smul (-β)
  have heq : deriv (fun s:ℝ=>F (s • genDir e i)) =
      fun t=>(-β:ℝ) • su2Hop G σ κ P (Pi.single e (NormedSpace.exp (t • genAxis i)*genAxis i)) :=
    funext fun t=>(hD t).deriv
  have hD2 := ((su2HopCLM G σ κ P).hasFDerivAt.comp_hasDerivAt 0 (linkExp_genDeriv2 e i 0)).const_smul (-β:ℝ)
  have hleft : deriv (deriv (fun s:ℝ=>F (s • genDir e i))) 0 =
      δ (genDir e i) (δ (genDir e i) F) 0 := by
    rw [deriv_ray_general hs,deriv_ray_general (smooth hs _)]
    change δ (genDir e i) (δ (genDir e i) F) ((0:ℝ) • genDir e i) = _
    rw [zero_smul]
  rw [← hleft,heq]
  have hD2eq := hD2.deriv
  change deriv (fun t:ℝ => (-β:ℝ) • su2Hop G σ κ P (Pi.single e (NormedSpace.exp (t • genAxis i)*genAxis i))) 0 = _ at hD2eq
  simp only [zero_smul,NormedSpace.exp_zero,one_mul] at hD2eq
  exact hD2eq

theorem su2_lie_edge_second_bound (G : Links V E) (σ : V ≃ Site Gph) (κ:E→ℂ)
    (W:Matrix (Site Gph) (Site Gph) ℝ) (P:Finset (Mode Gph)→Prop) [DecidablePred P]
    (b:ℝ) (hb:0≤b) (hκ:∀ e,‖κ e‖≤b) {β:ℝ} (hβ:0≤β) (e:E) (i:Fin 3) :
    ‖δ (genDir e i) (δ (genDir e i) (fun θ : Lie E=>su2K G σ κ W P β (linkExp θ))) 0‖ ≤ β*b := by
  rw [su2_lie_edge_second,genAxis_sq]
  have he : Pi.single e ((-1/4:ℝ)•(1:M₂)) = (-1/4:ℝ) • (Pi.single e (1:M₂) : E→M₂) := by
    funext e'
    by_cases h:e'=e <;> simp [Pi.single_apply,h]
  rw [he]
  change ‖(-β:ℝ) • (su2HopCLM G σ κ P ((-1/4:ℝ) • (Pi.single e (1:M₂) : E→M₂)))‖≤_
  rw [map_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonpos (neg_nonpos.mpr hβ)]
  have h:=norm_su2Hop_single_one G σ κ P b hb hκ e
  change ‖(su2HopCLM G σ κ P) (Pi.single e (1:M₂))‖ ≤ 4*b at h
  change _ ≤ β*b
  rw [abs_of_nonpos (by norm_num : (-1/4:ℝ)≤0)]
  nlinarith [mul_le_mul_of_nonneg_left h hβ]

/-- The physical undiagonalized model, providing exactly the inputs to the
existing checked general nonabelian Ward bridge. -/
def actualGaugeModel (G : Links V E) (σ : V ≃ Site Gph) (κ:E→ℂ)
    (W:Matrix (Site Gph) (Site Gph) ℝ) (hW:W.IsHermitian)
    (P:Finset (Mode Gph)→Prop) [DecidablePred P] [Nonempty (SecConfig Gph P)] (hP:SpinSector Gph P)
    (b:ℝ) (hb:0≤b) (hκ:∀ e,‖κ e‖≤b) {β:ℝ} (hβ:0≤β) :
    GaugeModel (ι:=SecConfig Gph P) G where
  H := su2K G σ κ W P β
  C := β*b
  posC := mul_nonneg hβ hb
  analytic := su2K_analyticAt G σ κ W P β 1
  smooth := ((su2K_contDiff G σ κ W P β).of_le le_top).comp contDiff_linkExp
  herm := fun θ=>su2K_isHermitian G σ κ W hW P β (linkExp θ)
  symZ := fun u=>by rw [← su2K_rot_z G σ κ W P β u, exp_adjointBy,tr_adjointBy]
  symOther := Or.inl fun u=>by rw [← su2K_rot_x G σ κ W hP β u,exp_adjointBy,tr_adjointBy]
  gauge := by
    intro F u
    have h := su2K_local_gauge G σ κ W hP β (A:=fun i=>su2 (F (σ.symm i)))
      (fun i=>su2_star (F (σ.symm i))) 1 u
    simp only [one_smul,Equiv.symm_apply_apply] at h
    change trace (NormedSpace.exp (su2K G σ κ W P β (gaugeExp G F u)))=_
    rw [← show adjointBy (siteU P (A:=fun i=>su2 (F (σ.symm i)))
       (fun i=>su2_star (F (σ.symm i))) 1) (su2K G σ κ W P β u)=
          su2K G σ κ W P β (gaugeExp G F u) from h,exp_adjointBy,tr_adjointBy]
  localX := by
    intro e₁ e₂ hne
    let h : E→M₂→Spectral.Op (SecConfig Gph P):= fun e x=>
      (-β:ℝ) • su2Hop G σ κ P (Pi.single e x)
    have he : (fun θ : Lie E=>su2K G σ κ W P β (linkExp θ)) =
       fun θ=>(-β:ℝ) • toMat P (densityInt W)+∑e,h e (linkExp θ e) := by
      funext θ
      unfold su2K
      rw [smul_add]
      congr 1
      conv_lhs => unfold su2Hop
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro e _
      change (-β:ℝ) • (edgeBlock G σ κ P e (linkExp θ e)+(edgeBlock G σ κ P e (linkExp θ e))ᴴ) =
         (-β:ℝ) • su2Hop G σ κ P (Pi.single e (linkExp θ e))
      rw [su2Hop_single_actual]
    rw [he]
    apply edgeSum_localX _ h
    · intro e
      have hs : ContDiff ℝ ∞ (fun x:M₂=>(Pi.single e x : E→M₂)) := by
        rw [contDiff_pi]
        intro e'
        by_cases h:e'=e
        · subst e'
          simp only [Pi.single_eq_same]
          change ContDiff ℝ ∞ (id : M₂ → M₂)
          exact contDiff_id
        · simpa [Pi.single_eq_of_ne h] using (contDiff_const : ContDiff ℝ ∞ (fun _ : M₂ => (0:M₂)))
      exact ((su2HopCLM G σ κ P).contDiff.comp hs).const_smul (-β)
    · exact hne
  localY := by
    intro e₁ e₂ hne
    let h : E→M₂→Spectral.Op (SecConfig Gph P):= fun e x=>
      (-β:ℝ) • su2Hop G σ κ P (Pi.single e x)
    have he : (fun θ : Lie E=>su2K G σ κ W P β (linkExp θ)) =
       fun θ=>(-β:ℝ) • toMat P (densityInt W)+∑e,h e (linkExp θ e) := by
      funext θ
      unfold su2K
      rw [smul_add]
      congr 1
      conv_lhs => unfold su2Hop
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro e _
      change (-β:ℝ) • (edgeBlock G σ κ P e (linkExp θ e)+(edgeBlock G σ κ P e (linkExp θ e))ᴴ) =
         (-β:ℝ) • su2Hop G σ κ P (Pi.single e (linkExp θ e))
      rw [su2Hop_single_actual]
    rw [he]
    apply edgeSum_localY _ h
    · intro e
      have hs : ContDiff ℝ ∞ (fun x:M₂=>(Pi.single e x : E→M₂)) := by
        rw [contDiff_pi]
        intro e'
        by_cases h:e'=e
        · subst e'
          simp only [Pi.single_eq_same]
          change ContDiff ℝ ∞ (id : M₂ → M₂)
          exact contDiff_id
        · simpa [Pi.single_eq_of_ne h] using (contDiff_const : ContDiff ℝ ∞ (fun _ : M₂ => (0:M₂)))
      exact ((su2HopCLM G σ κ P).contDiff.comp hs).const_smul (-β)
    · exact hne
  localZ := by
    intro e₁ e₂ hne
    let h : E→M₂→Spectral.Op (SecConfig Gph P):= fun e x=>
      (-β:ℝ) • su2Hop G σ κ P (Pi.single e x)
    have he : (fun θ : Lie E=>su2K G σ κ W P β (linkExp θ)) =
       fun θ=>(-β:ℝ) • toMat P (densityInt W)+∑e,h e (linkExp θ e) := by
      funext θ
      unfold su2K
      rw [smul_add]
      congr 1
      conv_lhs => unfold su2Hop
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro e _
      change (-β:ℝ) • (edgeBlock G σ κ P e (linkExp θ e)+(edgeBlock G σ κ P e (linkExp θ e))ᴴ) =
         (-β:ℝ) • su2Hop G σ κ P (Pi.single e (linkExp θ e))
      rw [su2Hop_single_actual]
    rw [he]
    apply edgeSum_localZ _ h
    · intro e
      have hs : ContDiff ℝ ∞ (fun x:M₂=>(Pi.single e x : E→M₂)) := by
        rw [contDiff_pi]
        intro e'
        by_cases h:e'=e
        · subst e'
          simp only [Pi.single_eq_same]
          change ContDiff ℝ ∞ (id : M₂ → M₂)
          exact contDiff_id
        · simpa [Pi.single_eq_of_ne h] using (contDiff_const : ContDiff ℝ ∞ (fun _ : M₂ => (0:M₂)))
      exact ((su2HopCLM G σ κ P).contDiff.comp hs).const_smul (-β)
    · exact hne
  boundX := fun e=>su2_lie_edge_second_bound G σ κ W P b hb hκ hβ e 0
  boundY := fun e=>su2_lie_edge_second_bound G σ κ W P b hb hκ hβ e 1
  boundZ := fun e=>su2_lie_edge_second_bound G σ κ W P b hb hκ hβ e 2

#print axioms actualGaugeModel
end Hubbard.Ward.SpinResponse
