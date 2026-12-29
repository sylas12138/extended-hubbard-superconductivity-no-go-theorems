module
public import NoGo.WeakLocalHam
@[expose] public section
noncomputable section
namespace Hubbard.Ward.Weak
open Matrix Finset Torus Spectral Locality Geometry
open scoped Matrix.Norms.L2Operator
variable {L : ℕ} [NeZero L]

theorem torus_dist_disp_le (z : Cell L) (d : Dir) :
    (torusGraph L).dist z (z+disp d) ≤ 2 := by
  have hh := zmodDist_one_le L
  have hsub (a b : ZMod L) : a-(a+b)=-b := by ring
  rcases d with ⟨b,c⟩
  cases b <;> cases c <;>
    simp [torusGraph,disp,Torus.step,Prod.add_def,hsub,zmodDist_neg,zmodDist_zero] <;> omega

theorem weakTermSupp_card (a : Edge L ⊕ Cell L) : (weakTermSupp a).card ≤ 5 := by
  cases a with
  | inl e =>
    change ({e.1,e.1+disp e.2}:Finset (Cell L)).card≤5
    have h := Finset.card_insert_le (s:=({e.1+disp e.2}:Finset (Cell L))) (a:=e.1)
    simp at h
    omega
  | inr z => simp [weakTermSupp]

theorem weakTermSupp_diam (a : Edge L ⊕ Cell L) :
    (torusGraph L).diam (weakTermSupp a)≤4 := by
  apply (torusGraph L).diam_le_iff.mpr
  intro x hx y hy
  cases a with
  | inl e =>
    simp only [weakTermSupp,Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · rw [(torusGraph L).dist_self]; norm_num
    · exact (torus_dist_disp_le e.1 e.2).trans (by norm_num)
    · rw [(torusGraph L).dist_symm]
      exact (torus_dist_disp_le e.1 e.2).trans (by norm_num)
    · rw [(torusGraph L).dist_self]; norm_num
  | inr z =>
    simp [weakTermSupp] at hx hy
    subst x; subst y
    rw [(torusGraph L).dist_self]; norm_num

def weakTermAnchor : Edge L ⊕ Cell L → Cell L × Option Dir
  | .inl e => (e.1,some e.2)
  | .inr z => (z,none)

theorem weakTermAnchor_injective : Function.Injective (weakTermAnchor (L:=L)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [weakTermAnchor]
  exact Prod.ext h.1 h.2

theorem weakTermAnchor_dist {x : Cell L} {a : Edge L ⊕ Cell L}
    (hx : x∈weakTermSupp a) :
    (torusGraph L).dist x (weakTermAnchor a).1≤2 := by
  cases a with
  | inl e =>
    simp only [weakTermSupp,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · simp [weakTermAnchor,(torusGraph L).dist_self]
    · rw [weakTermAnchor,(torusGraph L).dist_symm]
      exact torus_dist_disp_le e.1 e.2
  | inr z =>
    simp [weakTermSupp] at hx
    subst x
    simp [weakTermAnchor,(torusGraph L).dist_self]

theorem weakIncident_count (x : Cell L) :
    ((Finset.univ : Finset (Edge L ⊕ Cell L)).filter (fun a=>x∈weakTermSupp a)).card≤180 := by
  let S := (Finset.univ : Finset (Edge L ⊕ Cell L)).filter (fun a=>x∈weakTermSupp a)
  let B := (torusGraph L).ball x 2
  let f : ↥S → ↥B × Option Dir := fun a=>
    (⟨(weakTermAnchor a.val).1,(torusGraph L).mem_ball.mpr
      (weakTermAnchor_dist ((Finset.mem_filter.mp a.property).2))⟩,(weakTermAnchor a.val).2)
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply weakTermAnchor_injective
    exact Prod.ext (congrArg (fun k : ↥B × Option Dir=>k.1.val) h)
      (congrArg (fun k : ↥B × Option Dir=>k.2) h)
  have hc := Fintype.card_le_of_injective f hf
  have hc' : S.card ≤ B.card * 5 := by simpa [Fintype.card_prod,Dir] using hc
  have hB := (torusGraph_polyGrowth L).ball_card x 2
  change (B.card:ℝ)≤4*((2:ℝ)+1)^2 at hB
  have hBn : B.card≤36 := by exact_mod_cast (show (B.card:ℝ)≤36 by norm_num at hB ⊢; exact hB)
  exact hc'.trans (by omega)

theorem weakTerm_norm {β t t' U_int μ J : ℝ} (hβ : 0≤β)
    (ht : |t|≤J) (ht' : |t'|≤J) (hμ : |μ|≤J) (a : Edge L ⊕ Cell L) :
    ‖weakTerm β t t' U_int μ a‖ ≤ β*(12*J+8*|U_int|) := by
  have hJ : 0≤J := (abs_nonneg t).trans ht
  cases a with
  | inl e =>
    have hM : ‖siteBilin (L:=L) e.1 (e.1+disp e.2) (L0 t t' e.2)‖≤4*J :=
      (norm_siteBilin_le _ _ _).trans (mul_le_mul_of_nonneg_left (norm_L0_le ht ht' _) (by norm_num))
    have hA : ‖auxHopEdge (L:=L) t t' 1 0 e‖≤8*J := by
      simp only [auxHopEdge,Pi.zero_apply,neg_zero,NormedSpace.exp_zero,one_mul,mul_one,Pi.one_apply]
      exact (norm_add_le _ _).trans (by rw [← Matrix.star_eq_conjTranspose,norm_star]; linarith)
    unfold weakTerm
    apply (norm_toDiag_le _ _ _ _ _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hβ]
    apply mul_le_mul_of_nonneg_left _ hβ
    linarith [abs_nonneg U_int]
  | inr z =>
    have hq : ‖physCharge (L:=L) z‖≤4 := by
      rw [physCharge_eq_siteBilin]
      exact (norm_siteBilin_le _ _ _).trans (by linarith [norm_σz_le_one])
    have hqq : ‖physCharge (L:=L) z * physCharge z‖≤16 :=
      (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (physCharge (L:=L) z)])
    have hV : ‖V0 μ‖≤J := by
      unfold V0
      rw [norm_smul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left norm_σz_le_one (abs_nonneg μ)).trans (by simpa)
    have hA : ‖auxSite (L:=L) U_int μ 0 z‖≤8*|U_int|+4*J := by
      simp only [auxSite,Pi.zero_apply,neg_zero,NormedSpace.exp_zero,one_mul,mul_one]
      apply (norm_add_le _ _).trans
      have h1 := mul_le_mul_of_nonneg_left hqq (by positivity : 0≤‖((U_int/2:ℝ):ℂ)‖)
      have h2 := (norm_siteBilin_le z z (V0 μ)).trans (mul_le_mul_of_nonneg_left hV (by norm_num))
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h1
      linarith
    unfold weakTerm
    apply (norm_toDiag_le _ _ _ _ _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hβ]
    apply mul_le_mul_of_nonneg_left _ hβ
    linarith

theorem weakLocalHam_uniform {β βmax t t' U_int μ J : ℝ} (hβ : 0≤β) (hβmax : β≤βmax)
    (ht : |t|≤J) (ht' : |t'|≤J) (hμ : |μ|≤J) :
    (weakLocalHam (L:=L) β t t' U_int μ).UniformBound (torusGraph L) 4 5
      (360*βmax*(12*J+8*|U_int|)) := by
  have hJ : 0≤J := (abs_nonneg t).trans ht
  have hBM : 0≤βmax := hβ.trans hβmax
  have hC : 0≤12*J+8*|U_int| := by positivity
  refine ⟨by positivity,by norm_num,weakTermSupp_diam,weakTermSupp_card,?_⟩
  intro x
  change ∑ a ∈ (Finset.univ.filter fun a=>x∈weakTermSupp a), 2*‖weakTerm β t t' U_int μ a‖ ≤ _
  calc
    _ ≤ ∑ a ∈ (Finset.univ.filter fun a=>x∈weakTermSupp a), 2*(βmax*(12*J+8*|U_int|)) := by
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left ((weakTerm_norm hβ ht ht' hμ a).trans
        (mul_le_mul_of_nonneg_right hβmax hC)) (by norm_num)
    _ = ((Finset.univ.filter fun a : Edge L ⊕ Cell L=>x∈weakTermSupp a).card:ℝ)*
        (2*(βmax*(12*J+8*|U_int|))) := by simp
    _ ≤ _ := by
      have hcard : ((Finset.univ.filter fun a : Edge L ⊕ Cell L=>x∈weakTermSupp a).card:ℝ)≤180 :=
        by exact_mod_cast weakIncident_count x
      calc _ ≤ 180*(2*(βmax*(12*J+8*|U_int|))) := mul_le_mul_of_nonneg_right hcard (by positivity)
           _ = _ := by ring

#print axioms weakIncident_count
#print axioms weakTerm_norm
#print axioms weakLocalHam_uniform
end Hubbard.Ward.Weak
