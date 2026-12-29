module

public import NoGo.LocalityKernels
public import NoGo.WardBridgeJet

@[expose] public section

noncomputable section
namespace Hubbard.Ward.Locality.LocalGaugeFamily
open Matrix Finset NormedSpace MeasureTheory
open scoped ContDiff Matrix.Norms.L2Operator
variable {V E ι : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype ι] [DecidableEq ι] {G : MetricGraph V} {LA : LocalAlgebra V ι} {p : ℕ}
variable (F : LocalGaugeFamily G LA E p)
/-- Direction-specific pullback of the full connected locality theorem. Distinct
labels can share an anchor and have different coordinate axes. -/
theorem kernels_contacts_pullback {R K d deg : ℕ} {J₀ C_vol L_loc : ℝ}
    (hb : F.UniformBound R K d deg J₀ C_vol L_loc)
    {D : Type} [Fintype D] (q : D → E)
    {v₁ v₂ v₃ v₄ : D → Fin p → ℝ}
    (hv₁ : ∀ a, UnitAxis (v₁ a)) (hv₂ : ∀ a, UnitAxis (v₂ a))
    (hv₃ : ∀ a, UnitAxis (v₃ a)) (hv₄ : ∀ a, UnitAxis (v₄ a)) :
    (Hubbard.Ward.TraceJet.kernelsOf F.H
      (fun a => edgeDir (q a) (v₁ a)) (fun a => edgeDir (q a) (v₂ a))
      (fun a => edgeDir (q a) (v₃ a)) (fun a => edgeDir (q a) (v₄ a)) 0).Contacts
        (fun a b => F.contactWeight R K d p J₀ C_vol L_loc (q a) (q b)) := by
  let S : D → Finset V := fun a => F.edgeSupp (q a)
  let anch : D → V := fun a => F.anchor (q a)
  have ha : ∀ a, anch a ∈ S a := fun a => F.anchor_mem (q a)
  let c₀ := sliceDecay R K J₀ L_loc
  have hc0 : 0 < c₀ := sliceDecay_pos hb.base_bound.posJ hb.posL
  let γ := contactRate R K J₀ L_loc
  have hγ : 0 < γ := contactRate_pos hb.base_bound.posJ hb.posL
  let C := contactAmp R K d p J₀ C_vol L_loc
  have hC1 : 1 ≤ C := contactAmp_ge_one R K d p J₀ C_vol L_loc
  have hC0 : 0 ≤ C := by linarith
  have hne : ∀ e : D, (S e).Nonempty := fun e => ⟨anch e, ha e⟩
  -- Helper lemmas for each contact class
  have hA1_le : C1Loc R K d p J₀ C_vol L_loc ≤ C :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hA2_le : C2Loc R K d p J₀ C_vol L_loc ≤ C :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hA3_le : C3Loc R K d p J₀ C_vol L_loc ≤ C :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  have hB00_le : 6 * C0Loc R K d p J₀ C_vol L_loc * C0Loc R K d p J₀ C_vol L_loc * Real.exp c₀ ≤ C :=
    le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  have hB01_le : 6 * C1Loc R K d p J₀ C_vol L_loc * C0Loc R K d p J₀ C_vol L_loc * Real.exp (c₀ / 2) ≤ C :=
    le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  have hB000_le : 6 * C0Loc R K d p J₀ C_vol L_loc *
      (6 * C0Loc R K d p J₀ C_vol L_loc * C0Loc R K d p J₀ C_vol L_loc * Real.exp c₀) *
      Real.exp (c₀ / 3) ≤ C :=
    le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  have hB001_le : 6 * C0Loc R K d p J₀ C_vol L_loc *
      (6 * C1Loc R K d p J₀ C_vol L_loc * C0Loc R K d p J₀ C_vol L_loc * Real.exp (c₀ / 2)) *
      Real.exp (c₀ / 6) ≤ C :=
    le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  have mkPair : ∀ {ua ub : D → Fin p → ℝ}, (∀ a, UnitAxis (ua a)) → (∀ a, UnitAxis (ub a)) →
      Hubbard.Ward.PairContact (fun a b => F.contactWeight R K d p J₀ C_vol L_loc (q a) (q b))
        (fun a b => Hubbard.Ward.TraceJet.δ (edgeDir (q b) (ub b))
          (Hubbard.Ward.TraceJet.phi F.H (edgeDir (q a) (ua a))) 0) := by
    intro ua ub hua hub
    refine pairContact_of_diam ha hC0 hγ.le fun a b => ?_
    have hq := (F.phi1_quasiLocal hb (q a) (q b) (hua a) (hub b)).mono hA1_le hγ.le (by unfold γ contactRate; linarith)
    exact hq.norm_diam
  have mkPairCmt : ∀ {ua uc : D → Fin p → ℝ}, (∀ a, UnitAxis (ua a)) → (∀ a, UnitAxis (uc a)) →
      Hubbard.Ward.PairContact (fun a b => F.contactWeight R K d p J₀ C_vol L_loc (q a) (q b))
        (fun a c => Cmt (Hubbard.Ward.TraceJet.phi F.H (edgeDir (q c) (uc c)) 0)
          (Hubbard.Ward.TraceJet.phi F.H (edgeDir (q a) (ua a)) 0)) := by
    intro ua uc hua huc
    refine pairContact_of_diam ha hC0 hγ.le fun a c => ?_
    have hq := ((F.phi0_quasiLocal hb (q c) (huc c)).cmt (hne c) (hne a) (F.phi0_quasiLocal hb (q a) (hua a))).mono
      hB00_le hγ.le (by unfold γ contactRate; linarith)
    simpa [Finset.union_comm] using hq.norm_diam
  have mkThree : ∀ {ua ub uc : D → Fin p → ℝ}, (∀ a, UnitAxis (ua a)) → (∀ a, UnitAxis (ub a)) → (∀ a, UnitAxis (uc a)) →
      Hubbard.Ward.ThreeContact (fun a b => F.contactWeight R K d p J₀ C_vol L_loc (q a) (q b))
        (fun a b c => Hubbard.Ward.TraceJet.δ (edgeDir (q c) (uc c))
          (Hubbard.Ward.TraceJet.δ (edgeDir (q b) (ub b))
            (Hubbard.Ward.TraceJet.phi F.H (edgeDir (q a) (ua a)))) 0) := by
    intro ua ub uc hua hub huc
    refine threeContact_of_diam ha hC1 hγ.le fun a b c => ?_
    have h2 := F.phi2_diam_bound hb (q a) (q b) (q c) (hua a) (hub b) (huc c)
    have hexp : Real.exp (-(c₀ / 6) * (G.diam (S a ∪ S b ∪ S c) : ℝ)) ≤
        Real.exp (-(2 * γ) * (G.diam (S a ∪ S b ∪ S c) : ℝ)) :=
      Real.exp_le_exp.mpr (by unfold γ contactRate; nlinarith [Nat.cast_nonneg (α := ℝ) (G.diam (S a ∪ S b ∪ S c))])
    exact h2.trans (mul_le_mul hA2_le hexp (Real.exp_pos _).le hC0)
  have mkThreeSwap : ∀ {ua uc ud : D → Fin p → ℝ}, (∀ a, UnitAxis (ua a)) → (∀ a, UnitAxis (uc a)) → (∀ a, UnitAxis (ud a)) →
      Hubbard.Ward.ThreeContact (fun a b => F.contactWeight R K d p J₀ C_vol L_loc (q a) (q b))
        (fun c d a => Hubbard.Ward.TraceJet.δ (edgeDir (q d) (ud d))
          (Hubbard.Ward.TraceJet.δ (edgeDir (q c) (uc c))
            (Hubbard.Ward.TraceJet.phi F.H (edgeDir (q a) (ua a)))) 0) := by
    intro ua uc ud hua huc hud
    refine threeContact_of_diam ha hC1 hγ.le fun c d a => ?_
    have h2 := F.phi2_diam_bound hb (q a) (q c) (q d) (hua a) (huc c) (hud d)
    have hset : S a ∪ S c ∪ S d =
        S c ∪ S d ∪ S a := by
      ext v; simp [or_comm, or_assoc]
    simp only [S] at hset
    rw [hset] at h2
    have hexp : Real.exp (-(c₀ / 6) * (G.diam (S c ∪ S d ∪ S a) : ℝ)) ≤
        Real.exp (-(2 * γ) * (G.diam (S c ∪ S d ∪ S a) : ℝ)) :=
      Real.exp_le_exp.mpr (by unfold γ contactRate; nlinarith [Nat.cast_nonneg (α := ℝ) (G.diam (S c ∪ S d ∪ S a))])
    exact h2.trans (mul_le_mul hA2_le hexp (Real.exp_pos _).le hC0)
  have mkThreeCmt : ∀ {ua uc ud : D → Fin p → ℝ}, (∀ a, UnitAxis (ua a)) → (∀ a, UnitAxis (uc a)) → (∀ a, UnitAxis (ud a)) →
      Hubbard.Ward.ThreeContact (fun a b => F.contactWeight R K d p J₀ C_vol L_loc (q a) (q b))
        (fun c d a => Cmt (Hubbard.Ward.TraceJet.phi F.H (edgeDir (q c) (uc c)) 0)
          (Cmt (Hubbard.Ward.TraceJet.phi F.H (edgeDir (q d) (ud d)) 0)
            (Hubbard.Ward.TraceJet.phi F.H (edgeDir (q a) (ua a)) 0))) := by
    intro ua uc ud hua huc hud
    refine threeContact_of_diam ha hC1 hγ.le fun c d a => ?_
    have hda := (F.phi0_quasiLocal hb (q d) (hud d)).cmt (hne d) (hne a) (F.phi0_quasiLocal hb (q a) (hua a))
    have hc_m := (F.phi0_quasiLocal hb (q c) (huc c)).mono le_rfl (by positivity) (by linarith : c₀ / 3 ≤ c₀)
    have hcda := (hc_m.cmt (hne c) ((hne d).mono Finset.subset_union_left) hda).mono
      hB000_le (by positivity : 0 ≤ 2 * γ) (by unfold γ contactRate; linarith)
    have hset : S c ∪ (S d ∪ S a) =
        S c ∪ S d ∪ S a := by
      ext v; simp [or_assoc]
    simp only [S] at hset
    rw [hset] at hcda
    exact hcda.norm_diam
  have mkComm : ∀ {ua ub ul : D → Fin p → ℝ}, (∀ a, UnitAxis (ua a)) → (∀ a, UnitAxis (ub a)) → (∀ a, UnitAxis (ul a)) →
      Hubbard.Ward.CommContact (fun a b => F.contactWeight R K d p J₀ C_vol L_loc (q a) (q b))
        (fun a b => Hubbard.Ward.TraceJet.δ (edgeDir (q b) (ub b))
          (Hubbard.Ward.TraceJet.phi F.H (edgeDir (q a) (ua a))) 0)
        (fun l => Hubbard.Ward.TraceJet.phi F.H (edgeDir (q l) (ul l)) 0) := by
    intro ua ub ul hua hub hul
    refine commContact_of_diam ha hC1 hγ.le fun a b l => ?_
    have hab := F.phi1_quasiLocal hb (q a) (q b) (hua a) (hub b)
    have hl := (F.phi0_quasiLocal hb (q l) (hul l)).mono le_rfl (by positivity) (by linarith : c₀ / 2 ≤ c₀)
    have habl := (hab.cmt ((hne a).mono Finset.subset_union_left) (hne l) hl).mono
      hB01_le (by positivity : 0 ≤ 2 * γ) (by unfold γ contactRate; linarith)
    exact habl.norm_diam
  refine ⟨?_, ?_, mkThree hv₁ hv₂ hv₃, mkThree hv₁ hv₂ hv₄, mkThreeSwap hv₁ hv₃ hv₄,
    mkThreeSwap hv₂ hv₃ hv₄, mkThreeCmt hv₁ hv₃ hv₄, mkThreeCmt hv₂ hv₃ hv₄,
    mkPair hv₁ hv₃, mkPair hv₁ hv₄, mkPair hv₂ hv₃, mkPair hv₂ hv₄,
    mkPairCmt hv₁ hv₃, mkPairCmt hv₁ hv₄, mkPairCmt hv₂ hv₃, mkPairCmt hv₂ hv₄,
    mkComm hv₁ hv₃ hv₂, mkComm hv₁ hv₄ hv₂, mkComm hv₂ hv₃ hv₁, mkComm hv₂ hv₄ hv₁⟩
  · -- all: k₁₂₃₄
    refine allContact_of_diam ha hC1 hγ.le fun a b c d => ?_
    have h3 := F.phi3_diam_bound hb (q a) (q b) (q c) (q d) (hv₁ a) (hv₂ b) (hv₃ c) (hv₄ d)
    have hexp : Real.exp (-(c₀ / 12) * (G.diam (S a ∪ S b ∪ S c ∪ S d) : ℝ)) ≤
        Real.exp (-(2 * γ) * (G.diam (S a ∪ S b ∪ S c ∪ S d) : ℝ)) :=
      Real.exp_le_exp.mpr (by unfold γ contactRate; nlinarith [Nat.cast_nonneg (α := ℝ) (G.diam (S a ∪ S b ∪ S c ∪ S d))])
    exact h3.trans (mul_le_mul hA3_le hexp (Real.exp_pos _).le hC0)
  · -- allC: Cmt (x₃ c) (Cmt (x₄ ee) (k₁₂ a b))
    refine allContact_of_diam ha hC1 hγ.le fun c ee a b => ?_
    have hab := F.phi1_quasiLocal hb (q a) (q b) (hv₁ a) (hv₂ b)
    have hd := (F.phi0_quasiLocal hb (q ee) (hv₄ ee)).mono le_rfl (by positivity) (by linarith : c₀ / 2 ≤ c₀)
    have hdab_rev := hab.cmt ((hne a).mono Finset.subset_union_left) (hne ee) hd
    have hdab : QuasiLocal G LA (S ee ∪ (S a ∪ S b))
        (Cmt (Hubbard.Ward.TraceJet.phi F.H (edgeDir (q ee) (v₄ ee)) 0)
          (Hubbard.Ward.TraceJet.δ (edgeDir (q b) (v₂ b)) (Hubbard.Ward.TraceJet.phi F.H (edgeDir (q a) (v₁ a))) 0))
        (6 * C1Loc R K d p J₀ C_vol L_loc * C0Loc R K d p J₀ C_vol L_loc * Real.exp (c₀ / 2))
        (c₀ / 6) := by
      have hset : S ee ∪ (S a ∪ S b) =
          (S a ∪ S b) ∪ S ee := Finset.union_comm _ _
      rw [hset]
      refine ⟨hdab_rev.nonnegC, by linarith [hdab_rev.nonnegα], ?_, ?_⟩
      · have hrev : Cmt (Hubbard.Ward.TraceJet.phi F.H (edgeDir (q ee) (v₄ ee)) 0)
            (Hubbard.Ward.TraceJet.δ (edgeDir (q b) (v₂ b)) (Hubbard.Ward.TraceJet.phi F.H (edgeDir (q a) (v₁ a))) 0) =
            -Cmt (Hubbard.Ward.TraceJet.δ (edgeDir (q b) (v₂ b)) (Hubbard.Ward.TraceJet.phi F.H (edgeDir (q a) (v₁ a))) 0)
              (Hubbard.Ward.TraceJet.phi F.H (edgeDir (q ee) (v₄ ee)) 0) := by simp [Cmt]
        rw [hrev, norm_neg]
        simpa [c₀, show (sliceDecay R K J₀ L_loc / 2) / 3 = sliceDecay R K J₀ L_loc / 6 by ring] using hdab_rev.norm_diam
      · intro r
        obtain ⟨B, hBmem, hBerr⟩ := hdab_rev.approx r
        refine ⟨-B, (LA.alg _).neg_mem hBmem, ?_⟩
        have hrev : Cmt (Hubbard.Ward.TraceJet.phi F.H (edgeDir (q ee) (v₄ ee)) 0)
            (Hubbard.Ward.TraceJet.δ (edgeDir (q b) (v₂ b)) (Hubbard.Ward.TraceJet.phi F.H (edgeDir (q a) (v₁ a))) 0) - (-B) =
            -(Cmt (Hubbard.Ward.TraceJet.δ (edgeDir (q b) (v₂ b)) (Hubbard.Ward.TraceJet.phi F.H (edgeDir (q a) (v₁ a))) 0)
              (Hubbard.Ward.TraceJet.phi F.H (edgeDir (q ee) (v₄ ee)) 0) - B) := by simp [Cmt]; abel
        rw [hrev, norm_neg]
        simpa [c₀, show (sliceDecay R K J₀ L_loc / 2) / 3 = sliceDecay R K J₀ L_loc / 6 by ring] using hBerr
    have hc := (F.phi0_quasiLocal hb (q c) (hv₃ c)).mono le_rfl (by positivity) (by linarith : c₀ / 6 ≤ c₀)
    have hcdab := (hc.cmt (hne c) ((hne ee).mono Finset.subset_union_left) hdab).mono
      hB001_le (by positivity : 0 ≤ 2 * γ) (by unfold γ contactRate; linarith)
    have hset : S c ∪ (S ee ∪ (S a ∪ S b)) =
        S c ∪ S ee ∪ S a ∪ S b := by
      ext v; simp [or_assoc]
    simp only [S] at hset
    rw [hset] at hcdab
    exact hcdab.norm_diam


#print axioms kernels_contacts_pullback
end Hubbard.Ward.Locality.LocalGaugeFamily
