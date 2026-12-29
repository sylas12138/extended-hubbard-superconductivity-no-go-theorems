module
public import NoGo.DressedContract
@[expose] public section

/-!
# Local CAR completeness, normal-ordered profile basis, and `SpinInvariant` extraction

Any operator `A : Op G` commuting with all CAR generators outside a finite set `s`,
of even lowering grade `2*k`, uniform operator bound `C`, and SU(2)-scalar, admits a
unique expansion in the normal-ordered site-profile basis on `s`. The singly-occupied
spin legs in each profile transform block-diagonally by `∏ S.entry`, forcing every
profile's coefficient tensor to be `SpinInvariant` with norm bounded by `4^M * C`.
-/

noncomputable section
namespace Hubbard.GraphPair.Reflect.Extended.Triplet
open Finset Equiv Rotation
variable {Δ : ℕ} {G : Graph Δ}

/-! ## Occupation basis states `ket` and elementary CAR action -/

lemma overlap_ket (U V : Finset (Mode G)) :
    overlap (ket U) (ket V) = if U = V then 1 else 0 := by
  unfold overlap ket
  by_cases h : U = V
  · subst h
    simp only [ite_true]
    rw [sum_eq_single U]
    · simp
    · intro S _ hS; simp [hS]
    · simp
  · simp only [h, ite_false]
    refine sum_eq_zero fun S _ => ?_
    by_cases h1 : S = U
    · subst h1; simp [h]
    · simp [h1]

lemma ket_unit (T : Finset (Mode G)) : overlap (ket T) (ket T) = 1 := by
  rw [overlap_ket, if_pos rfl]

lemma state_eq_sum_ket (x : State G) : x = ∑ T : Finset (Mode G), x T • ket T := by
  funext S
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ket, mul_ite, mul_one, mul_zero,
    sum_ite_eq, mem_univ, ite_true]

lemma op_ext_ket {A B : Op G} (h : ∀ V : Finset (Mode G), A (ket V) = B (ket V)) : A = B := by
  apply LinearMap.ext
  intro x
  rw [state_eq_sum_ket x, map_sum, map_sum]
  refine sum_congr rfl fun T _ => by rw [map_smul, map_smul, h T]

lemma matrix_elem_eq (A : Op G) (U V : Finset (Mode G)) :
    overlap (ket U) (A (ket V)) = A (ket V) U := by
  unfold overlap ket
  rw [sum_eq_single U]
  · simp
  · intro S _ hS; simp [hS]
  · simp

lemma norm_matrix_elem {A : Op G} {C : ℝ} (hC : 0 ≤ C) (hA : OpBound A C)
    (U V : Finset (Mode G)) : ‖A (ket V) U‖ ≤ C := by
  have hlen : stateLength (A (ket V)) ≤ C := by
    have h := hA (ket V)
    rw [length_one (ket_unit V), mul_one] at h
    exact h
  have hsq : ‖A (ket V) U‖ ^ 2 ≤ dotR (A (ket V)) (A (ket V)) := by
    have hd : dotR (A (ket V)) (A (ket V)) = ∑ S, ‖A (ket V) S‖ ^ 2 := by
      unfold dotR overlap
      rw [Complex.re_sum]
      refine sum_congr rfl fun S _ => ?_
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [hd]
    exact single_le_sum (f := fun S => ‖A (ket V) S‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ U)
  rw [← length_sq] at hsq
  have hsq2 : ‖A (ket V) U‖ ^ 2 ≤ C ^ 2 :=
    hsq.trans (pow_le_pow_left₀ (length_nonneg _) hlen 2)
  nlinarith [norm_nonneg (A (ket V) U), hC, hsq2]

lemma ann_ket (a : Mode G) (V : Finset (Mode G)) :
    ann a (ket V) = if a ∈ V then phase a (V.erase a) • ket (V.erase a) else 0 := by
  funext S
  by_cases ha : a ∈ V
  · simp only [ha, ite_true, ann_eval, ket, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hS : a ∈ S
    · have hne : S ≠ V.erase a := fun h => (notMem_erase a V) (h ▸ hS)
      simp [hS, hne]
    · by_cases hins : insert a S = V
      · have hSe : S = V.erase a := by rw [← hins, erase_insert hS]
        rw [ite_eq_right hS, ite_eq_left hins, ite_eq_left hSe, hSe]
      · have hne : S ≠ V.erase a := fun h => hins (by rw [h, insert_erase ha])
        simp [hS, hins, hne]
  · simp only [ha, ite_false, ann_eval, ket, Pi.zero_apply]
    by_cases hS : a ∈ S
    · simp [hS]
    · have hne : insert a S ≠ V := fun h => ha (h ▸ mem_insert_self a S)
      simp [hS, hne]

lemma cre_ket (a : Mode G) (V : Finset (Mode G)) :
    cre a (ket V) = if a ∈ V then 0 else phase a V • ket (insert a V) := by
  funext S
  by_cases ha : a ∈ V
  · simp only [ha, ite_true, cre_eval, ket, Pi.zero_apply]
    by_cases hS : a ∈ S
    · have hne : S.erase a ≠ V := fun h => (notMem_erase a S) (h.symm ▸ ha)
      simp [hS, hne]
    · simp [hS]
  · simp only [ha, ite_false, cre_eval, ket, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hS : a ∈ S
    · by_cases her : S.erase a = V
      · have hSi : S = insert a V := by rw [← her, insert_erase hS]
        have hp : phase a S = phase a V := by
          rw [hSi, phase_ins a a ha]; simp
        rw [ite_eq_left hS, ite_eq_left her, ite_eq_left hSi, hp]
      · have hne : S ≠ insert a V := fun h => her (by rw [h, erase_insert ha])
        simp [hS, her, hne]
    · have hne : S ≠ insert a V := fun h => hS (h ▸ mem_insert_self a V)
      simp [hS, hne]

/-! ## Ordered creation/annihilation lists and vacuum projectors -/

def creList (L : List (Mode G)) : Op G := (L.map cre).prod
def annList (L : List (Mode G)) : Op G := (L.map ann).prod
def vac (L : List (Mode G)) : Op G := (L.map (fun a => (1 : Op G) - number a)).prod

lemma creList_nil : creList ([] : List (Mode G)) = 1 := rfl
lemma creList_cons (a : Mode G) (L : List (Mode G)) :
    creList (a :: L) = cre a * creList L := rfl
lemma creList_append (L₁ L₂ : List (Mode G)) :
    creList (L₁ ++ L₂) = creList L₁ * creList L₂ := by
  simp [creList]

lemma annList_nil : annList ([] : List (Mode G)) = 1 := rfl
lemma annList_cons (a : Mode G) (L : List (Mode G)) :
    annList (a :: L) = ann a * annList L := rfl
lemma annList_append (L₁ L₂ : List (Mode G)) :
    annList (L₁ ++ L₂) = annList L₁ * annList L₂ := by
  simp [annList]

lemma phase_sign (a : Mode G) (S : Finset (Mode G)) : phase a S = 1 ∨ phase a S = -1 := by
  unfold phase
  rcases Nat.even_or_odd (S.filter fun b => modeKey b < modeKey a).card with h | h
  · left; exact h.neg_one_pow
  · right; exact h.neg_one_pow

lemma sign_mul {ε₁ ε₂ : ℂ} (h₁ : ε₁ = 1 ∨ ε₁ = -1) (h₂ : ε₂ = 1 ∨ ε₂ = -1) :
    ε₁ * ε₂ = 1 ∨ ε₁ * ε₂ = -1 := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> norm_num

lemma sign_neg {ε : ℂ} (h : ε = 1 ∨ ε = -1) : -ε = 1 ∨ -ε = -1 := by
  rcases h with rfl | rfl <;> norm_num

lemma sign_sq {ε : ℂ} (h : ε = 1 ∨ ε = -1) : ε * ε = 1 := by
  rcases h with rfl | rfl <;> norm_num

lemma sign_norm {ε : ℂ} (h : ε = 1 ∨ ε = -1) : ‖ε‖ = 1 := by
  rcases h with rfl | rfl <;> norm_num

lemma anticomm_list_perm {α : Type} {f : α → Op G} (hanti : ∀ a b, f a * f b = -(f b * f a))
    {L₁ L₂ : List α} (h : L₁.Perm L₂) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ (L₁.map f).prod = ε • (L₂.map f).prod := by
  induction h with
  | nil => exact ⟨1, Or.inl rfl, by simp⟩
  | cons a _ ih =>
    obtain ⟨ε, hε, heq⟩ := ih
    exact ⟨ε, hε, by simp [heq, mul_smul_comm]⟩
  | swap a b L =>
    refine ⟨-1, Or.inr rfl, ?_⟩
    simp only [List.map_cons, List.prod_cons, ← mul_assoc, hanti b a, op_neg_mul]
    module
  | trans _ _ ih1 ih2 =>
    obtain ⟨ε₁, h₁, he1⟩ := ih1
    obtain ⟨ε₂, h₂, he2⟩ := ih2
    exact ⟨ε₁ * ε₂, sign_mul h₁ h₂, by rw [he1, he2, smul_smul]⟩

lemma cre_anticomm_all (a b : Mode G) : cre a * cre b = -(cre b * cre a) := by
  by_cases h : a = b
  · subst h; rw [cre_nil, neg_zero]
  · exact cre_cre a b h

lemma creList_perm {L₁ L₂ : List (Mode G)} (h : L₁.Perm L₂) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ creList L₁ = ε • creList L₂ :=
  anticomm_list_perm cre_anticomm_all h

lemma annList_perm {L₁ L₂ : List (Mode G)} (h : L₁.Perm L₂) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ annList L₁ = ε • annList L₂ :=
  anticomm_list_perm swap_ann_ann h

lemma creList_dup {L : List (Mode G)} (h : ¬ L.Nodup) : creList L = 0 := by
  obtain ⟨a, L', hperm⟩ : ∃ a L', L.Perm (a :: a :: L') := by
    induction L with
    | nil => exact absurd List.nodup_nil h
    | cons x xs ih =>
      rw [List.nodup_cons] at h
      push Not at h
      by_cases hx : x ∈ xs
      · exact ⟨x, xs.erase x, (List.perm_cons_erase hx).cons x⟩
      · obtain ⟨a, L', hL'⟩ := ih (h hx)
        exact ⟨a, x :: L', (hL'.cons x).trans ((List.Perm.swap a x _).trans
          ((List.Perm.swap a x _).cons a))⟩
  obtain ⟨ε, _, heq⟩ := creList_perm hperm
  rw [heq, creList_cons, creList_cons, ← mul_assoc, cre_nil, zero_mul, smul_zero]

lemma annList_dup {L : List (Mode G)} (h : ¬ L.Nodup) : annList L = 0 := by
  obtain ⟨a, L', hperm⟩ : ∃ a L', L.Perm (a :: a :: L') := by
    induction L with
    | nil => exact absurd List.nodup_nil h
    | cons x xs ih =>
      rw [List.nodup_cons] at h
      push Not at h
      by_cases hx : x ∈ xs
      · exact ⟨x, xs.erase x, (List.perm_cons_erase hx).cons x⟩
      · obtain ⟨a, L', hL'⟩ := ih (h hx)
        exact ⟨a, x :: L', (hL'.cons x).trans ((List.Perm.swap a x _).trans
          ((List.Perm.swap a x _).cons a))⟩
  obtain ⟨ε, _, heq⟩ := annList_perm hperm
  rw [heq, annList_cons, annList_cons, ← mul_assoc, ann_nil, zero_mul, smul_zero]

lemma comm_list_perm {α : Type} {f : α → Op G} (hcomm : ∀ a b, Commute (f a) (f b))
    {L₁ L₂ : List α} (h : L₁.Perm L₂) : (L₁.map f).prod = (L₂.map f).prod := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b L => simp only [List.map_cons, List.prod_cons, ← mul_assoc, (hcomm b a).eq]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma creList_ket_disjoint {L : List (Mode G)} (hnd : L.Nodup) {V : Finset (Mode G)}
    (hd : Disjoint L.toFinset V) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ creList L (ket V) = ε • ket (L.toFinset ∪ V) := by
  induction L with
  | nil => exact ⟨1, Or.inl rfl, by simp [creList]⟩
  | cons a L ih =>
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, disjoint_insert_left] at hd
    obtain ⟨ε₁, hε₁, h1⟩ := ih hnd.2 hd.2
    have ha_not : a ∉ L.toFinset ∪ V := by
      simp [mem_union, List.mem_toFinset, hnd.1, hd.1]
    refine ⟨ε₁ * phase a (L.toFinset ∪ V), sign_mul hε₁ (phase_sign _ _), ?_⟩
    rw [creList_cons, mul_apply_eq_comp, h1, map_smul, cre_ket, if_neg ha_not, smul_smul,
      List.toFinset_cons, insert_union]

lemma creList_ket_not_disjoint {L : List (Mode G)} {V : Finset (Mode G)}
    (hd : ¬ Disjoint L.toFinset V) : creList L (ket V) = 0 := by
  induction L with
  | nil => simp at hd
  | cons a L ih =>
    rw [List.toFinset_cons, disjoint_insert_left] at hd
    rw [creList_cons, mul_apply_eq_comp]
    by_cases hL : Disjoint L.toFinset V
    · have haV : a ∈ V := by tauto
      by_cases hnd : L.Nodup
      · obtain ⟨ε, _, h1⟩ := creList_ket_disjoint hnd hL
        rw [h1, map_smul, cre_ket, if_pos (mem_union_right _ haV), smul_zero]
      · rw [creList_dup hnd, LinearMap.zero_apply, map_zero]
    · rw [ih hL, map_zero]

lemma annList_ket_subset {L : List (Mode G)} (hnd : L.Nodup) {V : Finset (Mode G)}
    (hs : L.toFinset ⊆ V) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ annList L (ket V) = ε • ket (V \ L.toFinset) := by
  induction L with
  | nil => exact ⟨1, Or.inl rfl, by simp [annList]⟩
  | cons a L ih =>
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, insert_subset_iff] at hs
    obtain ⟨ε₁, hε₁, h1⟩ := ih hnd.2 hs.2
    have ha_mem : a ∈ V \ L.toFinset := mem_sdiff.mpr ⟨hs.1, by simp [List.mem_toFinset, hnd.1]⟩
    refine ⟨ε₁ * phase a ((V \ L.toFinset).erase a), sign_mul hε₁ (phase_sign _ _), ?_⟩
    rw [annList_cons, mul_apply_eq_comp, h1, map_smul, ann_ket, if_pos ha_mem, smul_smul,
      List.toFinset_cons]
    congr 2
    ext x
    simp only [mem_erase, mem_sdiff, mem_insert, not_or]
    tauto

lemma annList_ket_not_subset {L : List (Mode G)} {V : Finset (Mode G)}
    (hs : ¬ L.toFinset ⊆ V) : annList L (ket V) = 0 := by
  induction L with
  | nil => simp at hs
  | cons a L ih =>
    rw [List.toFinset_cons, insert_subset_iff] at hs
    rw [annList_cons, mul_apply_eq_comp]
    by_cases hL : L.toFinset ⊆ V
    · have ha : a ∉ V := by tauto
      by_cases hnd : L.Nodup
      · obtain ⟨ε, _, h1⟩ := annList_ket_subset hnd hL
        have ha' : a ∉ V \ L.toFinset := fun h => ha (mem_sdiff.mp h).1
        rw [h1, map_smul, ann_ket, if_neg ha', smul_zero]
      · rw [annList_dup hnd, LinearMap.zero_apply, map_zero]
    · rw [ih hL, map_zero]

lemma vac_apply (L : List (Mode G)) (x : State G) (S : Finset (Mode G)) :
    vac L x S = if ∀ a ∈ L, a ∉ S then x S else 0 := by
  induction L generalizing x with
  | nil => simp [vac]
  | cons a L ih =>
    change ((1 - number a) * vac L) x S = _
    rw [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, Pi.sub_apply, number_diag, ih]
    by_cases ha : a ∈ S
    · simp [ha]
    · simp [ha]

lemma vac_ket (L : List (Mode G)) (V : Finset (Mode G)) :
    vac L (ket V) = if Disjoint V L.toFinset then ket V else 0 := by
  funext S
  rw [vac_apply]
  by_cases hd : Disjoint V L.toFinset
  · simp only [hd, ite_true]
    by_cases hSV : S = V
    · subst hSV
      have h : ∀ a ∈ L, a ∉ S := fun a ha hS =>
        disjoint_left.mp hd hS (List.mem_toFinset.mpr ha)
      rw [ite_eq_left h]
    · simp [ket, hSV]
  · simp only [hd, ite_false, Pi.zero_apply]
    by_cases hSV : S = V
    · subst hSV
      have h : ¬ ∀ a ∈ L, a ∉ S := by
        intro hall
        exact hd (disjoint_left.mpr fun a ha hL => hall a (List.mem_toFinset.mp hL) ha)
      rw [ite_eq_right h]
    · simp [ket, hSV]

lemma vac_expand {L : List (Mode G)} (hnd : L.Nodup) :
    vac L = ∑ W ∈ L.toFinset.powerset, (-1 : ℂ) ^ W.card • (W.toList.map number).prod := by
  induction L with
  | nil => simp [vac]
  | cons a L ih =>
    rw [List.nodup_cons] at hnd
    have ha_not : a ∉ L.toFinset := by simp [List.mem_toFinset, hnd.1]
    have hpow : (a :: L).toFinset.powerset =
        L.toFinset.powerset ∪ L.toFinset.powerset.image (insert a) := by
      rw [List.toFinset_cons, powerset_insert]
    have hdisj : Disjoint L.toFinset.powerset (L.toFinset.powerset.image (insert a)) := by
      rw [disjoint_left]
      intro W hW1 hW2
      obtain ⟨W', _, rfl⟩ := mem_image.mp hW2
      exact ha_not ((mem_powerset.mp hW1) (mem_insert_self a W'))
    have hinj : Set.InjOn (insert a) (L.toFinset.powerset : Set (Finset (Mode G))) := by
      intro W₁ hW₁ W₂ hW₂ heq
      have h1 : a ∉ W₁ := fun h => ha_not (mem_powerset.mp hW₁ h)
      have h2 : a ∉ W₂ := fun h => ha_not (mem_powerset.mp hW₂ h)
      rw [← erase_insert h1, ← erase_insert h2, heq]
    rw [hpow, sum_union hdisj, sum_image hinj]
    have hvac : vac (a :: L) = vac L - number a * vac L := by
      change ((1 : Op G) - number a) * vac L = _
      rw [sub_mul, one_mul]
    rw [hvac, ih hnd.2, Finset.mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun W hW => ?_
    have haW : a ∉ W := fun h => ha_not (mem_powerset.mp hW h)
    have hperm : (insert a W).toList.Perm (a :: W.toList) := by
      refine (List.perm_ext_iff_of_nodup (nodup_toList _)
        (List.nodup_cons.mpr ⟨by simp [haW], nodup_toList W⟩)).mpr fun x => ?_
      simp
    have hprod : number a * (W.toList.map number).prod = ((insert a W).toList.map number).prod :=
      (comm_list_perm number_comm hperm).symm
    rw [card_insert_of_notMem haW, pow_succ, mul_neg_one, mul_smul_comm, hprod]
    module

lemma ann_comm_cre_ann {a : Mode G} {W : List (Mode G)} (ha : a ∉ W) :
    ann a * (creList W * annList W.reverse) = (creList W * annList W.reverse) * ann a := by
  induction W with
  | nil => simp [creList, annList]
  | cons b W ih =>
    simp only [List.mem_cons, not_or] at ha
    rw [creList_cons, List.reverse_cons, annList_append, annList_cons, annList_nil, mul_one]
    calc ann a * (cre b * creList W * (annList W.reverse * ann b))
        = (ann a * cre b) * (creList W * annList W.reverse) * ann b := by simp only [mul_assoc]
      _ = -(cre b * ann a) * (creList W * annList W.reverse) * ann b := by rw [ann_cre a b ha.1]
      _ = -cre b * (ann a * (creList W * annList W.reverse)) * ann b := by
            simp only [op_neg_mul, mul_assoc]
      _ = -cre b * ((creList W * annList W.reverse) * ann a) * ann b := by rw [ih ha.2]
      _ = -cre b * (creList W * annList W.reverse) * (ann a * ann b) := by simp only [mul_assoc]
      _ = -cre b * (creList W * annList W.reverse) * -(ann b * ann a) := by
            rw [ann_ann a b ha.1]
      _ = cre b * creList W * (annList W.reverse * ann b) * ann a := by
            simp only [op_neg_mul, op_mul_neg, neg_neg, mul_assoc]

lemma numberList_eq_cre_ann {W : List (Mode G)} (hnd : W.Nodup) :
    (W.map number).prod = creList W * annList W.reverse := by
  induction W with
  | nil => simp [creList, annList]
  | cons a W ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.prod_cons, ih hnd.2, creList_cons, List.reverse_cons,
      annList_append, annList_cons, annList_nil, mul_one]
    calc number a * (creList W * annList W.reverse)
        = cre a * (ann a * (creList W * annList W.reverse)) := by rw [number, mul_assoc]
      _ = cre a * ((creList W * annList W.reverse) * ann a) := by rw [ann_comm_cre_ann hnd.1]
      _ = cre a * creList W * (annList W.reverse * ann a) := by simp only [mul_assoc]

/-! ## Elementary local matrix units and normal-ordered basis -/

def siteModes (s : Finset (Site G)) : Finset (Mode G) := s ×ˢ univ

def elemOp (s : Finset (Site G)) (U V : Finset (Mode G)) : Op G :=
  creList U.toList * vac (siteModes s).toList * annList V.toList.reverse

def normOp (U V : Finset (Mode G)) : Op G :=
  creList U.toList * annList V.toList.reverse

lemma elemOp_ket_self {s : Finset (Site G)} {U V : Finset (Mode G)}
    (hU : U ⊆ siteModes s) (hV : V ⊆ siteModes s) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ elemOp s U V (ket V) = ε • ket U := by
  have hrev_nd : V.toList.reverse.Nodup := List.nodup_reverse.mpr (nodup_toList V)
  have hrev_set : V.toList.reverse.toFinset = V := by simp
  obtain ⟨ε₁, h₁, h1⟩ := annList_ket_subset hrev_nd (V := V) (by rw [hrev_set])
  obtain ⟨ε₂, h₂, h2⟩ := creList_ket_disjoint (nodup_toList U) (by simp : Disjoint U.toList.toFinset ∅)
  refine ⟨ε₁ * ε₂, sign_mul h₁ h₂, ?_⟩
  rw [elemOp, mul_apply_eq_comp, mul_apply_eq_comp, h1, hrev_set, sdiff_self, Finset.bot_eq_empty,
    map_smul, map_smul, vac_ket, ite_eq_left (disjoint_empty_left _), h2, smul_smul]
  simp

lemma elemOp_ket_ne {s : Finset (Site G)} {U V V' : Finset (Mode G)}
    (hV : V ⊆ siteModes s) (hV' : V' ⊆ siteModes s) (hne : V' ≠ V) :
    elemOp s U V (ket V') = 0 := by
  rw [elemOp, mul_apply_eq_comp, mul_apply_eq_comp]
  have hrev_nd : V.toList.reverse.Nodup := List.nodup_reverse.mpr (nodup_toList V)
  have hrev_set : V.toList.reverse.toFinset = V := by simp
  by_cases hsub : V ⊆ V'
  · obtain ⟨ε₁, _, h1⟩ := annList_ket_subset hrev_nd (V := V') (by rw [hrev_set]; exact hsub)
    rw [h1, hrev_set, map_smul, vac_ket]
    have hnd : ¬ Disjoint (V' \ V) (siteModes s).toList.toFinset := by
      have htf : (siteModes s).toList.toFinset = siteModes s := by ext x; simp
      rw [htf]
      intro hd
      apply hne
      apply Subset.antisymm _ hsub
      intro x hx
      by_contra hxV
      exact disjoint_left.mp hd (mem_sdiff.mpr ⟨hx, hxV⟩) (hV' hx)
    rw [ite_eq_right hnd, smul_zero, map_zero]
  · rw [annList_ket_not_subset (by rw [hrev_set]; exact hsub), map_zero, map_zero]

lemma vac_central_away {s : Finset (Site G)} {i : Site G} (hi : i ∉ s) :
    Central (vac (siteModes s).toList) i := by
  have hmem : ∀ a ∈ (siteModes s).toList, a.1 ≠ i := by
    intro a ha heq
    rw [mem_toList, siteModes, mem_product] at ha
    exact hi (heq ▸ ha.1)
  have hprod : ∀ L : List (Mode G), (∀ a ∈ L, a.1 ≠ i) → Central (vac L) i := by
    intro L hL
    induction L with
    | nil => intro σ; exact ⟨Commute.one_left _, Commute.one_left _⟩
    | cons a L ih =>
      have ha : a.1 ≠ i := hL a (List.mem_cons_self ..)
      have hrest := ih (fun b hb => hL b (List.mem_cons_of_mem a hb))
      intro σ
      have hne : (i, σ) ≠ a := fun h => ha (congrArg Prod.fst h.symm)
      have hc1 : Commute ((1 : Op G) - number a) (ann (i, σ)) :=
        (Commute.one_left _).sub_left (ann_number_comm (i, σ) a hne).symm
      have hc2 : Commute ((1 : Op G) - number a) (cre (i, σ)) :=
        (Commute.one_left _).sub_left (cre_number_comm (i, σ) a hne).symm
      exact ⟨hc1.mul_left (hrest σ).1, hc2.mul_left (hrest σ).2⟩
  exact hprod _ hmem

lemma elemOp_away {s : Finset (Site G)} {U V : Finset (Mode G)}
    (hU : U ⊆ siteModes s) (hV : V ⊆ siteModes s) (heven : (U.card + V.card) % 2 = 0)
    {i : Site G} (hi : i ∉ s) : Central (elemOp s U V) i := by
  have hanti_cre (L : List (Mode G)) (hL : ∀ a ∈ L, a.1 ≠ i) (σ : Spin) :
      creList L * ann (i, σ) = (-1 : ℂ) ^ L.length • (ann (i, σ) * creList L) ∧
      creList L * cre (i, σ) = (-1 : ℂ) ^ L.length • (cre (i, σ) * creList L) := by
    induction L with
    | nil => simp [creList]
    | cons a L ih =>
      have ha : a.1 ≠ i := hL a (List.mem_cons_self ..)
      have hne : a ≠ (i, σ) := fun h => ha (congrArg Prod.fst h)
      obtain ⟨h1, h2⟩ := ih (fun b hb => hL b (List.mem_cons_of_mem a hb))
      constructor
      · rw [creList_cons, mul_assoc, h1, mul_smul_comm, ← mul_assoc, cre_ann a (i, σ) hne,
          op_neg_mul, mul_assoc, List.length_cons, pow_succ, mul_neg_one, smul_neg, ← neg_smul]
      · rw [creList_cons, mul_assoc, h2, mul_smul_comm, ← mul_assoc, cre_cre a (i, σ) hne,
          op_neg_mul, mul_assoc, List.length_cons, pow_succ, mul_neg_one, smul_neg, ← neg_smul]
  have hanti_ann (L : List (Mode G)) (hL : ∀ a ∈ L, a.1 ≠ i) (σ : Spin) :
      annList L * ann (i, σ) = (-1 : ℂ) ^ L.length • (ann (i, σ) * annList L) ∧
      annList L * cre (i, σ) = (-1 : ℂ) ^ L.length • (cre (i, σ) * annList L) := by
    induction L with
    | nil => simp [annList]
    | cons a L ih =>
      have ha : a.1 ≠ i := hL a (List.mem_cons_self ..)
      have hne : a ≠ (i, σ) := fun h => ha (congrArg Prod.fst h)
      obtain ⟨h1, h2⟩ := ih (fun b hb => hL b (List.mem_cons_of_mem a hb))
      constructor
      · rw [annList_cons, mul_assoc, h1, mul_smul_comm, ← mul_assoc, ann_ann a (i, σ) hne,
          op_neg_mul, mul_assoc, List.length_cons, pow_succ, mul_neg_one, smul_neg, ← neg_smul]
      · rw [annList_cons, mul_assoc, h2, mul_smul_comm, ← mul_assoc, ann_cre a (i, σ) hne,
          op_neg_mul, mul_assoc, List.length_cons, pow_succ, mul_neg_one, smul_neg, ← neg_smul]
  have hLU : ∀ a ∈ U.toList, a.1 ≠ i := fun a ha heq =>
    hi (heq ▸ (mem_product.mp (hU (mem_toList.mp ha))).1)
  have hLV : ∀ a ∈ V.toList.reverse, a.1 ≠ i := fun a ha heq =>
    hi (heq ▸ (mem_product.mp (hV (mem_toList.mp (List.mem_reverse.mp ha)))).1)
  have hpow : (-1 : ℂ) ^ V.toList.reverse.length * (-1 : ℂ) ^ U.toList.length = 1 := by
    rw [List.length_reverse, length_toList, length_toList, ← pow_add, add_comm]
    exact (Nat.even_iff.mpr heven).neg_one_pow
  intro σ
  obtain ⟨hc1, hc2⟩ := hanti_cre U.toList hLU σ
  obtain ⟨ha1, ha2⟩ := hanti_ann V.toList.reverse hLV σ
  obtain ⟨hv1, hv2⟩ := vac_central_away hi σ
  constructor
  · change creList U.toList * vac (siteModes s).toList * annList V.toList.reverse * ann (i, σ) =
      ann (i, σ) * (creList U.toList * vac (siteModes s).toList * annList V.toList.reverse)
    rw [mul_assoc, ha1, mul_smul_comm, ← mul_assoc, mul_assoc (creList U.toList), hv1.eq,
      ← mul_assoc (creList U.toList), hc1, smul_mul_assoc, smul_mul_assoc, smul_smul, hpow,
      one_smul]
    simp only [mul_assoc]
  · change creList U.toList * vac (siteModes s).toList * annList V.toList.reverse * cre (i, σ) =
      cre (i, σ) * (creList U.toList * vac (siteModes s).toList * annList V.toList.reverse)
    rw [mul_assoc, ha2, mul_smul_comm, ← mul_assoc, mul_assoc (creList U.toList), hv2.eq,
      ← mul_assoc (creList U.toList), hc2, smul_mul_assoc, smul_mul_assoc, smul_smul, hpow,
      one_smul]
    simp only [mul_assoc]

/-- Local completeness in the matrix-unit basis `elemOp s U V`. -/
lemma local_elem_expand {s : Finset (Site G)} {A : Op G} {C : ℝ} (hC : 0 ≤ C)
    (haway : ∀ i ∉ s, Central A i) (hbnd : OpBound A C)
    (hpar : ∀ U V : Finset (Mode G), A (ket V) U ≠ 0 → (U.card + V.card) % 2 = 0) :
    ∃ a : Finset (Mode G) → Finset (Mode G) → ℂ, (∀ U V, ‖a U V‖ ≤ C) ∧
      A = ∑ U ∈ (siteModes s).powerset, ∑ V ∈ (siteModes s).powerset, a U V • elemOp s U V := by
  classical
  have hsign (U V : Finset (Mode G)) :
      ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
        (U ⊆ siteModes s → V ⊆ siteModes s → elemOp s U V (ket V) = ε • ket U) := by
    by_cases hU : U ⊆ siteModes s
    · by_cases hV : V ⊆ siteModes s
      · obtain ⟨ε, hε, heq⟩ := elemOp_ket_self hU hV
        exact ⟨ε, hε, fun _ _ => heq⟩
      · exact ⟨1, Or.inl rfl, fun _ h => absurd h hV⟩
    · exact ⟨1, Or.inl rfl, fun h _ => absurd h hU⟩
  choose ε hε helem using hsign
  let a : Finset (Mode G) → Finset (Mode G) → ℂ := fun U V =>
    if (U.card + V.card) % 2 = 0 then ε U V * A (ket V) U else 0
  refine ⟨a, fun U V => ?_, ?_⟩
  · unfold a
    split_ifs
    · rw [norm_mul, sign_norm (hε U V), one_mul]
      exact norm_matrix_elem hC hbnd U V
    · simpa using hC
  let B : Op G := ∑ U ∈ (siteModes s).powerset, ∑ V ∈ (siteModes s).powerset, a U V • elemOp s U V
  have hBaway : ∀ i ∉ s, Central B i := by
    intro i hi σ
    constructor
    · refine Commute.sum_left _ _ _ fun U hU => Commute.sum_left _ _ _ fun V hV => ?_
      by_cases hp : (U.card + V.card) % 2 = 0
      · exact ((elemOp_away (mem_powerset.mp hU) (mem_powerset.mp hV) hp hi σ).1).smul_left _
      · simp [a, hp]
    · refine Commute.sum_left _ _ _ fun U hU => Commute.sum_left _ _ _ fun V hV => ?_
      by_cases hp : (U.card + V.card) % 2 = 0
      · exact ((elemOp_away (mem_powerset.mp hU) (mem_powerset.mp hV) hp hi σ).2).smul_left _
      · simp [a, hp]
  let D : Op G := A - B
  have hDaway : ∀ i ∉ s, Central D i := fun i hi σ =>
    ⟨(haway i hi σ).1.sub_left (hBaway i hi σ).1, (haway i hi σ).2.sub_left (hBaway i hi σ).2⟩
  have hDbase : ∀ V ⊆ siteModes s, D (ket V) = 0 := by
    intro V hV
    funext U
    by_cases hU : U ⊆ siteModes s
    · have hBU : B (ket V) U = A (ket V) U := by
        simp only [B, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        rw [sum_eq_single U _ (fun h => absurd (mem_powerset.mpr hU) h)]
        · rw [sum_eq_single V _ (fun h => absurd (mem_powerset.mpr hV) h)]
          · rw [helem U V hU hV]
            simp only [Pi.smul_apply, smul_eq_mul, ket, ite_true, mul_one, a]
            by_cases hp : (U.card + V.card) % 2 = 0
            · simp only [hp, ite_true]
              rw [mul_comm (ε U V), mul_assoc, sign_sq (hε U V), mul_one]
            · simp only [hp, ite_false, zero_mul]
              by_contra hne
              exact hp (hpar U V (Ne.symm hne))
          · intro V' hV' hne
            rw [elemOp_ket_ne (mem_powerset.mp hV') hV hne.symm]; simp
        · intro U' hU' hne
          refine sum_eq_zero fun V' hV' => ?_
          by_cases hVV' : V' = V
          · rw [hVV', helem U' V (mem_powerset.mp hU') hV]
            simp [ket, hne.symm]
          · rw [elemOp_ket_ne (mem_powerset.mp hV') hV (Ne.symm hVV')]; simp
      simp [D, hBU]
    · obtain ⟨m, hmU, hmOut⟩ : ∃ m ∈ U, m ∉ siteModes s := by
        by_contra hall; push_neg at hall; exact hU hall
      have hms : m.1 ∉ s := fun h => hmOut (mem_product.mpr ⟨h, mem_univ _⟩)
      have hmV : m ∉ V := fun h => hmOut (hV h)
      have hketU : ket U = phase m (U.erase m) • cre m (ket (U.erase m)) := by
        rw [cre_ket, if_neg (notMem_erase m U), insert_erase hmU, smul_smul, phase_sq, one_smul]
      have hov : D (ket V) U = 0 := by
        rw [← matrix_elem_eq, hketU, ov_smul_left, adj_cre]
        have hc : ann m (D (ket V)) = D (ann m (ket V)) :=
          (DFunLike.congr_fun (hDaway m.1 hms m.2).1.eq (ket V)).symm
        rw [hc, ann_ket, if_neg hmV, map_zero, show overlap (ket (U.erase m)) 0 = 0 by
          simp [overlap], mul_zero]
      exact hov
  have hDall : ∀ n (V : Finset (Mode G)), (V \ siteModes s).card = n → D (ket V) = 0 := by
    intro n
    induction n with
    | zero =>
      intro V hcard
      rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hcard
      exact hDbase V hcard
    | succ n ih =>
      intro V hcard
      obtain ⟨m, hm⟩ : (V \ siteModes s).Nonempty := card_pos.mp (by omega)
      obtain ⟨hmV, hmOut⟩ := mem_sdiff.mp hm
      have hms : m.1 ∉ s := fun h => hmOut (mem_product.mpr ⟨h, mem_univ _⟩)
      have hcard' : (V.erase m \ siteModes s).card = n := by
        have heq : V.erase m \ siteModes s = (V \ siteModes s).erase m := by
          ext x; simp only [mem_sdiff, mem_erase]; tauto
        rw [heq, card_erase_of_mem hm, hcard]; omega
      have hketV : ket V = phase m (V.erase m) • cre m (ket (V.erase m)) := by
        rw [cre_ket, if_neg (notMem_erase m V), insert_erase hmV, smul_smul, phase_sq, one_smul]
      rw [hketV, map_smul]
      have hc : D (cre m (ket (V.erase m))) = cre m (D (ket (V.erase m))) :=
        DFunLike.congr_fun (hDaway m.1 hms m.2).2.eq (ket (V.erase m))
      rw [hc, ih (V.erase m) hcard', map_zero, smul_zero]
  exact sub_eq_zero.mp (op_ext_ket fun V => hDall _ V rfl)

/-- Expand `elemOp s U V` into normal-ordered monomials `normOp (U ∪ W) (V ∪ W)`. -/
lemma elemOp_eq_sum_normOp {s : Finset (Site G)} {U V : Finset (Mode G)}
    (hU : U ⊆ siteModes s) (hV : V ⊆ siteModes s) :
    ∃ η : Finset (Mode G) → ℂ, (∀ W, ‖η W‖ ≤ 1) ∧
      elemOp s U V =
        ∑ W ∈ (siteModes s).powerset,
          if Disjoint W U ∧ Disjoint W V then η W • normOp (U ∪ W) (V ∪ W) else 0 := by
  classical
  have hterm (W : Finset (Mode G)) :
      ∃ η : ℂ, ‖η‖ ≤ 1 ∧
        (-1 : ℂ) ^ W.card • (creList (U.toList ++ W.toList) *
          annList (V.toList ++ W.toList).reverse) =
        if Disjoint W U ∧ Disjoint W V then η • normOp (U ∪ W) (V ∪ W) else 0 := by
    by_cases hdisj : Disjoint W U ∧ Disjoint W V
    · have hpermU : (U.toList ++ W.toList).Perm (U ∪ W).toList := by
        have hnd : (U.toList ++ W.toList).Nodup :=
          List.nodup_append.mpr ⟨nodup_toList U, nodup_toList W, fun a ha b hb heq =>
            disjoint_right.mp hdisj.1 (mem_toList.mp ha) (heq ▸ mem_toList.mp hb)⟩
        exact (List.perm_ext_iff_of_nodup hnd (nodup_toList _)).mpr fun x => by simp
      have hpermV : (V.toList ++ W.toList).reverse.Perm (V ∪ W).toList.reverse := by
        have hnd : (V.toList ++ W.toList).Nodup :=
          List.nodup_append.mpr ⟨nodup_toList V, nodup_toList W, fun a ha b hb heq =>
            disjoint_right.mp hdisj.2 (mem_toList.mp ha) (heq ▸ mem_toList.mp hb)⟩
        exact (List.perm_ext_iff_of_nodup (List.nodup_reverse.mpr hnd)
          (List.nodup_reverse.mpr (nodup_toList _))).mpr fun x => by simp; tauto
      obtain ⟨ε₁, h₁, h1⟩ := creList_perm hpermU
      obtain ⟨ε₂, h₂, h2⟩ := annList_perm hpermV
      refine ⟨(-1 : ℂ) ^ W.card * (ε₁ * ε₂), ?_, ?_⟩
      · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          sign_norm (sign_mul h₁ h₂)]
      · rw [ite_eq_left hdisj, h1, h2, normOp, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
        congr 1; ring
    · refine ⟨0, by norm_num, ?_⟩
      rw [ite_eq_right hdisj]
      by_cases hdU : Disjoint W U
      · have hdV : ¬ Disjoint W V := fun h => hdisj ⟨hdU, h⟩
        have hdup : ¬ (V.toList ++ W.toList).reverse.Nodup := by
          rw [List.nodup_reverse, List.nodup_append]
          intro ⟨_, _, hne⟩
          apply hdV
          exact disjoint_left.mpr fun a haW haV =>
            hne a (mem_toList.mpr haV) a (mem_toList.mpr haW) rfl
        rw [annList_dup hdup, mul_zero, smul_zero]
      · have hdup : ¬ (U.toList ++ W.toList).Nodup := by
          rw [List.nodup_append]
          intro ⟨_, _, hne⟩
          apply hdU
          exact disjoint_left.mpr fun a haW haU =>
            hne a (mem_toList.mpr haU) a (mem_toList.mpr haW) rfl
        rw [creList_dup hdup, zero_mul, smul_zero]
  choose η hη hteq using hterm
  refine ⟨η, hη, ?_⟩
  have htf : (siteModes s).toList.toFinset = siteModes s := by ext x; simp
  rw [elemOp, vac_expand (nodup_toList (siteModes s)), htf, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun W _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, numberList_eq_cre_ann (nodup_toList W)]
  have hassoc : creList U.toList * (creList W.toList * annList W.toList.reverse) *
      annList V.toList.reverse =
      creList (U.toList ++ W.toList) * annList (V.toList ++ W.toList).reverse := by
    rw [creList_append, List.reverse_append, annList_append]
    simp only [mul_assoc]
  rw [hassoc, hteq W]

/-- Normal-ordered expansion with explicit uniform coefficient bound `4^s.card * C`. -/
lemma local_norm_expand {s : Finset (Site G)} {A : Op G} {C : ℝ} (hC : 0 ≤ C)
    (haway : ∀ i ∉ s, Central A i) (hbnd : OpBound A C)
    (hpar : ∀ U V : Finset (Mode G), A (ket V) U ≠ 0 → (U.card + V.card) % 2 = 0) :
    ∃ b : Finset (Mode G) → Finset (Mode G) → ℂ,
      (∀ U V, ‖b U V‖ ≤ (4 : ℝ) ^ s.card * C) ∧
      A = ∑ U ∈ (siteModes s).powerset, ∑ V ∈ (siteModes s).powerset, b U V • normOp U V := by
  classical
  obtain ⟨a, ha, hA⟩ := local_elem_expand hC haway hbnd hpar
  have hexp (U V : Finset (Mode G)) :
      ∃ η : Finset (Mode G) → ℂ, (∀ W, ‖η W‖ ≤ 1) ∧
        (U ⊆ siteModes s → V ⊆ siteModes s →
          elemOp s U V = ∑ W ∈ (siteModes s).powerset,
            if Disjoint W U ∧ Disjoint W V then η W • normOp (U ∪ W) (V ∪ W) else 0) := by
    by_cases hU : U ⊆ siteModes s
    · by_cases hV : V ⊆ siteModes s
      · obtain ⟨η, hη, heq⟩ := elemOp_eq_sum_normOp hU hV
        exact ⟨η, hη, fun _ _ => heq⟩
      · exact ⟨fun _ => 0, fun _ => by norm_num, fun _ h => absurd h hV⟩
    · exact ⟨fun _ => 0, fun _ => by norm_num, fun h _ => absurd h hU⟩
  choose η hη hηeq using hexp
  let b : Finset (Mode G) → Finset (Mode G) → ℂ := fun U₁ V₁ =>
    if U₁ ⊆ siteModes s ∧ V₁ ⊆ siteModes s then
      ∑ W ∈ (U₁ ∩ V₁).powerset, a (U₁ \ W) (V₁ \ W) * η (U₁ \ W) (V₁ \ W) W
    else 0
  refine ⟨b, ?_, ?_⟩
  · intro U₁ V₁
    by_cases hUV : U₁ ⊆ siteModes s ∧ V₁ ⊆ siteModes s
    · simp only [b, hUV, and_self, ite_true]
      have hcard_le : (U₁ ∩ V₁).card ≤ (siteModes s).card :=
        card_le_card (inter_subset_left.trans hUV.1)
      have hcard_sm : (siteModes s).card = 2 * s.card := by
        simp [siteModes, card_product, mul_comm]
      have hpow_le : ((U₁ ∩ V₁).powerset.card : ℝ) ≤ (4 : ℝ) ^ s.card := by
        rw [card_powerset]
        have h1 : (2 : ℝ) ^ (U₁ ∩ V₁).card ≤ (2 : ℝ) ^ (2 * s.card) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) (hcard_le.trans_eq hcard_sm)
        calc ((2 ^ (U₁ ∩ V₁).card : ℕ) : ℝ) = (2 : ℝ) ^ (U₁ ∩ V₁).card := by push_cast; rfl
          _ ≤ (2 : ℝ) ^ (2 * s.card) := h1
          _ = ((2 : ℝ) ^ 2) ^ s.card := by rw [pow_mul]
          _ = (4 : ℝ) ^ s.card := by norm_num
      calc ‖∑ W ∈ (U₁ ∩ V₁).powerset, a (U₁ \ W) (V₁ \ W) * η (U₁ \ W) (V₁ \ W) W‖
          ≤ ∑ W ∈ (U₁ ∩ V₁).powerset, ‖a (U₁ \ W) (V₁ \ W) * η (U₁ \ W) (V₁ \ W) W‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _W ∈ (U₁ ∩ V₁).powerset, C := by
            refine sum_le_sum fun W _ => ?_
            rw [norm_mul]
            exact (mul_le_mul (ha _ _) (hη _ _ _) (norm_nonneg _) hC).trans (by rw [mul_one])
        _ = ((U₁ ∩ V₁).powerset.card : ℝ) * C := by simp
        _ ≤ (4 : ℝ) ^ s.card * C := mul_le_mul_of_nonneg_right hpow_le hC
    · simp only [b, hUV, ite_false, norm_zero]
      positivity
  · rw [hA]
    have hstep1 :
        (∑ U ∈ (siteModes s).powerset, ∑ V ∈ (siteModes s).powerset, a U V • elemOp s U V) =
        ∑ U ∈ (siteModes s).powerset, ∑ V ∈ (siteModes s).powerset, ∑ W ∈ (siteModes s).powerset,
          if Disjoint W U ∧ Disjoint W V then
            (a U V * η U V W) • normOp (U ∪ W) (V ∪ W)
          else 0 := by
      refine sum_congr rfl fun U hU => sum_congr rfl fun V hV => ?_
      rw [hηeq U V (mem_powerset.mp hU) (mem_powerset.mp hV), Finset.smul_sum]
      refine sum_congr rfl fun W _ => ?_
      split_ifs <;> simp [smul_smul]
    rw [hstep1]
    -- Re-index each triple (U, V, W) with W disjoint from U, V to (U₁, V₁, W) = (U ∪ W, V ∪ W, W)
    let P := (siteModes s).powerset
    have hreidx :
        (∑ U ∈ P, ∑ V ∈ P, ∑ W ∈ P,
          if Disjoint W U ∧ Disjoint W V then (a U V * η U V W) • normOp (U ∪ W) (V ∪ W) else 0) =
        ∑ U₁ ∈ P, ∑ V₁ ∈ P, ∑ W ∈ P,
          if W ⊆ U₁ ∩ V₁ then
            (a (U₁ \ W) (V₁ \ W) * η (U₁ \ W) (V₁ \ W) W) • normOp U₁ V₁
          else 0 := by
      have hL' : (∑ U ∈ P, ∑ V ∈ P, ∑ W ∈ P,
          if Disjoint W U ∧ Disjoint W V then (a U V * η U V W) • normOp (U ∪ W) (V ∪ W) else 0) =
          ∑ W ∈ P, ∑ U ∈ P,
            if Disjoint W U then
              ∑ V ∈ P, if Disjoint W V then (a U V * η U V W) • normOp (U ∪ W) (V ∪ W) else 0
            else 0 := by
        calc _ = ∑ U ∈ P, ∑ W ∈ P, ∑ V ∈ P,
                if Disjoint W U ∧ Disjoint W V then (a U V * η U V W) • normOp (U ∪ W) (V ∪ W) else 0 :=
                sum_congr rfl fun U _ => sum_comm
          _ = ∑ W ∈ P, ∑ U ∈ P, ∑ V ∈ P,
                if Disjoint W U ∧ Disjoint W V then (a U V * η U V W) • normOp (U ∪ W) (V ∪ W) else 0 :=
                sum_comm
          _ = _ := sum_congr rfl fun W _ => sum_congr rfl fun U _ => by
                by_cases hWU : Disjoint W U <;> simp [hWU]
      have hR' : (∑ U₁ ∈ P, ∑ V₁ ∈ P, ∑ W ∈ P,
          if W ⊆ U₁ ∩ V₁ then (a (U₁ \ W) (V₁ \ W) * η (U₁ \ W) (V₁ \ W) W) • normOp U₁ V₁ else 0) =
          ∑ W ∈ P, ∑ U₁ ∈ P,
            if W ⊆ U₁ then
              ∑ V₁ ∈ P, if W ⊆ V₁ then (a (U₁ \ W) (V₁ \ W) * η (U₁ \ W) (V₁ \ W) W) • normOp U₁ V₁ else 0
            else 0 := by
        calc _ = ∑ U₁ ∈ P, ∑ W ∈ P, ∑ V₁ ∈ P,
                if W ⊆ U₁ ∩ V₁ then (a (U₁ \ W) (V₁ \ W) * η (U₁ \ W) (V₁ \ W) W) • normOp U₁ V₁ else 0 :=
                sum_congr rfl fun U₁ _ => sum_comm
          _ = ∑ W ∈ P, ∑ U₁ ∈ P, ∑ V₁ ∈ P,
                if W ⊆ U₁ ∩ V₁ then (a (U₁ \ W) (V₁ \ W) * η (U₁ \ W) (V₁ \ W) W) • normOp U₁ V₁ else 0 :=
                sum_comm
          _ = _ := sum_congr rfl fun W _ => sum_congr rfl fun U₁ _ => by
                by_cases hWU : W ⊆ U₁ <;> simp [subset_inter_iff, hWU]
      rw [hL', hR']
      refine sum_congr rfl fun W hW => ?_
      have hWs : W ⊆ siteModes s := mem_powerset.mp hW
      rw [← sum_filter, ← sum_filter]
      refine sum_bij (fun U _ => U ∪ W) ?_ ?_ ?_ ?_
      · intro U hU
        rw [mem_filter] at hU ⊢
        exact ⟨mem_powerset.mpr (union_subset (mem_powerset.mp hU.1) hWs), subset_union_right⟩
      · intro U hU U' hU' heq
        rw [mem_filter] at hU hU'
        have h1 : (U ∪ W) \ W = U := union_sdiff_cancel_right hU.2.symm
        have h2 : (U' ∪ W) \ W = U' := union_sdiff_cancel_right hU'.2.symm
        rw [← h1, ← h2, heq]
      · intro U₁ hU₁
        rw [mem_filter] at hU₁
        exact ⟨U₁ \ W, mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp hU₁.1)),
          disjoint_sdiff_self_right⟩, sdiff_union_of_subset hU₁.2⟩
      · intro U hU
        rw [mem_filter] at hU
        have hUW : (U ∪ W) \ W = U := union_sdiff_cancel_right hU.2.symm
        rw [← sum_filter, ← sum_filter]
        refine sum_bij (fun V _ => V ∪ W) ?_ ?_ ?_ ?_
        · intro V hV
          rw [mem_filter] at hV ⊢
          exact ⟨mem_powerset.mpr (union_subset (mem_powerset.mp hV.1) hWs), subset_union_right⟩
        · intro V hV V' hV' heq
          rw [mem_filter] at hV hV'
          have h1 : (V ∪ W) \ W = V := union_sdiff_cancel_right hV.2.symm
          have h2 : (V' ∪ W) \ W = V' := union_sdiff_cancel_right hV'.2.symm
          rw [← h1, ← h2, heq]
        · intro V₁ hV₁
          rw [mem_filter] at hV₁
          exact ⟨V₁ \ W, mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp hV₁.1)),
            disjoint_sdiff_self_right⟩, sdiff_union_of_subset hV₁.2⟩
        · intro V hV
          rw [mem_filter] at hV
          have hVW : (V ∪ W) \ W = V := union_sdiff_cancel_right hV.2.symm
          rw [hUW, hVW]
    rw [hreidx]
    refine sum_congr rfl fun U₁ hU₁ => sum_congr rfl fun V₁ hV₁ => ?_
    have hUV : U₁ ⊆ siteModes s ∧ V₁ ⊆ siteModes s := ⟨mem_powerset.mp hU₁, mem_powerset.mp hV₁⟩
    simp only [b, hUV, and_self, ite_true, Finset.sum_smul]
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext W
    simp only [mem_filter, P, mem_powerset, subset_inter_iff]
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨h.1.trans hUV.1, h⟩

/-- Linear independence of the normal-ordered monomials `normOp U V` on `s`. -/
lemma normOp_linear_indep {s : Finset (Site G)} {b : Finset (Mode G) → Finset (Mode G) → ℂ}
    (h0 : (∑ U ∈ (siteModes s).powerset, ∑ V ∈ (siteModes s).powerset, b U V • normOp U V) = 0)
    {U V : Finset (Mode G)} (hU : U ⊆ siteModes s) (hV : V ⊆ siteModes s) :
    b U V = 0 := by
  have hmain : ∀ n : ℕ, ∀ U V : Finset (Mode G),
      U ⊆ siteModes s → V ⊆ siteModes s → U.card = n → b U V = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U V hU hV hcard
      have heval : (∑ U' ∈ (siteModes s).powerset, ∑ V' ∈ (siteModes s).powerset,
          b U' V' • normOp U' V') (ket V) U = 0 := by rw [h0]; rfl
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at heval
      have hterm_zero : ∀ U' ∈ (siteModes s).powerset, ∀ V' ∈ (siteModes s).powerset,
          (U' ≠ U ∨ V' ≠ V) → b U' V' * normOp U' V' (ket V) U = 0 := by
        intro U' hU' V' hV' hne
        have hrev_nd : V'.toList.reverse.Nodup := List.nodup_reverse.mpr (nodup_toList V')
        have hrev_set : V'.toList.reverse.toFinset = V' := by simp
        by_cases hsubV : V' ⊆ V
        · obtain ⟨ε₁, _, h1⟩ := annList_ket_subset hrev_nd (V := V) (by rw [hrev_set]; exact hsubV)
          by_cases hdisj : Disjoint U'.toList.toFinset (V \ V')
          · obtain ⟨ε₂, _, h2⟩ := creList_ket_disjoint (nodup_toList U') hdisj
            have htfU' : U'.toList.toFinset = U' := by ext x; simp
            rw [htfU'] at hdisj h2
            have hn : normOp U' V' (ket V) U = (ε₁ * ε₂) * ket (U' ∪ (V \ V')) U := by
              rw [normOp, mul_apply_eq_comp, h1, hrev_set, map_smul, h2, smul_smul]; rfl
            by_cases hUe : U = U' ∪ (V \ V')
            · have hU'sub : U' ⊆ U := hUe ▸ subset_union_left
              by_cases hU'eq : U' = U
              · subst hU'eq
                have hVdiff : V \ V' = ∅ := by
                  ext x
                  simp only [notMem_empty, iff_false]
                  intro hx
                  have hxU : x ∈ U' := hUe ▸ mem_union_right U' hx
                  exact disjoint_left.mp hdisj hxU hx
                have hV'eq : V' = V := Subset.antisymm hsubV (sdiff_eq_empty_iff_subset.mp hVdiff)
                rcases hne with h | h
                · exact absurd rfl h
                · exact absurd hV'eq h
              · have hlt : U'.card < n := by
                  rw [← hcard]; exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hU'sub, hU'eq⟩)
                rw [ih U'.card hlt U' V' (mem_powerset.mp hU') (mem_powerset.mp hV') rfl, zero_mul]
            · rw [hn, ket, ite_eq_right hUe, mul_zero, mul_zero]
          · rw [normOp, mul_apply_eq_comp, h1, hrev_set, map_smul,
              creList_ket_not_disjoint hdisj, smul_zero]; simp
        · rw [normOp, mul_apply_eq_comp,
            annList_ket_not_subset (by rw [hrev_set]; exact hsubV), map_zero]; simp
      rw [sum_eq_single U _ (fun h => absurd (mem_powerset.mpr hU) h)] at heval
      · rw [sum_eq_single V _ (fun h => absurd (mem_powerset.mpr hV) h)] at heval
        · have hrev_nd : V.toList.reverse.Nodup := List.nodup_reverse.mpr (nodup_toList V)
          have hrev_set : V.toList.reverse.toFinset = V := by simp
          obtain ⟨ε₁, hε₁, h1⟩ := annList_ket_subset hrev_nd (V := V) (by rw [hrev_set])
          obtain ⟨ε₂, hε₂, h2⟩ := creList_ket_disjoint (nodup_toList U) (by simp : Disjoint U.toList.toFinset ∅)
          have hn : normOp U V (ket V) U = ε₁ * ε₂ := by
            rw [normOp, mul_apply_eq_comp, h1, hrev_set, sdiff_self, Finset.bot_eq_empty,
              map_smul, h2, smul_smul]
            simp [ket]
          rw [hn] at heval
          have hne0 : ε₁ * ε₂ ≠ 0 := by
            rcases sign_mul hε₁ hε₂ with h | h <;> rw [h] <;> norm_num
          exact (mul_eq_zero.mp heval).resolve_right hne0
        · intro V' hV' hne; exact hterm_zero U (mem_powerset.mpr hU) V' hV' (Or.inr hne)
      · intro U' hU' hne
        exact sum_eq_zero fun V' hV' => hterm_zero U' hU' V' hV' (Or.inl hne)
  exact hmain U.card U V hU hV rfl

/-! ## Normal-ordered site-profile basis and SU(2) spin invariance -/

/-- A creation/annihilation occupancy profile on `M` indexed slots (`0, 1, 2` particles per slot). -/
abbrev Profile (M : ℕ) := (Fin M → Fin 3) × (Fin M → Fin 3)

section ProfileBasis
variable {M : ℕ}

def c2List (P : Profile M) : List (Fin M) := (List.finRange M).filter (fun a => decide (P.1 a = 2))
def c1List (P : Profile M) : List (Fin M) := (List.finRange M).filter (fun a => decide (P.1 a = 1))
def a1List (P : Profile M) : List (Fin M) := (List.finRange M).filter (fun a => decide (P.2 a = 1))
def a2List (P : Profile M) : List (Fin M) := (List.finRange M).filter (fun a => decide (P.2 a = 2))

def legCount (P : Profile M) : ℕ := (c1List P).length + (a1List P).length

def legPat (P : Profile M) (k : Fin (legCount P)) : Bool :=
  decide (k.val < (c1List P).length)

def legIdx (P : Profile M) (k : Fin (legCount P)) : Fin M :=
  if h : k.val < (c1List P).length then
    (c1List P)[k.val]
  else
    (a1List P)[k.val - (c1List P).length]'(by have := k.isLt; unfold legCount at this; omega)

def profGrade (P : Profile M) : ℤ :=
  (2 * (a2List P).length + (a1List P).length : ℤ) -
    (2 * (c2List P).length + (c1List P).length : ℤ)

def Active (d : ℕ) (P : Profile M) : Prop :=
  ∀ a : Fin M, d ≤ a.val → P.1 a = 0 ∧ P.2 a = 0

def doubleCre (sites : Fin M → Site G) (P : Profile M) : Op G :=
  ((c2List P).map (fun a => dag (onsitePair (sites a)))).prod

def doubleAnn (sites : Fin M → Site G) (P : Profile M) : Op G :=
  ((a2List P).map (fun a => onsitePair (sites a))).prod

def profMono (sites : Fin M → Site G) (P : Profile M) (σ : Spins (legCount P)) : Op G :=
  doubleCre sites P * psiWord (legPat P) (fun k => sites (legIdx P k)) σ * doubleAnn sites P

lemma legCount_even_of_grade {P : Profile M} {k : ℤ} (h : profGrade P = 2 * k) :
    legCount P = 2 * (legCount P / 2) := by
  unfold profGrade at h
  unfold legCount
  omega

lemma onsitePair_grade (x : Site G) : Grade 2 (onsitePair x) := by
  rw [onsitePair_eq]
  simpa using (Grade.ann (x, 1)).mul (Grade.ann (x, 0))

lemma dag_onsitePair_grade (x : Site G) : Grade (-2) (dag (onsitePair x)) := by
  simpa using (onsitePair_grade x).dagger

lemma psiWord_grade {n : ℕ} (e : Fin n → Bool) (y : Fin n → Site G) (σ : Spins n) :
    Grade (∑ k : Fin n, weight (e k)) (psiWord e y σ) := by
  induction n with
  | zero => simpa [psiWord] using Grade.one
  | succ n ih =>
    rw [psiWord, List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    exact (psi_grade (e 0) (y 0) (σ 0)).mul
      (ih (fun k => e k.succ) (fun k => y k.succ) (fun k => σ k.succ))

lemma profMono_grade (sites : Fin M → Site G) (P : Profile M) (σ : Spins (legCount P)) :
    Grade (profGrade P) (profMono sites P σ) := by
  have hc2 : ∀ L : List (Fin M),
      Grade (-(2 * (L.length : ℤ))) ((L.map (fun a => dag (onsitePair (sites a)))).prod) := by
    intro L
    induction L with
    | nil => simpa using Grade.one
    | cons a L ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      convert (dag_onsitePair_grade (sites a)).mul ih using 1
      push_cast; ring
  have ha2 : ∀ L : List (Fin M),
      Grade (2 * (L.length : ℤ)) ((L.map (fun a => onsitePair (sites a))).prod) := by
    intro L
    induction L with
    | nil => simpa using Grade.one
    | cons a L ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      convert (onsitePair_grade (sites a)).mul ih using 1
      push_cast; ring
  have hmid : (∑ k : Fin (legCount P), weight (legPat P k)) =
      ((a1List P).length : ℤ) - ((c1List P).length : ℤ) := by
    change (∑ k : Fin ((c1List P).length + (a1List P).length), weight (legPat P k)) = _
    rw [Fin.sum_univ_add]
    have h1 : (∑ k : Fin (c1List P).length, weight (legPat P (Fin.castAdd (a1List P).length k))) =
        -((c1List P).length : ℤ) := by
      have hconst : ∀ k : Fin (c1List P).length,
          weight (legPat P (Fin.castAdd (a1List P).length k)) = -1 := fun k => by
        simp [legPat, k.isLt, weight]
      simp [hconst]
    have h2 : (∑ k : Fin (a1List P).length, weight (legPat P (Fin.natAdd (c1List P).length k))) =
        ((a1List P).length : ℤ) := by
      have hconst : ∀ k : Fin (a1List P).length,
          weight (legPat P (Fin.natAdd (c1List P).length k)) = 1 := fun k => by
        simp [legPat, weight]
      simp [hconst]
    rw [h1, h2]; ring
  have htot := ((hc2 (c2List P)).mul (psiWord_grade (legPat P) (fun k => sites (legIdx P k)) σ)).mul
    (ha2 (a2List P))
  rw [hmid] at htot
  unfold profMono doubleCre doubleAnn
  convert htot using 1
  unfold profGrade
  ring

lemma psiWord_rotate {S : Frame} {W : Op G} (h : Implements (spin G) S.matrix W)
    {n : ℕ} (e : Fin n → Bool) (y : Fin n → Site G) (σ : Spins n) :
    psiWord e y σ * W = ∑ τ : Spins n, (∏ k, S.entry (σ k) (τ k)) • (W * psiWord e y τ) := by
  induction n with
  | zero =>
    have hu : (univ : Finset (Spins 0)) = {Fin.elim0} := by
      ext τ; simp only [mem_univ, mem_singleton, true_iff]; funext k; exact Fin.elim0 k
    simp [psiWord, hu]
  | succ n ih =>
    have hsucc (i : Spins (n + 1)) :
        psiWord e y i = psi (e 0) (y 0) (i 0) *
          psiWord (fun k => e k.succ) (fun k => y k.succ) (fun k => i k.succ) := by
      simp [psiWord, List.ofFn_succ]
    rw [hsucc, mul_assoc, ih, sum_spins]
    simp only [Finset.mul_sum, mul_smul_comm, ← mul_assoc, psi_cov h (e 0) (y 0) (σ 0),
      Finset.sum_mul, smul_mul_assoc, Finset.smul_sum, smul_smul, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => sum_congr rfl fun τ _ => ?_
    rw [hsucc (Fin.cons s τ), mul_comm (S.entry (σ 0) s)]
    rfl

lemma onsitePair_comm_rotate {S : Frame} {W : Op G} (h : Implements (spin G) S.matrix W)
    (x : Site G) : Commute (onsitePair x) W := by
  have heq : onsitePair x = signedPair (fun _ : Fin 1 => false) (fun _ => deltaOrb x) := by
    simp [signedPair, adj, onsitePair]
  rw [heq]
  exact signed_pair_invariant h _ _

lemma profMono_rotate {S : Frame} {W : Op G} (h : Implements (spin G) S.matrix W)
    (sites : Fin M → Site G) (P : Profile M) (σ : Spins (legCount P)) :
    profMono sites P σ * W =
      ∑ τ : Spins (legCount P), (∏ k, S.entry (σ k) (τ k)) • (W * profMono sites P τ) := by
  have hc2 : ∀ L : List (Fin M),
      Commute ((L.map (fun a => dag (onsitePair (sites a)))).prod) W := by
    intro L
    induction L with
    | nil => exact Commute.one_left W
    | cons a L ih =>
      simp only [List.map_cons, List.prod_cons]
      have h1 : Commute (dag (onsitePair (sites a))) W :=
        dag_rotate h.unitary (onsitePair_comm_rotate h (sites a)).eq
      exact h1.mul_left ih
  have ha2 : ∀ L : List (Fin M),
      Commute ((L.map (fun a => onsitePair (sites a))).prod) W := by
    intro L
    induction L with
    | nil => exact Commute.one_left W
    | cons a L ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (onsitePair_comm_rotate h (sites a)).mul_left ih
  unfold profMono doubleCre doubleAnn
  rw [mul_assoc, (ha2 (a2List P)).eq, ← mul_assoc, mul_assoc _ (psiWord _ _ _),
    psiWord_rotate h]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine sum_congr rfl fun τ _ => ?_
  congr 1
  rw [← mul_assoc ((List.map _ (c2List P)).prod), (hc2 (c2List P)).eq]
  simp only [mul_assoc]

/-! ### Correspondence between active `(P, σ)` and `(U, V) ⊆ siteModes s` -/

lemma c2_nodup (P : Profile M) : (c2List P).Nodup :=
  (List.nodup_finRange M).filter _
lemma c1_nodup (P : Profile M) : (c1List P).Nodup :=
  (List.nodup_finRange M).filter _
lemma a1_nodup (P : Profile M) : (a1List P).Nodup :=
  (List.nodup_finRange M).filter _
lemma a2_nodup (P : Profile M) : (a2List P).Nodup :=
  (List.nodup_finRange M).filter _

lemma mem_c2List {P : Profile M} {a : Fin M} (h : a ∈ c2List P) : P.1 a = 2 := by
  simp only [c2List, List.mem_filter, decide_eq_true_eq] at h; exact h.2

lemma mem_c1List {P : Profile M} {a : Fin M} (h : a ∈ c1List P) : P.1 a = 1 := by
  simp only [c1List, List.mem_filter, decide_eq_true_eq] at h; exact h.2

lemma mem_a1List {P : Profile M} {a : Fin M} (h : a ∈ a1List P) : P.2 a = 1 := by
  simp only [a1List, List.mem_filter, decide_eq_true_eq] at h; exact h.2

lemma mem_a2List {P : Profile M} {a : Fin M} (h : a ∈ a2List P) : P.2 a = 2 := by
  simp only [a2List, List.mem_filter, decide_eq_true_eq] at h; exact h.2

/-- Creation mode list of `(P, σ)` (without duplicates whenever `sites` is injective on active slots). -/
def creModeList (sites : Fin M → Site G) (P : Profile M) (σ : Spins (legCount P)) : List (Mode G) :=
  ((c2List P).flatMap fun a => [(sites a, 0), (sites a, 1)]) ++
  List.ofFn (fun j : Fin (c1List P).length =>
    (sites (c1List P)[j.val], if σ (Fin.castAdd (a1List P).length j) = 0 then (1 : Spin) else 0))

/-- Annihilation mode list of `(P, σ)`. -/
def annModeList (sites : Fin M → Site G) (P : Profile M) (σ : Spins (legCount P)) : List (Mode G) :=
  List.ofFn (fun j : Fin (a1List P).length =>
    (sites (a1List P)[j.val], σ (Fin.natAdd (c1List P).length j))) ++
  ((a2List P).flatMap fun a => [(sites a, 1), (sites a, 0)])

lemma profMono_eq_sign_cre_ann (sites : Fin M → Site G) (P : Profile M) (σ : Spins (legCount P)) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      profMono sites P σ = ε • (creList (creModeList sites P σ) * annList (annModeList sites P σ)) := by
  have hc2 : doubleCre sites P = creList ((c2List P).flatMap fun a => [(sites a, 0), (sites a, 1)]) := by
    unfold doubleCre
    induction c2List P with
    | nil => simp [creList]
    | cons a L ih =>
      rw [List.map_cons, List.prod_cons, List.flatMap_cons, List.cons_append, List.cons_append,
        List.nil_append, creList_cons, creList_cons, dag_onsitePair_eq, ih, mul_assoc]
  have ha2 : doubleAnn sites P = annList ((a2List P).flatMap fun a => [(sites a, 1), (sites a, 0)]) := by
    unfold doubleAnn
    induction a2List P with
    | nil => simp [annList]
    | cons a L ih =>
      rw [List.map_cons, List.prod_cons, List.flatMap_cons, List.cons_append, List.cons_append,
        List.nil_append, annList_cons, annList_cons, onsitePair_eq, ih, mul_assoc]
  have hpsi_split : psiWord (legPat P) (fun k => sites (legIdx P k)) σ =
      (List.ofFn (fun j : Fin (c1List P).length =>
        psi true (sites (c1List P)[j.val]) (σ (Fin.castAdd (a1List P).length j)))).prod *
      (List.ofFn (fun j : Fin (a1List P).length =>
        psi false (sites (a1List P)[j.val]) (σ (Fin.natAdd (c1List P).length j)))).prod := by
    unfold psiWord
    have hof : List.ofFn (fun k : Fin (legCount P) => psi (legPat P k) (sites (legIdx P k)) (σ k)) =
        List.ofFn (fun j : Fin (c1List P).length =>
          psi true (sites (c1List P)[j.val]) (σ (Fin.castAdd (a1List P).length j))) ++
        List.ofFn (fun j : Fin (a1List P).length =>
          psi false (sites (a1List P)[j.val]) (σ (Fin.natAdd (c1List P).length j))) := by
      apply List.ext_getElem
      · simp [legCount]
      · intro i hi1 hi2
        simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
        by_cases hlt : i < (c1List P).length
        · simp only [hlt, ↓reduceDIte, legPat, legIdx, decide_true]
          congr 1
        · simp only [hlt, ↓reduceDIte, legPat, legIdx, decide_false]
          congr 1
          exact congrArg σ (Fin.ext (by
            change i = (c1List P).length + (i - (c1List P).length); omega))
    rw [hof, List.prod_append]
  have hcre_sgn : ∀ {n : ℕ} (y : Fin n → Site G) (s : Fin n → Spin),
      ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
        (List.ofFn (fun j : Fin n => psi true (y j) (s j))).prod =
          ε • creList (List.ofFn (fun j : Fin n => (y j, if s j = 0 then (1 : Spin) else 0))) := by
    intro n y s
    induction n with
    | zero => exact ⟨1, Or.inl rfl, by simp [creList]⟩
    | succ n ih =>
      obtain ⟨ε, hε, heq⟩ := ih (fun j => y j.succ) (fun j => s j.succ)
      rw [List.ofFn_succ, List.prod_cons, heq, List.ofFn_succ, creList_cons]
      by_cases hs0 : s 0 = 0
      · refine ⟨ε, hε, ?_⟩
        simp only [psi, ite_true, hs0, mul_smul_comm]
      · refine ⟨-ε, sign_neg hε, ?_⟩
        simp only [psi, ite_true, hs0, ite_false, op_neg_mul, mul_smul_comm, smul_neg]
        module
  obtain ⟨ε, hε, hcre_eq⟩ := hcre_sgn
    (fun j : Fin (c1List P).length => sites (c1List P)[j.val])
    (fun j : Fin (c1List P).length => σ (Fin.castAdd (a1List P).length j))
  have hann_eq : (List.ofFn (fun j : Fin (a1List P).length =>
      psi false (sites (a1List P)[j.val]) (σ (Fin.natAdd (c1List P).length j)))).prod =
      annList (List.ofFn (fun j : Fin (a1List P).length =>
        (sites (a1List P)[j.val], σ (Fin.natAdd (c1List P).length j)))) := by
    unfold annList
    congr 1
    rw [List.map_ofFn]
    rfl
  refine ⟨ε, hε, ?_⟩
  rw [profMono, hc2, ha2, hpsi_split, hcre_eq, hann_eq, creModeList, annModeList,
    creList_append, annList_append, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
  simp only [mul_assoc]

/-- Canonical site enumeration of a set `s` with `s.card ≤ M`. -/
structure SiteEnum (s : Finset (Site G)) (M : ℕ) where
  sites : Fin M → Site G
  card_le : s.card ≤ M
  mem_of_lt : ∀ a : Fin M, a.val < s.card → sites a ∈ s
  inj_lt : ∀ a b : Fin M, a.val < s.card → b.val < s.card → sites a = sites b → a = b
  surj : ∀ x ∈ s, ∃ a : Fin M, a.val < s.card ∧ sites a = x

lemma exists_siteEnum (o : Site G) (s : Finset (Site G)) (hs : s.card ≤ M) :
    Nonempty (SiteEnum s M) := by
  classical
  let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  refine ⟨⟨fun a => if h : a.val < s.card then (e ⟨a.val, h⟩).val else o, hs, ?_, ?_, ?_⟩⟩
  · intro a ha; simp [ha]
  · intro a b ha hb heq
    simp only [ha, hb, dite_true] at heq
    have hsub : e ⟨a.val, ha⟩ = e ⟨b.val, hb⟩ := Subtype.ext heq
    exact Fin.ext (congrArg (fun x : Fin s.card => x.val) (e.injective hsub))
  · intro x hx
    obtain ⟨k, hk⟩ := e.surjective ⟨x, hx⟩
    exact ⟨⟨k.val, k.isLt.trans_le hs⟩, k.isLt, by simp [k.isLt, hk]⟩

lemma creModeList_nodup {s : Finset (Site G)} (E : SiteEnum s M) {P : Profile M}
    (hAct : Active s.card P) (σ : Spins (legCount P)) :
    (creModeList E.sites P σ).Nodup := by
  have hlt_of_ne0 : ∀ a : Fin M, P.1 a ≠ 0 → a.val < s.card := by
    intro a ha; by_contra hge; exact ha (hAct a (Nat.le_of_not_lt hge)).1
  rw [creModeList, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun a _ => by simp, ?_⟩
    exact (c2_nodup P).imp_of_mem fun {a b} ha hb hne => by
      intro x hx1 hx2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
      have hpa : P.1 a = 2 := mem_c2List ha
      have hpb : P.1 b = 2 := mem_c2List hb
      have hsite : E.sites a = E.sites b := by
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> exact congrArg Prod.fst h
      exact hne (E.inj_lt a b (hlt_of_ne0 a (by rw [hpa]; decide))
        (hlt_of_ne0 b (by rw [hpb]; decide)) hsite)
  · rw [List.nodup_ofFn]
    intro j₁ j₂ heq
    have hsite : E.sites (c1List P)[j₁.val] = E.sites (c1List P)[j₂.val] := congrArg Prod.fst heq
    have hp1 : P.1 (c1List P)[j₁.val] = 1 := mem_c1List (List.getElem_mem j₁.isLt)
    have hp2 : P.1 (c1List P)[j₂.val] = 1 := mem_c1List (List.getElem_mem j₂.isLt)
    have hidx := E.inj_lt _ _ (hlt_of_ne0 _ (by rw [hp1]; decide))
      (hlt_of_ne0 _ (by rw [hp2]; decide)) hsite
    exact Fin.ext ((List.Nodup.getElem_inj_iff (c1_nodup P)).mp hidx)
  · intro x hx1 y hy2 hxy
    subst hxy
    rw [List.mem_flatMap] at hx1
    obtain ⟨a, ha, hxa⟩ := hx1
    rw [List.mem_ofFn] at hy2
    obtain ⟨j, hxj⟩ := hy2
    have hsite : E.sites a = E.sites (c1List P)[j.val] := by
      rw [← hxj] at hxa
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxa
      rcases hxa with h | h <;> exact (congrArg Prod.fst h).symm
    have hpa : P.1 a = 2 := mem_c2List ha
    have hpb : P.1 (c1List P)[j.val] = 1 := mem_c1List (List.getElem_mem j.isLt)
    have hab := E.inj_lt _ _ (hlt_of_ne0 _ (by rw [hpa]; decide))
      (hlt_of_ne0 _ (by rw [hpb]; decide)) hsite
    rw [hab] at hpa
    exact absurd (hpa.symm.trans hpb) (by decide)

lemma annModeList_nodup {s : Finset (Site G)} (E : SiteEnum s M) {P : Profile M}
    (hAct : Active s.card P) (σ : Spins (legCount P)) :
    (annModeList E.sites P σ).Nodup := by
  have hlt_of_ne0 : ∀ a : Fin M, P.2 a ≠ 0 → a.val < s.card := by
    intro a ha; by_contra hge; exact ha (hAct a (Nat.le_of_not_lt hge)).2
  rw [annModeList, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_ofFn]
    intro j₁ j₂ heq
    have hsite : E.sites (a1List P)[j₁.val] = E.sites (a1List P)[j₂.val] := congrArg Prod.fst heq
    have hp1 : P.2 (a1List P)[j₁.val] = 1 := mem_a1List (List.getElem_mem j₁.isLt)
    have hp2 : P.2 (a1List P)[j₂.val] = 1 := mem_a1List (List.getElem_mem j₂.isLt)
    have hidx := E.inj_lt _ _ (hlt_of_ne0 _ (by rw [hp1]; decide))
      (hlt_of_ne0 _ (by rw [hp2]; decide)) hsite
    exact Fin.ext ((List.Nodup.getElem_inj_iff (a1_nodup P)).mp hidx)
  · rw [List.nodup_flatMap]
    refine ⟨fun a _ => by simp, ?_⟩
    exact (a2_nodup P).imp_of_mem fun {a b} ha hb hne => by
      intro x hx1 hx2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
      have hpa : P.2 a = 2 := mem_a2List ha
      have hpb : P.2 b = 2 := mem_a2List hb
      have hsite : E.sites a = E.sites b := by
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> exact congrArg Prod.fst h
      exact hne (E.inj_lt a b (hlt_of_ne0 a (by rw [hpa]; decide))
        (hlt_of_ne0 b (by rw [hpb]; decide)) hsite)
  · intro x hx1 y hy2 hxy
    subst hxy
    rw [List.mem_ofFn] at hx1
    obtain ⟨j, hxj⟩ := hx1
    rw [List.mem_flatMap] at hy2
    obtain ⟨a, ha, hxa⟩ := hy2
    have hsite : E.sites a = E.sites (a1List P)[j.val] := by
      rw [← hxj] at hxa
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxa
      rcases hxa with h | h <;> exact (congrArg Prod.fst h).symm
    have hpa : P.2 a = 2 := mem_a2List ha
    have hpb : P.2 (a1List P)[j.val] = 1 := mem_a1List (List.getElem_mem j.isLt)
    have hab := E.inj_lt _ _ (hlt_of_ne0 _ (by rw [hpa]; decide))
      (hlt_of_ne0 _ (by rw [hpb]; decide)) hsite
    rw [hab] at hpa
    exact absurd (hpa.symm.trans hpb) (by decide)

def creSet {s : Finset (Site G)} (E : SiteEnum s M) (P : Profile M) (σ : Spins (legCount P)) :
    Finset (Mode G) := (creModeList E.sites P σ).toFinset

def annSet {s : Finset (Site G)} (E : SiteEnum s M) (P : Profile M) (σ : Spins (legCount P)) :
    Finset (Mode G) := (annModeList E.sites P σ).toFinset

lemma creSet_subset {s : Finset (Site G)} (E : SiteEnum s M) {P : Profile M}
    (hAct : Active s.card P) (σ : Spins (legCount P)) :
    creSet E P σ ⊆ siteModes s := by
  have hlt_of_ne0 : ∀ a : Fin M, P.1 a ≠ 0 → a.val < s.card := by
    intro a ha; by_contra hge; exact ha (hAct a (Nat.le_of_not_lt hge)).1
  intro m hm
  rw [creSet, List.mem_toFinset, creModeList, List.mem_append] at hm
  rw [siteModes, mem_product]
  refine ⟨?_, mem_univ _⟩
  rcases hm with h1 | h2
  · rw [List.mem_flatMap] at h1
    obtain ⟨a, ha, hma⟩ := h1
    have hpa : P.1 a = 2 := mem_c2List ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hma
    rcases hma with rfl | rfl <;> exact E.mem_of_lt a (hlt_of_ne0 a (by rw [hpa]; decide))
  · rw [List.mem_ofFn] at h2
    obtain ⟨j, rfl⟩ := h2
    have hp : P.1 (c1List P)[j.val] = 1 := mem_c1List (List.getElem_mem j.isLt)
    exact E.mem_of_lt _ (hlt_of_ne0 _ (by rw [hp]; decide))

lemma annSet_subset {s : Finset (Site G)} (E : SiteEnum s M) {P : Profile M}
    (hAct : Active s.card P) (σ : Spins (legCount P)) :
    annSet E P σ ⊆ siteModes s := by
  have hlt_of_ne0 : ∀ a : Fin M, P.2 a ≠ 0 → a.val < s.card := by
    intro a ha; by_contra hge; exact ha (hAct a (Nat.le_of_not_lt hge)).2
  intro m hm
  rw [annSet, List.mem_toFinset, annModeList, List.mem_append] at hm
  rw [siteModes, mem_product]
  refine ⟨?_, mem_univ _⟩
  rcases hm with h1 | h2
  · rw [List.mem_ofFn] at h1
    obtain ⟨j, rfl⟩ := h1
    have hp : P.2 (a1List P)[j.val] = 1 := mem_a1List (List.getElem_mem j.isLt)
    exact E.mem_of_lt _ (hlt_of_ne0 _ (by rw [hp]; decide))
  · rw [List.mem_flatMap] at h2
    obtain ⟨a, ha, hma⟩ := h2
    have hpa : P.2 a = 2 := mem_a2List ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hma
    rcases hma with rfl | rfl <;> exact E.mem_of_lt a (hlt_of_ne0 a (by rw [hpa]; decide))

lemma profMono_eq_sign_normOp {s : Finset (Site G)} (E : SiteEnum s M) {P : Profile M}
    (hAct : Active s.card P) (σ : Spins (legCount P)) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      profMono E.sites P σ = ε • normOp (creSet E P σ) (annSet E P σ) := by
  obtain ⟨ε₀, hε₀, h0⟩ := profMono_eq_sign_cre_ann E.sites P σ
  have hpU : (creModeList E.sites P σ).Perm (creSet E P σ).toList :=
    (List.perm_ext_iff_of_nodup (creModeList_nodup E hAct σ) (nodup_toList _)).mpr fun x => by
      simp [creSet]
  have hpV : (annModeList E.sites P σ).Perm (annSet E P σ).toList.reverse :=
    (List.perm_ext_iff_of_nodup (annModeList_nodup E hAct σ)
      (List.nodup_reverse.mpr (nodup_toList _))).mpr fun x => by simp [annSet]
  obtain ⟨ε₁, hε₁, h1⟩ := creList_perm hpU
  obtain ⟨ε₂, hε₂, h2⟩ := annList_perm hpV
  refine ⟨ε₀ * (ε₁ * ε₂), sign_mul hε₀ (sign_mul hε₁ hε₂), ?_⟩
  rw [h0, h1, h2, normOp, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
  congr 1; ring

/-- Recover `(P, σ)` from any pair of subsets `(U, V)` of `siteModes s`. -/
def slotCount (U : Finset (Mode G)) (x : Site G) : Fin 3 :=
  if (x, 0) ∈ U then (if (x, 1) ∈ U then 2 else 1) else (if (x, 1) ∈ U then 1 else 0)

def profileOfSets {s : Finset (Site G)} (E : SiteEnum s M) (U V : Finset (Mode G)) : Profile M :=
  (fun a => if a.val < s.card then slotCount U (E.sites a) else 0,
   fun a => if a.val < s.card then slotCount V (E.sites a) else 0)

def spinsOfSets {s : Finset (Site G)} (E : SiteEnum s M) (U V : Finset (Mode G)) :
    Spins (legCount (profileOfSets E U V)) :=
  fun k =>
    if h : k.val < (c1List (profileOfSets E U V)).length then
      if (E.sites (c1List (profileOfSets E U V))[k.val], (1 : Spin)) ∈ U then 0 else 1
    else
      let j := k.val - (c1List (profileOfSets E U V)).length
      have hj : j < (a1List (profileOfSets E U V)).length := by
        have := k.isLt; unfold legCount at this; omega
      if (E.sites (a1List (profileOfSets E U V))[j], (0 : Spin)) ∈ V then 0 else 1

lemma profileOfSets_active {s : Finset (Site G)} (E : SiteEnum s M) (U V : Finset (Mode G)) :
    Active s.card (profileOfSets E U V) := by
  intro a ha
  have hlt : ¬ a.val < s.card := Nat.not_lt.mpr ha
  simp [profileOfSets, hlt]

lemma mem_creSet_iff {s : Finset (Site G)} (E : SiteEnum s M) {P : Profile M}
    (hAct : Active s.card P) (σ : Spins (legCount P)) (a : Fin M) (ha : a.val < s.card) (t : Spin) :
    (E.sites a, t) ∈ creSet E P σ ↔
      P.1 a = 2 ∨ ∃ (j : Fin (c1List P).length), (c1List P)[j.val] = a ∧
        t = (if σ (Fin.castAdd (a1List P).length j) = 0 then (1 : Spin) else 0) := by
  have hlt_of_ne0 : ∀ b : Fin M, P.1 b ≠ 0 → b.val < s.card := by
    intro b hb; by_contra hge; exact hb (hAct b (Nat.le_of_not_lt hge)).1
  rw [creSet, List.mem_toFinset, creModeList, List.mem_append, List.mem_flatMap, List.mem_ofFn]
  constructor
  · rintro (⟨b, hb, hmb⟩ | ⟨j, hmj⟩)
    · have hpb : P.1 b = 2 := by simpa [c2List] using hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmb
      have hsite : E.sites a = E.sites b := by
        rcases hmb with h | h <;> exact congrArg Prod.fst h
      have hab := E.inj_lt a b ha (hlt_of_ne0 b (by rw [hpb]; decide)) hsite
      left; rw [hab, hpb]
    · have hpb : P.1 (c1List P)[j.val] = 1 := mem_c1List (List.getElem_mem j.isLt)
      have hab := E.inj_lt _ a (hlt_of_ne0 _ (by rw [hpb]; decide)) ha (congrArg Prod.fst hmj)
      right; exact ⟨j, hab, (congrArg Prod.snd hmj).symm⟩
  · rintro (hp2 | ⟨j, hj, ht⟩)
    · left
      refine ⟨a, by simp [c2List, hp2], ?_⟩
      fin_cases t <;> simp
    · right
      exact ⟨j, Prod.ext (congrArg E.sites hj) ht.symm⟩

lemma mem_annSet_iff {s : Finset (Site G)} (E : SiteEnum s M) {P : Profile M}
    (hAct : Active s.card P) (σ : Spins (legCount P)) (a : Fin M) (ha : a.val < s.card) (t : Spin) :
    (E.sites a, t) ∈ annSet E P σ ↔
      P.2 a = 2 ∨ ∃ (j : Fin (a1List P).length), (a1List P)[j.val] = a ∧
        t = σ (Fin.natAdd (c1List P).length j) := by
  have hlt_of_ne0 : ∀ b : Fin M, P.2 b ≠ 0 → b.val < s.card := by
    intro b hb; by_contra hge; exact hb (hAct b (Nat.le_of_not_lt hge)).2
  rw [annSet, List.mem_toFinset, annModeList, List.mem_append, List.mem_ofFn, List.mem_flatMap]
  constructor
  · rintro (⟨j, hmj⟩ | ⟨b, hb, hmb⟩)
    · have hpb : P.2 (a1List P)[j.val] = 1 := mem_a1List (List.getElem_mem j.isLt)
      have hab := E.inj_lt _ a (hlt_of_ne0 _ (by rw [hpb]; decide)) ha (congrArg Prod.fst hmj)
      right; exact ⟨j, hab, (congrArg Prod.snd hmj).symm⟩
    · have hpb : P.2 b = 2 := mem_a2List hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmb
      have hsite : E.sites a = E.sites b := by
        rcases hmb with h | h <;> exact congrArg Prod.fst h
      have hab := E.inj_lt a b ha (hlt_of_ne0 b (by rw [hpb]; decide)) hsite
      left; rw [hab, hpb]
  · rintro (hp2 | ⟨j, hj, ht⟩)
    · right
      refine ⟨a, by simp [a2List, hp2], ?_⟩
      fin_cases t <;> simp
    · left
      exact ⟨j, Prod.ext (congrArg E.sites hj) ht.symm⟩

lemma spin_cases (t : Spin) : t = 0 ∨ t = 1 := by
  fin_cases t <;> simp

lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

lemma spinsOfSets_castAdd {s : Finset (Site G)} (E : SiteEnum s M) (U V : Finset (Mode G))
    (j : Fin (c1List (profileOfSets E U V)).length) :
    spinsOfSets E U V (Fin.castAdd (a1List (profileOfSets E U V)).length j) =
      if (E.sites (c1List (profileOfSets E U V))[j.val], (1 : Spin)) ∈ U then 0 else 1 := by
  simp [spinsOfSets, j.isLt]

lemma spinsOfSets_natAdd {s : Finset (Site G)} (E : SiteEnum s M) (U V : Finset (Mode G))
    (j : Fin (a1List (profileOfSets E U V)).length) :
    spinsOfSets E U V (Fin.natAdd (c1List (profileOfSets E U V)).length j) =
      if (E.sites (a1List (profileOfSets E U V))[j.val], (0 : Spin)) ∈ V then 0 else 1 := by
  unfold spinsOfSets
  have h : ¬ ((c1List (profileOfSets E U V)).length + j.val < (c1List (profileOfSets E U V)).length) := by
    omega
  simp [h]

lemma sets_roundtrip {s : Finset (Site G)} (E : SiteEnum s M) {U V : Finset (Mode G)}
    (hU : U ⊆ siteModes s) (hV : V ⊆ siteModes s) :
    creSet E (profileOfSets E U V) (spinsOfSets E U V) = U ∧
    annSet E (profileOfSets E U V) (spinsOfSets E U V) = V := by
  let P := profileOfSets E U V
  let σ := spinsOfSets E U V
  have hAct : Active s.card P := profileOfSets_active E U V
  constructor
  · ext ⟨x, t⟩
    by_cases hxs : x ∈ s
    · obtain ⟨a, ha, rfl⟩ := E.surj x hxs
      change (E.sites a, t) ∈ creSet E P σ ↔ (E.sites a, t) ∈ U
      rw [mem_creSet_iff E hAct σ a ha t]
      have hPa : P.1 a = slotCount U (E.sites a) := by simp [P, profileOfSets, ha]
      by_cases h0 : (E.sites a, (0 : Spin)) ∈ U <;> by_cases h1 : (E.sites a, (1 : Spin)) ∈ U
      · have hp2 : P.1 a = 2 := by rw [hPa]; simp [slotCount, h0, h1]
        rcases spin_cases t with rfl | rfl <;> simp [hp2, h0, h1]
      · have hp1 : P.1 a = 1 := by rw [hPa]; simp [slotCount, h0, h1]
        have ha_mem : a ∈ c1List P := by simp [c1List, hp1]
        obtain ⟨j, hjlt, hj'⟩ := List.mem_iff_getElem.mp ha_mem
        have hσj : σ (Fin.castAdd (a1List P).length ⟨j, hjlt⟩) = 1 :=
          (spinsOfSets_castAdd E U V ⟨j, hjlt⟩).trans (by dsimp only; rw [hj', ite_eq_right h1])
        rcases spin_cases t with rfl | rfl
        · simp only [h0, iff_true]; right; exact ⟨⟨j, hjlt⟩, hj', by rw [hσj]; rfl⟩
        · simp only [h1, iff_false, not_or]
          refine ⟨by rw [hp1]; decide, fun ⟨j', hj'', ht⟩ => ?_⟩
          have hjj : j' = ⟨j, hjlt⟩ := Fin.ext ((List.Nodup.getElem_inj_iff (c1_nodup P)).mp (hj''.trans hj'.symm))
          rw [hjj, hσj] at ht; exact absurd ht (by decide)
      · have hp1 : P.1 a = 1 := by rw [hPa]; simp [slotCount, h0, h1]
        have ha_mem : a ∈ c1List P := by simp [c1List, hp1]
        obtain ⟨j, hjlt, hj'⟩ := List.mem_iff_getElem.mp ha_mem
        have hσj : σ (Fin.castAdd (a1List P).length ⟨j, hjlt⟩) = 0 :=
          (spinsOfSets_castAdd E U V ⟨j, hjlt⟩).trans (by dsimp only; rw [hj', ite_eq_left h1])
        rcases spin_cases t with rfl | rfl
        · simp only [h0, iff_false, not_or]
          refine ⟨by rw [hp1]; decide, fun ⟨j', hj'', ht⟩ => ?_⟩
          have hjj : j' = ⟨j, hjlt⟩ := Fin.ext ((List.Nodup.getElem_inj_iff (c1_nodup P)).mp (hj''.trans hj'.symm))
          rw [hjj, hσj] at ht; exact absurd ht (by decide)
        · simp only [h1, iff_true]; right; exact ⟨⟨j, hjlt⟩, hj', by rw [hσj]; rfl⟩
      · have hp0 : P.1 a = 0 := by rw [hPa]; simp [slotCount, h0, h1]
        have hmem_false : ∀ j : Fin (c1List P).length, (c1List P)[j.val] ≠ a := by
          intro j hj
          have hp1 : P.1 (c1List P)[j.val] = 1 := mem_c1List (List.getElem_mem j.isLt)
          rw [hj, hp0] at hp1; exact absurd hp1 (by decide)
        rcases spin_cases t with rfl | rfl <;> simp [hp0, h0, h1, hmem_false]
    · have hnotU : (x, t) ∉ U := fun h => hxs (mem_product.mp (hU h)).1
      have hnotC : (x, t) ∉ creSet E P σ := fun h => hxs (mem_product.mp (creSet_subset E hAct σ h)).1
      exact iff_of_false hnotC hnotU
  · ext ⟨x, t⟩
    by_cases hxs : x ∈ s
    · obtain ⟨a, ha, rfl⟩ := E.surj x hxs
      change (E.sites a, t) ∈ annSet E P σ ↔ (E.sites a, t) ∈ V
      rw [mem_annSet_iff E hAct σ a ha t]
      have hPa : P.2 a = slotCount V (E.sites a) := by simp [P, profileOfSets, ha]
      by_cases h0 : (E.sites a, (0 : Spin)) ∈ V <;> by_cases h1 : (E.sites a, (1 : Spin)) ∈ V
      · have hp2 : P.2 a = 2 := by rw [hPa]; simp [slotCount, h0, h1]
        rcases spin_cases t with rfl | rfl <;> simp [hp2, h0, h1]
      · have hp1 : P.2 a = 1 := by rw [hPa]; simp [slotCount, h0, h1]
        have ha_mem : a ∈ a1List P := by simp [a1List, hp1]
        obtain ⟨j, hjlt, hj'⟩ := List.mem_iff_getElem.mp ha_mem
        have hσj : σ (Fin.natAdd (c1List P).length ⟨j, hjlt⟩) = 0 :=
          (spinsOfSets_natAdd E U V ⟨j, hjlt⟩).trans (by dsimp only; rw [hj', ite_eq_left h0])
        rcases spin_cases t with rfl | rfl
        · simp only [h0, iff_true]; right; exact ⟨⟨j, hjlt⟩, hj', hσj.symm⟩
        · simp only [h1, iff_false, not_or]
          refine ⟨by rw [hp1]; decide, fun ⟨j', hj'', ht⟩ => ?_⟩
          have hjj : j' = ⟨j, hjlt⟩ := Fin.ext ((List.Nodup.getElem_inj_iff (a1_nodup P)).mp (hj''.trans hj'.symm))
          rw [hjj, hσj] at ht; exact absurd ht (by decide)
      · have hp1 : P.2 a = 1 := by rw [hPa]; simp [slotCount, h0, h1]
        have ha_mem : a ∈ a1List P := by simp [a1List, hp1]
        obtain ⟨j, hjlt, hj'⟩ := List.mem_iff_getElem.mp ha_mem
        have hσj : σ (Fin.natAdd (c1List P).length ⟨j, hjlt⟩) = 1 :=
          (spinsOfSets_natAdd E U V ⟨j, hjlt⟩).trans (by dsimp only; rw [hj', ite_eq_right h0])
        rcases spin_cases t with rfl | rfl
        · simp only [h0, iff_false, not_or]
          refine ⟨by rw [hp1]; decide, fun ⟨j', hj'', ht⟩ => ?_⟩
          have hjj : j' = ⟨j, hjlt⟩ := Fin.ext ((List.Nodup.getElem_inj_iff (a1_nodup P)).mp (hj''.trans hj'.symm))
          rw [hjj, hσj] at ht; exact absurd ht (by decide)
        · simp only [h1, iff_true]; right; exact ⟨⟨j, hjlt⟩, hj', hσj.symm⟩
      · have hp0 : P.2 a = 0 := by rw [hPa]; simp [slotCount, h0, h1]
        have hmem_false : ∀ j : Fin (a1List P).length, (a1List P)[j.val] ≠ a := by
          intro j hj
          have hp1 : P.2 (a1List P)[j.val] = 1 := mem_a1List (List.getElem_mem j.isLt)
          rw [hj, hp0] at hp1; exact absurd hp1 (by decide)
        rcases spin_cases t with rfl | rfl <;> simp [hp0, h0, h1, hmem_false]
    · have hnotV : (x, t) ∉ V := fun h => hxs (mem_product.mp (hV h)).1
      have hnotA : (x, t) ∉ annSet E P σ := fun h => hxs (mem_product.mp (annSet_subset E hAct σ h)).1
      exact iff_of_false hnotA hnotV

lemma profile_roundtrip {s : Finset (Site G)} (E : SiteEnum s M) {P : Profile M}
    (hAct : Active s.card P) (σ : Spins (legCount P)) :
    profileOfSets E (creSet E P σ) (annSet E P σ) = P := by
  ext a : 2
  · by_cases ha : a.val < s.card
    · simp only [profileOfSets, ha, ite_true, slotCount]
      rcases fin3_cases (P.1 a) with h | h | h
      · have hne : ∀ j : Fin (c1List P).length, (c1List P)[j.val] ≠ a := fun j hj => by
          have hp1 : P.1 (c1List P)[j.val] = 1 := mem_c1List (List.getElem_mem j.isLt)
          rw [hj, h] at hp1; exact absurd hp1 (by decide)
        have h0 : (E.sites a, (0 : Spin)) ∉ creSet E P σ := by
          rw [mem_creSet_iff E hAct σ a ha]; simp [h, hne]
        have h1 : (E.sites a, (1 : Spin)) ∉ creSet E P σ := by
          rw [mem_creSet_iff E hAct σ a ha]; simp [h, hne]
        rw [ite_eq_right h0, ite_eq_right h1, h]
      · have ha_mem : a ∈ c1List P := by simp [c1List, h]
        obtain ⟨j, hjlt, hj'⟩ := List.mem_iff_getElem.mp ha_mem
        have huniq : ∀ j' : Fin (c1List P).length, (c1List P)[j'.val] = a → j' = ⟨j, hjlt⟩ :=
          fun j' hj'' => Fin.ext ((List.Nodup.getElem_inj_iff (c1_nodup P)).mp (hj''.trans hj'.symm))
        rcases spin_cases (σ (Fin.castAdd (a1List P).length ⟨j, hjlt⟩)) with hs | hs
        · have h0 : (E.sites a, (0 : Spin)) ∉ creSet E P σ := by
            rw [mem_creSet_iff E hAct σ a ha]
            rintro (hp2 | ⟨j', hj'', ht⟩)
            · exact (by decide : (1 : Fin 3) ≠ 2) (h.symm.trans hp2)
            · rw [huniq j' hj'', hs] at ht; exact absurd ht (by decide)
          have h1 : (E.sites a, (1 : Spin)) ∈ creSet E P σ := by
            rw [mem_creSet_iff E hAct σ a ha]
            exact Or.inr ⟨⟨j, hjlt⟩, hj', by rw [hs]; rfl⟩
          rw [ite_eq_right h0, ite_eq_left h1, h]
        · have h0 : (E.sites a, (0 : Spin)) ∈ creSet E P σ := by
            rw [mem_creSet_iff E hAct σ a ha]
            exact Or.inr ⟨⟨j, hjlt⟩, hj', by rw [hs]; rfl⟩
          have h1 : (E.sites a, (1 : Spin)) ∉ creSet E P σ := by
            rw [mem_creSet_iff E hAct σ a ha]
            rintro (hp2 | ⟨j', hj'', ht⟩)
            · exact (by decide : (1 : Fin 3) ≠ 2) (h.symm.trans hp2)
            · rw [huniq j' hj'', hs] at ht; exact absurd ht (by decide)
          rw [ite_eq_left h0, ite_eq_right h1, h]
      · have h0 : (E.sites a, (0 : Spin)) ∈ creSet E P σ := by
          rw [mem_creSet_iff E hAct σ a ha]; exact Or.inl h
        have h1 : (E.sites a, (1 : Spin)) ∈ creSet E P σ := by
          rw [mem_creSet_iff E hAct σ a ha]; exact Or.inl h
        rw [ite_eq_left h0, ite_eq_left h1, h]
    · simp only [profileOfSets, ha, ite_false]
      exact (hAct a (Nat.le_of_not_lt ha)).1.symm
  · by_cases ha : a.val < s.card
    · simp only [profileOfSets, ha, ite_true, slotCount]
      rcases fin3_cases (P.2 a) with h | h | h
      · have hne : ∀ j : Fin (a1List P).length, (a1List P)[j.val] ≠ a := fun j hj => by
          have hp1 : P.2 (a1List P)[j.val] = 1 := mem_a1List (List.getElem_mem j.isLt)
          rw [hj, h] at hp1; exact absurd hp1 (by decide)
        have h0 : (E.sites a, (0 : Spin)) ∉ annSet E P σ := by
          rw [mem_annSet_iff E hAct σ a ha]; simp [h, hne]
        have h1 : (E.sites a, (1 : Spin)) ∉ annSet E P σ := by
          rw [mem_annSet_iff E hAct σ a ha]; simp [h, hne]
        rw [ite_eq_right h0, ite_eq_right h1, h]
      · have ha_mem : a ∈ a1List P := by simp [a1List, h]
        obtain ⟨j, hjlt, hj'⟩ := List.mem_iff_getElem.mp ha_mem
        have huniq : ∀ j' : Fin (a1List P).length, (a1List P)[j'.val] = a → j' = ⟨j, hjlt⟩ :=
          fun j' hj'' => Fin.ext ((List.Nodup.getElem_inj_iff (a1_nodup P)).mp (hj''.trans hj'.symm))
        rcases spin_cases (σ (Fin.natAdd (c1List P).length ⟨j, hjlt⟩)) with hs | hs
        · have h0 : (E.sites a, (0 : Spin)) ∈ annSet E P σ := by
            rw [mem_annSet_iff E hAct σ a ha]
            exact Or.inr ⟨⟨j, hjlt⟩, hj', hs.symm⟩
          have h1 : (E.sites a, (1 : Spin)) ∉ annSet E P σ := by
            rw [mem_annSet_iff E hAct σ a ha]
            rintro (hp2 | ⟨j', hj'', ht⟩)
            · exact (by decide : (1 : Fin 3) ≠ 2) (h.symm.trans hp2)
            · rw [huniq j' hj'', hs] at ht; exact absurd ht (by decide)
          rw [ite_eq_left h0, ite_eq_right h1, h]
        · have h0 : (E.sites a, (0 : Spin)) ∉ annSet E P σ := by
            rw [mem_annSet_iff E hAct σ a ha]
            rintro (hp2 | ⟨j', hj'', ht⟩)
            · exact (by decide : (1 : Fin 3) ≠ 2) (h.symm.trans hp2)
            · rw [huniq j' hj'', hs] at ht; exact absurd ht (by decide)
          have h1 : (E.sites a, (1 : Spin)) ∈ annSet E P σ := by
            rw [mem_annSet_iff E hAct σ a ha]
            exact Or.inr ⟨⟨j, hjlt⟩, hj', hs.symm⟩
          rw [ite_eq_right h0, ite_eq_left h1, h]
      · have h0 : (E.sites a, (0 : Spin)) ∈ annSet E P σ := by
          rw [mem_annSet_iff E hAct σ a ha]; exact Or.inl h
        have h1 : (E.sites a, (1 : Spin)) ∈ annSet E P σ := by
          rw [mem_annSet_iff E hAct σ a ha]; exact Or.inl h
        rw [ite_eq_left h0, ite_eq_left h1, h]
    · simp only [profileOfSets, ha, ite_false]
      exact (hAct a (Nat.le_of_not_lt ha)).2.symm

lemma sets_eq_imp_profile_spins_eq {s : Finset (Site G)} (E : SiteEnum s M)
    {P₁ P₂ : Profile M} (h1 : Active s.card P₁) (h2 : Active s.card P₂)
    {σ₁ : Spins (legCount P₁)} {σ₂ : Spins (legCount P₂)}
    (hcre : creSet E P₁ σ₁ = creSet E P₂ σ₂) (hann : annSet E P₁ σ₁ = annSet E P₂ σ₂) :
    (⟨P₁, σ₁⟩ : Σ P : Profile M, Spins (legCount P)) = ⟨P₂, σ₂⟩ := by
  have hP : P₁ = P₂ := by
    rw [← profile_roundtrip E h1 σ₁, ← profile_roundtrip E h2 σ₂, hcre, hann]
  subst hP
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext k
  have hlt_of_c1 : ∀ j : Fin (c1List P₁).length, ((c1List P₁)[j.val]).val < s.card := by
    intro j; by_contra hge
    have hp : P₁.1 (c1List P₁)[j.val] = 1 := mem_c1List (List.getElem_mem j.isLt)
    exact (by decide : (1 : Fin 3) ≠ 0) (hp.symm.trans (h1 _ (Nat.le_of_not_lt hge)).1)
  have hlt_of_a1 : ∀ j : Fin (a1List P₁).length, ((a1List P₁)[j.val]).val < s.card := by
    intro j; by_contra hge
    have hp : P₁.2 (a1List P₁)[j.val] = 1 := mem_a1List (List.getElem_mem j.isLt)
    exact (by decide : (1 : Fin 3) ≠ 0) (hp.symm.trans (h1 _ (Nat.le_of_not_lt hge)).2)
  by_cases hk : k.val < (c1List P₁).length
  · let j : Fin (c1List P₁).length := ⟨k.val, hk⟩
    have hkj : k = Fin.castAdd (a1List P₁).length j := Fin.ext rfl
    rw [hkj]
    let a := (c1List P₁)[j.val]
    have ha : a.val < s.card := hlt_of_c1 j
    have hp1 : P₁.1 a = 1 := mem_c1List (List.getElem_mem j.isLt)
    have hmem : (E.sites a, if σ₁ (Fin.castAdd (a1List P₁).length j) = 0 then (1 : Spin) else 0) ∈
        creSet E P₁ σ₂ := by
      rw [← hcre, mem_creSet_iff E h1 σ₁ a ha]
      exact Or.inr ⟨j, rfl, rfl⟩
    rw [mem_creSet_iff E h1 σ₂ a ha] at hmem
    rcases hmem with hp2 | ⟨j', hj', ht⟩
    · exact absurd (hp1.symm.trans hp2) (by decide)
    · have hjj : j' = j := Fin.ext ((List.Nodup.getElem_inj_iff (c1_nodup P₁)).mp hj')
      rw [hjj] at ht
      rcases spin_cases (σ₁ (Fin.castAdd (a1List P₁).length j)) with s1 | s1 <;>
        rcases spin_cases (σ₂ (Fin.castAdd (a1List P₁).length j)) with s2 | s2 <;> simp_all
  · let j : Fin (a1List P₁).length := ⟨k.val - (c1List P₁).length, by
      have hklt : k.val < (c1List P₁).length + (a1List P₁).length := k.isLt
      omega⟩
    have hkj : k = Fin.natAdd (c1List P₁).length j := Fin.ext (by simp [j]; omega)
    rw [hkj]
    let a := (a1List P₁)[j.val]
    have ha : a.val < s.card := hlt_of_a1 j
    have hp1 : P₁.2 a = 1 := mem_a1List (List.getElem_mem j.isLt)
    have hmem : (E.sites a, σ₁ (Fin.natAdd (c1List P₁).length j)) ∈ annSet E P₁ σ₂ := by
      rw [← hann, mem_annSet_iff E h1 σ₁ a ha]
      exact Or.inr ⟨j, rfl, rfl⟩
    rw [mem_annSet_iff E h1 σ₂ a ha] at hmem
    rcases hmem with hp2 | ⟨j', hj', ht⟩
    · exact absurd (hp1.symm.trans hp2) (by decide)
    · have hjj : j' = j := Fin.ext ((List.Nodup.getElem_inj_iff (a1_nodup P₁)).mp hj')
      rw [hjj] at ht
      exact ht

lemma profMono_linear_indep {s : Finset (Site G)} (E : SiteEnum s M)
    {c : (P : Profile M) → Spins (legCount P) → ℂ}
    (hAct0 : ∀ P σ, ¬ Active s.card P → c P σ = 0)
    (h0 : (∑ P : Profile M, ∑ σ : Spins (legCount P), c P σ • profMono E.sites P σ) = 0)
    (P : Profile M) (σ : Spins (legCount P)) : c P σ = 0 := by
  classical
  by_cases hAct : Active s.card P
  · have hsign (Q : Profile M) (τ : Spins (legCount Q)) :
        ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
          (Active s.card Q → profMono E.sites Q τ = ε • normOp (creSet E Q τ) (annSet E Q τ)) := by
      by_cases hQ : Active s.card Q
      · obtain ⟨ε, hε, heq⟩ := profMono_eq_sign_normOp E hQ τ
        exact ⟨ε, hε, fun _ => heq⟩
      · exact ⟨1, Or.inl rfl, fun h => absurd h hQ⟩
    choose ε hε hεeq using hsign
    let b : Finset (Mode G) → Finset (Mode G) → ℂ := fun U V =>
      c (profileOfSets E U V) (spinsOfSets E U V) * ε (profileOfSets E U V) (spinsOfSets E U V)
    have hsum_eq :
        (∑ U ∈ (siteModes s).powerset, ∑ V ∈ (siteModes s).powerset, b U V • normOp U V) =
        ∑ P' : Profile M, ∑ σ' : Spins (legCount P'), c P' σ' • profMono E.sites P' σ' := by
      -- Re-index via the sigma bijection between active (Q, τ) and powerset × powerset
      have hL : (∑ U ∈ (siteModes s).powerset, ∑ V ∈ (siteModes s).powerset, b U V • normOp U V) =
          ∑ uv ∈ (siteModes s).powerset ×ˢ (siteModes s).powerset, b uv.1 uv.2 • normOp uv.1 uv.2 :=
        (sum_product (siteModes s).powerset (siteModes s).powerset
          (fun uv : Finset (Mode G) × Finset (Mode G) => b uv.1 uv.2 • normOp uv.1 uv.2)).symm
      have hR : (∑ P' : Profile M, ∑ σ' : Spins (legCount P'), c P' σ' • profMono E.sites P' σ') =
          ∑ x ∈ (univ : Finset (Σ Q : Profile M, Spins (legCount Q))).filter (fun x => Active s.card x.1),
            c x.1 x.2 • profMono E.sites x.1 x.2 := by
        rw [← Fintype.sum_sigma (fun x : Σ Q : Profile M, Spins (legCount Q) =>
          c x.1 x.2 • profMono E.sites x.1 x.2)]
        symm
        refine sum_subset (filter_subset _ _) fun x _ hx => ?_
        simp only [mem_filter, mem_univ, true_and] at hx
        rw [hAct0 x.1 x.2 hx, zero_smul]
      rw [hL, hR]
      symm
      refine sum_bij (fun x _ => (creSet E x.1 x.2, annSet E x.1 x.2)) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx
        exact mem_product.mpr ⟨mem_powerset.mpr (creSet_subset E hx x.2),
          mem_powerset.mpr (annSet_subset E hx x.2)⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [mem_filter, mem_univ, true_and] at hx₁ hx₂
        exact sets_eq_imp_profile_spins_eq E hx₁ hx₂ (congrArg Prod.fst heq) (congrArg Prod.snd heq)
      · intro uv huv
        obtain ⟨hU, hV⟩ := mem_product.mp huv
        refine ⟨⟨profileOfSets E uv.1 uv.2, spinsOfSets E uv.1 uv.2⟩,
          mem_filter.mpr ⟨mem_univ _, profileOfSets_active E uv.1 uv.2⟩,
          Prod.ext (sets_roundtrip E (mem_powerset.mp hU) (mem_powerset.mp hV)).1
            (sets_roundtrip E (mem_powerset.mp hU) (mem_powerset.mp hV)).2⟩
      · intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx
        have hback := sets_eq_imp_profile_spins_eq E
          (profileOfSets_active E (creSet E x.1 x.2) (annSet E x.1 x.2)) hx
          (sets_roundtrip E (creSet_subset E hx x.2) (annSet_subset E hx x.2)).1
          (sets_roundtrip E (creSet_subset E hx x.2) (annSet_subset E hx x.2)).2
        have hcoeff : b (creSet E x.1 x.2) (annSet E x.1 x.2) = c x.1 x.2 * ε x.1 x.2 :=
          congrArg (fun y : Σ Q : Profile M, Spins (legCount Q) => c y.1 y.2 * ε y.1 y.2) hback
        rw [hcoeff, hεeq x.1 x.2 hx, smul_smul]
    rw [h0] at hsum_eq
    have hb0 := normOp_linear_indep hsum_eq (creSet_subset E hAct σ) (annSet_subset E hAct σ)
    have hback := sets_eq_imp_profile_spins_eq E
      (profileOfSets_active E (creSet E P σ) (annSet E P σ)) hAct
      (sets_roundtrip E (creSet_subset E hAct σ) (annSet_subset E hAct σ)).1
      (sets_roundtrip E (creSet_subset E hAct σ) (annSet_subset E hAct σ)).2
    have hcoeff : b (creSet E P σ) (annSet E P σ) = c P σ * ε P σ :=
      congrArg (fun y : Σ Q : Profile M, Spins (legCount Q) => c y.1 y.2 * ε y.1 y.2) hback
    rw [hcoeff] at hb0
    have hεne : ε P σ ≠ 0 := by rcases hε P σ with h | h <;> rw [h] <;> norm_num
    exact (mul_eq_zero.mp hb0).resolve_right hεne
  · exact hAct0 P σ hAct

lemma unitary_mul_cancel {W X Y : Op G} (hw : IsUnitary W) (h : W * X = W * Y) : X = Y := by
  apply LinearMap.ext
  intro z
  have hdiff : W (X z - Y z) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun h z)
  by_contra hne
  have hp := dotR_pos (sub_ne_zero.mpr hne)
  rw [← hw.dot, hdiff] at hp
  simp [dotR, overlap] at hp

/-- Main local CAR structural theorem: any local, bounded, even-graded SU(2) scalar operator
expands uniquely in the site-profile basis with uniformly bounded `SpinInvariant` coefficient
tensors supported solely on active profiles of matching grade `2*k`. -/
theorem local_profile_expand {s : Finset (Site G)} (E : SiteEnum s M) {A : Op G} {C : ℝ} {k : ℤ}
    (hC : 0 ≤ C) (haway : ∀ i ∉ s, Central A i) (hbnd : OpBound A C)
    (hgrade : Grade (2 * k) A) (hscalar : Scalar A) :
    ∃ c : (P : Profile M) → Spins (legCount P) → ℂ,
      A = ∑ P : Profile M, ∑ σ : Spins (legCount P), c P σ • profMono E.sites P σ ∧
      (∀ P σ, ‖c P σ‖ ≤ (4 : ℝ) ^ M * C) ∧
      (∀ P σ, ¬ Active s.card P → c P σ = 0) ∧
      (∀ P σ, profGrade P ≠ 2 * k → c P σ = 0) ∧
      (∀ P, SpinInvariant (c P)) := by
  classical
  have hpar : ∀ U V : Finset (Mode G), A (ket V) U ≠ 0 → (U.card + V.card) % 2 = 0 := by
    intro U V hne
    have hsub := hgrade.card_sub hne
    omega
  obtain ⟨b, hb, hA⟩ := local_norm_expand hC haway hbnd hpar
  have hsign (Q : Profile M) (τ : Spins (legCount Q)) :
      ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
        (Active s.card Q → profMono E.sites Q τ = ε • normOp (creSet E Q τ) (annSet E Q τ)) := by
    by_cases hQ : Active s.card Q
    · obtain ⟨ε, hε, heq⟩ := profMono_eq_sign_normOp E hQ τ
      exact ⟨ε, hε, fun _ => heq⟩
    · exact ⟨1, Or.inl rfl, fun h => absurd h hQ⟩
  choose ε hε hεeq using hsign
  let c : (P : Profile M) → Spins (legCount P) → ℂ := fun P σ =>
    if Active s.card P then ε P σ * b (creSet E P σ) (annSet E P σ) else 0
  have hAct0 : ∀ P σ, ¬ Active s.card P → c P σ = 0 := fun P σ h => by simp [c, h]
  have hExp : A = ∑ P : Profile M, ∑ σ : Spins (legCount P), c P σ • profMono E.sites P σ := by
    rw [hA]
    have hL : (∑ U ∈ (siteModes s).powerset, ∑ V ∈ (siteModes s).powerset, b U V • normOp U V) =
        ∑ uv ∈ (siteModes s).powerset ×ˢ (siteModes s).powerset, b uv.1 uv.2 • normOp uv.1 uv.2 :=
      (sum_product (siteModes s).powerset (siteModes s).powerset
        (fun uv : Finset (Mode G) × Finset (Mode G) => b uv.1 uv.2 • normOp uv.1 uv.2)).symm
    have hR : (∑ P : Profile M, ∑ σ : Spins (legCount P), c P σ • profMono E.sites P σ) =
        ∑ x ∈ (univ : Finset (Σ Q : Profile M, Spins (legCount Q))).filter (fun x => Active s.card x.1),
          c x.1 x.2 • profMono E.sites x.1 x.2 := by
      rw [← Fintype.sum_sigma (fun x : Σ Q : Profile M, Spins (legCount Q) =>
        c x.1 x.2 • profMono E.sites x.1 x.2)]
      symm
      refine sum_subset (filter_subset _ _) fun x _ hx => ?_
      simp only [mem_filter, mem_univ, true_and] at hx
      rw [hAct0 x.1 x.2 hx, zero_smul]
    rw [hL, hR]
    symm
    refine sum_bij (fun x _ => (creSet E x.1 x.2, annSet E x.1 x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      exact mem_product.mpr ⟨mem_powerset.mpr (creSet_subset E hx x.2),
        mem_powerset.mpr (annSet_subset E hx x.2)⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [mem_filter, mem_univ, true_and] at hx₁ hx₂
      exact sets_eq_imp_profile_spins_eq E hx₁ hx₂ (congrArg Prod.fst heq) (congrArg Prod.snd heq)
    · intro uv huv
      obtain ⟨hU, hV⟩ := mem_product.mp huv
      refine ⟨⟨profileOfSets E uv.1 uv.2, spinsOfSets E uv.1 uv.2⟩,
        mem_filter.mpr ⟨mem_univ _, profileOfSets_active E uv.1 uv.2⟩,
        Prod.ext (sets_roundtrip E (mem_powerset.mp hU) (mem_powerset.mp hV)).1
          (sets_roundtrip E (mem_powerset.mp hU) (mem_powerset.mp hV)).2⟩
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      simp only [c, hx, ite_true, hεeq x.1 x.2 hx, smul_smul]
      rw [mul_comm (ε x.1 x.2) (b _ _), mul_assoc, sign_sq (hε x.1 x.2), mul_one]
  have hBound : ∀ P σ, ‖c P σ‖ ≤ (4 : ℝ) ^ M * C := by
    intro P σ
    by_cases hP : Active s.card P
    · simp only [c, hP, ite_true, norm_mul, sign_norm (hε P σ), one_mul]
      refine (hb _ _).trans (mul_le_mul_of_nonneg_right ?_ hC)
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) E.card_le
    · simp only [c, hP, ite_false, norm_zero]
      positivity
  have hGrade0 : ∀ P σ, profGrade P ≠ 2 * k → c P σ = 0 := by
    have hbr : (∑ P : Profile M, ∑ σ : Spins (legCount P),
        ((((2 * k : ℤ) : ℂ) - (profGrade P : ℂ)) * c P σ) • profMono E.sites P σ) = 0 := by
      have h1 : bracket (totalN G) A =
          ∑ P : Profile M, ∑ σ : Spins (legCount P),
            (-(profGrade P : ℂ) * c P σ) • profMono E.sites P σ := by
        conv_lhs => rw [hExp]
        rw [← adLeft_apply, map_sum]
        refine sum_congr rfl fun P _ => ?_
        rw [map_sum]
        refine sum_congr rfl fun σ _ => ?_
        rw [map_smul, adLeft_apply, profMono_grade E.sites P σ, smul_smul, mul_comm]
      have h2 : bracket (totalN G) A =
          ∑ P : Profile M, ∑ σ : Spins (legCount P),
            (-((2 * k : ℤ) : ℂ) * c P σ) • profMono E.sites P σ := by
        rw [hgrade, hExp, Finset.smul_sum]
        refine sum_congr rfl fun P _ => ?_
        rw [Finset.smul_sum]
        refine sum_congr rfl fun σ _ => by rw [smul_smul]
      have hsub : (∑ P : Profile M, ∑ σ : Spins (legCount P),
            (-(profGrade P : ℂ) * c P σ) • profMono E.sites P σ) -
          (∑ P : Profile M, ∑ σ : Spins (legCount P),
            (-((2 * k : ℤ) : ℂ) * c P σ) • profMono E.sites P σ) = 0 := by
        rw [← h1, ← h2, sub_self]
      rw [← sum_sub_distrib] at hsub
      convert hsub using 1
      refine sum_congr rfl fun P _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun σ _ => ?_
      module
    have hAct_br : ∀ P σ, ¬ Active s.card P →
        (((2 * k : ℤ) : ℂ) - (profGrade P : ℂ)) * c P σ = 0 := fun P σ h => by
      rw [hAct0 P σ h, mul_zero]
    intro P σ hne
    have hprod0 := profMono_linear_indep E hAct_br hbr P σ
    have hdiff_ne : ((2 * k : ℤ) : ℂ) - (profGrade P : ℂ) ≠ 0 := by
      intro hz
      exact hne (Int.cast_injective (α := ℂ) (sub_eq_zero.mp hz).symm)
    exact (mul_eq_zero.mp hprod0).resolve_left hdiff_ne
  have hInv : ∀ P, SpinInvariant (c P) := by
    intro P S τ
    obtain ⟨W, _, hw, _, _, _⟩ := spin_rotation G S.columns
    have hcomm : A * W = W * A := (hscalar S W hw).eq
    have hL : A * W = W * (∑ Q : Profile M, ∑ j : Spins (legCount Q),
        (∑ i : Spins (legCount Q), c Q i * ∏ l, S.entry (i l) (j l)) • profMono E.sites Q j) := by
      conv_lhs => rw [hExp]
      simp only [Finset.sum_mul, smul_mul_assoc, profMono_rotate hw]
      rw [Finset.mul_sum]
      refine sum_congr rfl fun Q _ => ?_
      simp only [Finset.smul_sum, smul_smul, Finset.mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [Finset.sum_smul, Finset.mul_sum]
      refine sum_congr rfl fun i _ => by rw [mul_smul_comm]
    have hR : W * A = W * (∑ Q : Profile M, ∑ j : Spins (legCount Q),
        c Q j • profMono E.sites Q j) := by rw [← hExp]
    have heq := unitary_mul_cancel hw.unitary (hL.symm.trans (hcomm.trans hR))
    have hdiff : (∑ Q : Profile M, ∑ j : Spins (legCount Q),
        ((∑ i : Spins (legCount Q), c Q i * ∏ l, S.entry (i l) (j l)) - c Q j) •
          profMono E.sites Q j) = 0 := by
      have hs := sub_eq_zero.mpr heq
      rw [← sum_sub_distrib] at hs
      convert hs using 1
      refine sum_congr rfl fun Q _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j _ => by module
    have hAct_inv : ∀ Q j, ¬ Active s.card Q →
        (∑ i : Spins (legCount Q), c Q i * ∏ l, S.entry (i l) (j l)) - c Q j = 0 := by
      intro Q j hQ
      simp [hAct0 Q _ hQ]
    exact sub_eq_zero.mp (profMono_linear_indep E hAct_inv hdiff P τ)
  exact ⟨c, hExp, hBound, hAct0, hGrade0, hInv⟩

#print axioms local_profile_expand
end ProfileBasis
end Hubbard.GraphPair.Reflect.Extended.Triplet

