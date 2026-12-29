module

public import NoGo.WardSchur

@[expose] public section

/-!
# Tangent fields closed under linear combinations and conjugation

The ordinary case is an exact lattice gradient. The contraction proof
also applies, for example, to f ↦ (df, γf) with a real γ.
-/
noncomputable section
namespace Hubbard.Ward
open Finset

structure Fields (V E : Type) where
  d : (V → ℂ) →ₗ[ℂ] (E → ℂ)
  d_star : ∀ f, d (star f) = star (d f)

variable {V E I : Type}

def Links.fields (G : Links V E) : Fields V E where
  d := {
    toFun := G.d
    map_add' := by
      intro f g
      funext e
      simp only [Links.d,Pi.add_apply]
      abel
    map_smul' := by
      intro c f
      funext e
      simp [Links.d,mul_sub]
  }
  d_star := G.d_star

def Motions (D : Fields V E) (u : I → E → ℂ) : Prop :=
  ∀ i, ∃ f, u i = D.d f

variable {D : Fields V E} {u : I → E → ℂ}

theorem Motions.starred (h : Motions D u) : Motions D (star u) := by
  intro i
  obtain ⟨f,hf⟩ := h i
  exact ⟨star f, by simp only [Pi.star_apply,hf,D.d_star]⟩

theorem Motions.row [Fintype I] (h : Motions D u) (e : E) :
    ∃ g, gram u u e = D.d g := by
  choose f hf using h
  refine ⟨∑ i, u i e • star (f i), ?_⟩
  simp only [map_sum,map_smul,D.d_star,← hf]
  funext l
  simp only [gram,Finset.sum_apply,Pi.smul_apply,Pi.star_apply,smul_eq_mul]

theorem Links.motions (G : Links V E) (f : I → V → ℂ) :
    Motions G.fields (fun i => G.d (f i)) :=
  fun i => ⟨f i, rfl⟩

#print axioms Motions.row

end Hubbard.Ward
