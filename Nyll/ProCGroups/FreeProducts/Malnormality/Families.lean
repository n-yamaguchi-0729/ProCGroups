/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProducts.Malnormality.LiftingCriterion

/-!
# Malnormal factors in arbitrary coproducts

The argument for a finite family only requires the universal
property for a change on one factor. The full coproduct property
gives this extension even for an infinite indexing type.
-/

@[expose] public section

namespace ProCGroups.FreeProducts

open ProC

universe u v w

variable {C : FiniteGroupClass.{u}} {ι : Type v} {A : ι → Type w}
    [∀ k, Group (A k)] [∀ k, TopologicalSpace (A k)]
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

/-- **Ribes–Zalesskii, Theorem 9.1.12.** For an extension-closed
formation, the image of each compact member of a coproduct is malnormal. -/
theorem isMalnormal_of_coproduct (hC : C.Formation) (he : C.ExtensionClosed)
    (hF : HasOpenNormalBasisInClass C F) (i : ∀ k, A k →ₜ* F)
    (hlift : ∀ {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
      [CompactSpace K] [T2Space K] [TotallyDisconnectedSpace K],
      HasOpenNormalBasisInClass C K → ∀ f : ∀ k, A k →ₜ* K,
        ∃! ψ : F →ₜ* K, ∀ k, ψ.comp (i k) = f k)
    (k : ι) [CompactSpace (A k)] : IsMalnormal (i k).toMonoidHom.range := by
  classical
  refine isMalnormal_of_lifting_sections hC he hF ?_
  intro K _ _ _ _ _ _ hK π s f hs hf
  let g := Function.update (fun j ↦ s.comp (i j)) k f
  have hg : g k = f := by simp only [g, Function.update_self]
  obtain ⟨ψ, hp, -⟩ := hlift hK g
  refine ⟨ψ, ?_, (hp k).trans hg⟩
  refine (hlift hF i).unique ?_ (fun _ ↦ rfl)
  intro j
  change π.comp (ψ.comp (i j)) = i j
  rw [hp]
  by_cases hj : j = k
  · subst j
    exact (congrArg π.comp hg).trans hf
  · have hj' : g j = s.comp (i j) := by simp only [g, Function.update_of_ne hj]
    rw [hj']
    ext x
    exact DFunLike.congr_fun hs (i j x)

end ProCGroups.FreeProducts
