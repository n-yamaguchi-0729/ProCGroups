/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Residual.ResidualFreeness
public import Nyll.ProCGroups.FreeProC.Basic

/-!
# Residuality from a nontrivial pro-`C` group with the given generators
-/

@[expose] public section

namespace ProCGroups.FreeProC

open Completion FiniteGroupClass

universe u

variable {X : Type u} {C : FiniteGroupClass.{u}} (hC : C.Formation)

open Generation ProC

variable {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [T2Space F]
    [Nontrivial F] (hF : HasOpenNormalBasisInClass C F)
    (ι : X → F) (hg : TopologicallyGenerates (Set.range ι))

include hF hg

/-- A generating family for a nontrivial pro-`C` group gives a
generating family for some nontrivial finite member of the class. -/
theorem exists_nontrivial_generated_member :
    ∃ (Q : Type u) (_ : Group Q), C Q ∧ Nontrivial Q ∧
      ∃ a : X → Q, Subgroup.closure (Set.range a) = ⊤ := by
  obtain ⟨y, hy⟩ := exists_ne (1 : F)
  obtain ⟨U, hu⟩ := hF.exists_openNormalSubgroupInClass_not_mem hy
  let q := U.quotientProj
  have hn : q y ≠ 1 := fun he ↦ hu (OpenNormalSubgroupInClass.quotientProj_eq_one_iff.mp he)
  refine ⟨_, _, U.property, ⟨_, _, hn⟩, q ∘ ι, ?_⟩
  have hd := topologicallyGenerates_image_of_continuousMonoidHom_surjective q
    U.quotientProj_surjective hg
  rw [← Set.range_comp, topologicallyGenerates_iff_dense, dense_iff_closure_eq,
    (isClosed_discrete _).closure_eq] at hd
  exact SetLike.ext' hd

/-- In an extension-closed formation, a generating family of a nontrivial
pro-`C` group gives residuality of the free abstract group on its index set. -/
theorem residually_of_nontrivial_proC (hE : C.ExtensionClosed) :
    hC.quotients.IsResiduallyC (G := FreeGroup X) := by
  obtain ⟨Q, _, hQ, _, a, ha⟩ := exists_nontrivial_generated_member hF ι hg
  exact residually_of_generating_family hC hE hQ a ha

end ProCGroups.FreeProC
