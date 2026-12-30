/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.CompositionVarieties
public import Nyll.ProCGroups.FreeProC.PerfectKernel.AbelianExtensions

/-!
# Abelian members of an extension-closed envelope
-/

@[expose] public section

namespace ProCGroups.FiniteGroupClass

universe u

variable {C : FiniteGroupClass.{u}} {G : Type u} [Group G]

/-- Read a composition series in an abelian group from bottom to top.
Each extension used to build the group has abelian kernel. -/
theorem AbelianKernelExtensionClosed.mem_of_abelian_compositionClass
    (h : C.AbelianKernelExtensionClosed) (h₁ : C.ContainsTrivialQuotients)
    (hG : compositionClass C G) (ha : abelian G) : C G := by
  suffices hs : ∀ H : Subgroup G,
      Relation.ReflTransGen (CompositionStep C) ⊥ H → C H from
    C.mem_of_mulEquiv Subgroup.topEquiv (hs ⊤ (hasCompositionSeries_of_mem hG))
  intro H hH
  induction hH with
  | refl => exact h₁.of_subsingleton inferInstance
  | @tail K H _ hstep ih =>
    obtain ⟨hle, hn, _, hq⟩ := hstep
    have e := (Subgroup.subgroupOfEquivOfLe hle).symm
    exact h (K.subgroupOf H) (abelian.mem_of_mulEquiv e (abelian_variety.subgroupClosed K ha))
      (C.mem_of_mulEquiv e ih) hq

/-- A variety closed under extensions with abelian kernel has
the same abelian members as its extension-closed envelope. -/
theorem Variety.abelian_mem_compositionClass_iff
    (hC : C.Variety) (hA : C.AbelianKernelExtensionClosed) (ha : abelian G) :
    compositionClass C G ↔ C G :=
  ⟨fun h ↦ hA.mem_of_abelian_compositionClass
    (variety_formation hC C.isomClosed).containsTrivialQuotients h ha,
    hC.mem_compositionClass⟩

end ProCGroups.FiniteGroupClass
