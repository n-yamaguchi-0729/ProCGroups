/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Lifting.RestrictedKernels

/-!
# Restriction of epimorphisms to closed supplements
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

namespace EpimorphismClass

/-- A class is stable under restriction if restricting the covering
map to a closed subgroup that still maps onto the target preserves
membership. -/
def StableUnderRestriction (E : EpimorphismClass.{u}) : Prop :=
  ∀ {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    (α : A →ₜ* B), Function.Surjective α → E.Mem α →
    ∀ H : Subgroup A, IsClosed (H : Set A) →
    Function.Surjective (α.comp (ContinuousMonoidHom.subtype H)) →
    E.Mem (α.comp (ContinuousMonoidHom.subtype H))

/-- Epimorphisms between pro-`C` groups are stable under restriction
when `C` is subgroup-closed. -/
theorem stableUnderRestriction_proC {C : FiniteGroupClass.{u}} (hC : C.SubgroupClosed) :
    (proC C).StableUnderRestriction := by
  intro A _ _ _ _ _ _ B _ _ _ _ _ _ α hα he H hc _
  exact ⟨he.1.of_isClosed_subgroup C.isomClosed hC H hc, he.2⟩

/-- Under restriction, the new kernel is the intersection with the
restricting subgroup. Thus a subgroup-closed pro-kernel condition
preserves stability. -/
theorem StableUnderRestriction.withProKernel {D : FiniteGroupClass.{u}}
    (hD : D.SubgroupClosed) {E : EpimorphismClass.{u}} (h : E.StableUnderRestriction) :
    (E.withProKernel D).StableUnderRestriction := by
  intro A _ _ _ _ _ _ B _ _ _ _ _ _ α hα he H hc hs
  refine ⟨h α hα he.1 H hc hs, ?_⟩
  let K := α.toMonoidHom.ker
  have hcl : IsClosed (↑(K ⊓ H) : Set A) := (ContinuousMonoidHom.isClosed_ker α).inter hc
  have hh : HasOpenNormalBasisInClass D (K ⊓ H : Subgroup A) :=
    he.2.of_le_isClosed hD inf_le_left hcl
  change HasOpenNormalBasisInClass D (K.subgroupOf H)
  rw [← Subgroup.inf_subgroupOf_right]
  exact hh.ofContinuousMulEquiv
    (Subgroup.subgroupOfContinuousMulEquivOfLe (inf_le_right : K ⊓ H ≤ H)).symm

end EpimorphismClass

end ProCGroups.FreeProC.Characterization
