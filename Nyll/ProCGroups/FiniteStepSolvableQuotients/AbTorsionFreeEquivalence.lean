/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteStepSolvableQuotients.AbTorsionFree
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualQuotientTransport

/-!
# Ab-torsion-freeness under actual continuous equivalences

Every original open subgroup is transported to its image, retaining its topological
abelianization.
-/

@[expose] public section

namespace ProCGroups.FiniteStepSolvableQuotients

open ProCGroups.Abelian ProCGroups.ProC

universe u

/-- A continuous group equivalence preserves ab-torsion-freeness. -/
theorem IsAbTorsionFree.of_continuousMulEquiv
    {G H : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    (e : G ≃ₜ* H) (hH : IsAbTorsionFree H) : IsAbTorsionFree G := by
  intro U
  let V : OpenSubgroup H :=
    { toSubgroup := U.toSubgroup.map e.toMulEquiv.toMonoidHom
      isOpen' := e.toHomeomorph.isOpenMap U U.isOpen }
  let E : U.toSubgroup ≃ₜ* V.toSubgroup := subgroupMapContinuousMulEquiv e U.toSubgroup
  have : IsMulTorsionFree (TopologicalAbelianization V.toSubgroup) := hH V
  exact (TopologicalAbelianization.congr E).symm.isMulTorsionFree

end ProCGroups.FiniteStepSolvableQuotients
