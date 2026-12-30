/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.PerfectKernel.FiniteImageTest
public import Nyll.ProCGroups.FreeProC.PerfectKernel.ProfiniteExtensions
public import Nyll.ProCGroups.ProC.Subgroups.Normal

/-!
# Perfectness of residual cores

Ribes–Zalesskii, Lemma 3.4.3, forward implication. We prove more
generally that every pro-group in the extension-closed envelope has
topologically perfect residual core.
-/

@[expose] public section

namespace ProCGroups.ProC

open FiniteGroupClass

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Variety)
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

include hC

/-- An abelian residual core must vanish in a pro-group belonging to
the extension-closed envelope of the variety. -/
theorem proCResidualCore_eq_bot_of_abelian (hA : C.AbelianKernelExtensionClosed)
    (hG : HasOpenNormalBasisInClass (compositionClass C) G)
    (ha : ∀ x y : proCResidualCore C G, x * y = y * x) :
    proCResidualCore C G = ⊥ := by
  let R := proCResidualCore C G
  have hF := (variety_formation hC C.isomClosed)
  have : CompactSpace R := (proCResidualCore_isClosed C G).isClosedEmbedding_subtypeVal.compactSpace
  have hR := hG.of_normalSubgroup
    hC.compositionClass_fullFormation.melnikovFormation.normalSubgroupClosed R
  apply (proCResidualCore_eq_bot_iff hF).mpr
  exact HasOpenNormalBasisInClass.extension_of_abelianKernel hF hA R ha
    ((hasOpenNormalBasisInClass_compositionClass_iff_of_abelian hC hA ha).mp hR)
    (proCResidualCoreQuotient_hasOpenNormalBasisInClass hF)

/-- Every pro-group in the extension-closed envelope has
topologically perfect residual core. -/
theorem closedCommutator_proCResidualCore_eq_top (hA : C.AbelianKernelExtensionClosed)
    (hG : HasOpenNormalBasisInClass (compositionClass C) G) :
    Subgroup.closedCommutator (proCResidualCore C G) = ⊤ := by
  apply (closedCommutator_eq_top_iff_abelian_images _ (proCResidualCore_isClosed C G)).mpr
  intro U
  let q := ContinuousMonoidHom.quotientMk (U : Subgroup G)
  have hs : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hQ := hG.of_surjective hC.compositionClass_fullFormation.melnikovFormation.formation q hs
  rw [show QuotientGroup.mk' (U : Subgroup G) = q.toMonoidHom from rfl,
    map_proCResidualCore_eq_of_epimorphism (variety_formation hC C.isomClosed) q hs]
  exact fun ha ↦ proCResidualCore_eq_bot_of_abelian hC hA hQ ha.2

end ProCGroups.ProC
