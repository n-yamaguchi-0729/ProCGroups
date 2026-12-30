/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.ResidualQuotients.Epimorphisms
public import Nyll.ProCGroups.ProC.Subgroups.Normal

/-!
# The residual core under homomorphisms with normal image
-/

@[expose] public section

namespace ProCGroups.ProC

open FiniteGroupClass

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation)
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

variable (hN : C.NormalSubgroupClosed)

include hN

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- A continuous map with normal image into a pro-`C` group kills
the source residual core when the class is closed under normal subgroups. -/
theorem proCResidualCore_le_ker_of_normal_range
    {H : Type u} [Group H] [TopologicalSpace H] [T2Space H]
    (f : G →ₜ* H) (hn : f.toMonoidHom.range.Normal)
    (hH : HasOpenNormalBasisInClass C H) :
    proCResidualCore C G ≤ f.toMonoidHom.ker := by
  apply proCResidualCore_le_of_proCQuotient _ (ContinuousMonoidHom.isClosed_ker f)
  exact (hH.of_normalSubgroup hN f.toMonoidHom.range).ofContinuousMulEquiv
    (ContinuousMonoidHom.quotientKerContinuousMulEquivRange f).symm

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]

omit [T2Space G] [TotallyDisconnectedSpace G] in
include hC in
/-- A normal-image analogue of functoriality for the residual core.
Normal-subgroup closure suffices in place of heredity. -/
theorem map_proCResidualCore_le_of_normal_range
    (f : G →ₜ* H) (hn : f.toMonoidHom.range.Normal) :
    (proCResidualCore C G).map f.toMonoidHom ≤ proCResidualCore C H := by
  let q := ContinuousMonoidHom.quotientMk (proCResidualCore C H)
  have hs : Function.Surjective q := QuotientGroup.mk'_surjective _
  have h : (q.comp f).toMonoidHom.range.Normal := by
    change (q.toMonoidHom.comp f.toMonoidHom).range.Normal
    rw [MonoidHom.range_comp]
    exact hn.map _ hs
  rintro _ ⟨x, hx, rfl⟩
  apply (QuotientGroup.eq_one_iff _).mp
  exact proCResidualCore_le_ker_of_normal_range hN (q.comp f) h
    (proCResidualCoreQuotient_hasOpenNormalBasisInClass hC) hx

include hC in
/-- The residual core of a closed normal subgroup lies in the
ambient residual core. -/
theorem proCResidualCore_normalSubgroup_le (K : Subgroup G) [K.Normal]
    (hc : IsClosed (K : Set G)) :
    proCResidualCore C K ≤ (proCResidualCore C G).comap K.subtype := by
  have : CompactSpace K := hc.isClosedEmbedding_subtypeVal.compactSpace
  let f : K →ₜ* G := ⟨K.subtype, continuous_subtypeVal⟩
  have hn : f.toMonoidHom.range.Normal := by
    change K.subtype.range.Normal
    rw [K.range_subtype]
    infer_instance
  exact Subgroup.map_le_iff_le_comap.mp (map_proCResidualCore_le_of_normal_range hC hN f hn)

end ProCGroups.ProC
