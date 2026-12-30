/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.LocalWeight.RankAndEmbeddings
public import Nyll.ProCGroups.FreeProC.Pointed.FiniteRank
public import Nyll.ProCGroups.NormalSubgroups.Basis.SummandQuotient

/-!
# Computing the rank from a conjugate family

A single non-basepoint letter embeds the translating group into the
normal subgroup as a space. This proves both equality of local weights
and failure of finite generation when the translating group is infinite.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open FreeProC LocalWeight Generation FiniteGeneration
open scoped Cardinal

universe u

variable {Y : Type u} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [TotallyDisconnectedSpace Y] {y₀ : Y}
  {C : FiniteGroupClass.{u}} {F G : Type u} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] [Infinite G]

/-- The orbit of a non-basepoint in the collapsed product is a copy
of the entire translating group. -/
theorem isClosedEmbedding_slice {G Y : Type*} [TopologicalSpace G]
    [CompactSpace G] [TotallySeparatedSpace G] [TopologicalSpace Y]
    [TotallySeparatedSpace Y] {y₀ y : Y} (hy : y ≠ y₀) :
    Topology.IsClosedEmbedding (fun g : G ↦ CollapsedProduct.mk y₀ (g, y)) := by
  apply ((CollapsedProduct.isQuotientMap_mk y₀).continuous.comp
    (continuous_id.prodMk continuous_const)).isClosedEmbedding
  intro g g' he
  rcases (CollapsedProduct.mk_eq_mk_iff _ _ _).mp he with h | h
  · exact congrArg Prod.fst h
  · exact (hy h.1).elim

/-- A pointed free basis of the form of the conjugate family implies
the precise rank formula via the quotient by the normal subgroup. -/
theorem rank_of_collapsedProduct (hC : C.Formation)
    (N : Subgroup F) [N.Normal] [CompactSpace N] [Nontrivial N]
    (q : G ≃ₜ* (F ⧸ N)) {ι : CollapsedProduct G y₀ → N}
    (hι : IsEpimorphicallyPointedFreeProCGroupOn (C := C) _
      (CollapsedProduct.base G y₀) N ι)
    {y : Y} (hy : y ≠ y₀) {m : Cardinal.{u}} (hm : convergentGeneratorRank F = some m) :
    convergentGeneratorRank N = some (max m ℵ₀) := by
  let a (g : G) := CollapsedProduct.mk y₀ (g, y)
  have ha : Topology.IsClosedEmbedding a := isClosedEmbedding_slice hy
  have : Infinite (CollapsedProduct G y₀) := Infinite.of_injective a ha.injective
  have hi : Function.Injective (ι ∘ a) := (hι.injective hC).comp ha.injective
  have : Infinite F := Infinite.of_injective (fun g ↦ (ι (a g)).val)
    (Subtype.val_injective.comp hi)
  have hn : IsClosed (N : Set F) := (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  let π : G →ₜ* (F ⧸ N) := ⟨q.toMonoidHom, q.continuous⟩
  have he := localWeight_eq_of_quotient_and_injection N hn π q.surjective
    (hι.continuous_ι.comp ha.continuous) hi
  have hf : ¬ TopologicallyFinitelyGenerated N := fun h ↦
    (not_finite_iff_infinite.mpr inferInstance) ((hι.finite_iff_finitelyGenerated hC).mpr h)
  rw [convergentGeneratorRank_of_not_finitelyGenerated hf, he, localWeight_eq_max_rank hm]

end ProCGroups.NormalSubgroups
