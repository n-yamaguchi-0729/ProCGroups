/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.Injectivity
public import Nyll.ProCGroups.Completion.CompletedImage
public import Nyll.ProCGroups.Completion.OpenSubgroups

/-!
# Subgroup completions realized as closures
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Completion

open FiniteGroupClass Topology

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation) {G : Type u} [Group G] (H : Subgroup G)
    (hi : @IsInducing H G (proCTopology hC H) (proCTopology hC G) H.subtype)

/-- For a subgroup carrying its full pro-\(C\) topology, completion
identifies it with the closure of its image in the ambient completion. -/
def completionEquivClosure :
    proCCompletion C hC H ≃ₜ* (H.map (canonicalHom hC G)).topologicalClosure := by
  let := proCTopology hC G
  let := proCTopology hC H
  let F := completionMap hC H.subtype hi.continuous
  let S := (H.map (canonicalHom hC G)).topologicalClosure
  have hr : F.toMonoidHom.range = S := by
    rw [range_completionMap, Subgroup.range_subtype]
  have hs (x) : F x ∈ S := hr ▸ (show F x ∈ F.toMonoidHom.range from ⟨x, rfl⟩)
  let f := F.toMonoidHom.codRestrict S hs
  apply ContinuousMulEquiv.ofBijectiveCompactToT2 f (F.continuous.subtype_mk hs)
  constructor
  · intro x y h
    exact (injective_completionMap_iff hC H.subtype hi.continuous).mpr hi
      (congrArg Subtype.val h)
  · intro y
    obtain ⟨x, hx⟩ := MonoidHom.mem_range.mp (show y.val ∈ F.toMonoidHom.range by
      rw [hr]
      exact y.property)
    exact ⟨x, Subtype.ext hx⟩

/-- The identification agrees with the inclusion on the dense subgroup. -/
@[simp]
theorem completionEquivClosure_apply (x : H) :
    (completionEquivClosure hC H hi (canonicalHom hC H x)).val = canonicalHom hC G x := by
  let := proCTopology hC G
  let := proCTopology hC H
  exact completionMap_apply hC H.subtype hi.continuous x

/-- For an extension-closed variety, completion of an open subgroup is
its closure in the ambient completion. -/
def openSubgroupCompletionEquiv (hV : C.Variety) (hE : C.ExtensionClosed)
    (hH : hC.quotients.IsOpenSubgroup H) :
    proCCompletion C hC H ≃ₜ* (H.map (canonicalHom hC G)).topologicalClosure := by
  let := proCTopology hC G
  let := proCTopology hC H
  exact completionEquivClosure hC H (isOpenEmbedding_of_open hV hE hH).isInducing

end ProCGroups.Completion
