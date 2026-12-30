/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.FormationCompletion

/-!
# Homomorphisms from the full pro-C topology to a pro-C group
-/

@[expose] public section

namespace ProCGroups.Completion

open FiniteGroupClass ProC

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation) {G H : Type u} [Group G] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] (hH : HasOpenNormalBasisInClass C H)

include hH in
/-- For maps into a pro-\(C\) group, continuity amounts to the images
in the basic finite quotients belonging to the formation. -/
theorem continuous_to_proC_iff (f : G →* H) :
    @Continuous G H (proCTopology hC G) _ f ↔
      ∀ U : OpenNormalSubgroup H, C (H ⧸ U.toSubgroup) →
        C ((OpenNormalSubgroup.quotientProj U).toMonoidHom.comp f).range := by
  let := proCTopology hC G
  have := proCTopology_isTopologicalGroup hC G
  constructor
  · intro hf U _
    exact range_mem_of_continuous hC _
      ((OpenNormalSubgroup.quotientProj U).continuous.comp hf)
  · intro h
    apply continuous_of_continuousAt_one f
    rw [ContinuousAt, map_one, Filter.tendsto_def]
    intro W hw
    obtain ⟨V, hvw, hv, h1⟩ := mem_nhds_iff.mp hw
    obtain ⟨U, hu, hq⟩ := hH _ hv h1
    apply (proCTopology_basis hC G).mem_iff.mpr
    refine ⟨_, (hC.contains_ker_iff _).mpr (h U hq), ?_⟩
    intro x hx
    exact hvw (hu ((OpenNormalSubgroup.quotientProj_eq_one_iff (U := U)).mp hx))

include hH in
/-- An abstract homomorphism to a pro-\(C\) group with dense image
is automatically continuous for the full pro-\(C\) topology. -/
theorem continuous_to_proC_of_denseRange {f : G →* H} (hf : DenseRange f) :
    @Continuous G H (proCTopology hC G) _ f := by
  apply (continuous_to_proC_iff hC hH f).mpr
  intro U hu
  let q := OpenNormalSubgroup.quotientProj U
  have hs : Function.Surjective (q.toMonoidHom.comp f) := denseRange_discrete.mp
    ((OpenNormalSubgroup.quotientProj_surjective U).denseRange.comp hf q.continuous)
  rw [MonoidHom.range_eq_top.mpr hs]
  exact C.mem_of_mulEquiv Subgroup.topEquiv.symm hu

include hH in
/-- For a subgroup-closed formation every homomorphism from the full
pro-\(C\) topology into a pro-\(C\) group is continuous. -/
theorem continuous_to_proC_of_subgroupClosed (hS : C.SubgroupClosed) (f : G →* H) :
    @Continuous G H (proCTopology hC G) _ f :=
  (continuous_to_proC_iff hC hH f).mpr fun _ hu ↦ hS _ hu

/-- The extension of a dense homomorphism is surjective. -/
theorem surjective_extend_of_denseRange [CompactSpace H] [T2Space H]
    [TotallyDisconnectedSpace H] {f : G →* H} (hf : DenseRange f) :
    Function.Surjective (extend hC hH f (continuous_to_proC_of_denseRange hC hH hf)) := by
  let F := extend hC hH f (continuous_to_proC_of_denseRange hC hH hf)
  intro y
  apply hf.induction_on (p := fun y ↦ y ∈ Set.range F) y
    (isCompact_range F.continuous).isClosed
  exact fun x ↦ ⟨canonicalHom hC G x, extend_apply hC hH f _ x⟩

end ProCGroups.Completion
