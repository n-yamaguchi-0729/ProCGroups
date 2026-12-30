/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.NormalCores

/-!
# The full pro-C topology on open subgroups
-/

@[expose] public section

namespace ProCGroups.Completion

open FiniteGroupClass Topology

universe u

variable {C : FiniteGroupClass.{u}} {G : Type u} [Group G] {H : Subgroup G}

/-- In an NE-formation, a subgroup that is open in an open subgroup
is open in the ambient group. The inclusion need not be continuous
unless the subgroup is normal or the formation is subgroup-closed. -/
theorem isOpenMap_subtype_of_open (hC : C.MelnikovFormation)
    (hH : hC.formation.quotients.IsOpenSubgroup H) :
    @IsOpenMap H G (proCTopology hC.formation H) (proCTopology hC.formation G) H.subtype := by
  let hF := hC.formation
  let := proCTopology hF G
  let := proCTopology hF H
  have := proCTopology_isTopologicalGroup hF G
  have := proCTopology_isTopologicalGroup hF H
  rw [IsTopologicalGroup.isOpenMap_iff_nhds_one, ((proCTopology_basis hF H).map H.subtype).ge_iff]
  intro N hn
  let D := H.normalCore
  let i := Subgroup.inclusion H.normalCore_le
  have hi : i.range.Normal := by
    rw [Subgroup.inclusion_range]
    infer_instance
  have hc := continuous_of_normal_range hF hC.normalSubgroupClosed hi
  obtain ⟨K, hk, hkn⟩ := (continuous_iff_comap hF i).mp hc N hn
  have hd : C (G ⧸ D) := (hF.isOpenSubgroup_iff H).mp hH
  obtain ⟨_, hk⟩ := hk
  have hm := quotient_core_mem_of_normal hF hC.extensionClosed hd hk
  apply (proCTopology_basis hF G).mem_iff.mpr
  refine ⟨(K.map D.subtype).normalCore, ⟨inferInstance, hm⟩, ?_⟩
  intro x hx
  obtain ⟨d, hdk, rfl⟩ := (K.map D.subtype).normalCore_le hx
  exact ⟨i d, hkn hdk, rfl⟩

/-- **Ribes–Zalesskii, Lemma 3.1.4(a).** In an extension-closed
variety the full topology on an open subgroup is the subspace topology. -/
theorem isOpenEmbedding_of_open (hV : C.Variety) (hE : C.ExtensionClosed)
    (hH : hV.quotients.IsOpenSubgroup H) :
    let hF := variety_formation hV C.isomClosed
    @IsOpenEmbedding H G (proCTopology hF H) (proCTopology hF G) H.subtype := by
  let hF := variety_formation hV C.isomClosed
  let hM : C.MelnikovFormation := ⟨hF, fun N _ ↦ hV.subgroupClosed N, hE⟩
  let := proCTopology hF G
  let := proCTopology hF H
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_of_variety hF hV H.subtype) H.subtype_injective (isOpenMap_subtype_of_open hM hH)

/-- **Ribes–Zalesskii, Lemma 3.1.4(b).** In an NE-formation the full
topology on an open normal subgroup is the subspace topology. -/
theorem isOpenEmbedding_of_open_normal (hC : C.MelnikovFormation) [H.Normal]
    (hH : hC.formation.quotients.IsOpenSubgroup H) :
    @IsOpenEmbedding H G (proCTopology hC.formation H) (proCTopology hC.formation G)
      H.subtype := by
  let := proCTopology hC.formation G
  let := proCTopology hC.formation H
  have hn : H.subtype.range.Normal := by rw [Subgroup.range_subtype]; infer_instance
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_of_normal_range hC.formation hC.normalSubgroupClosed hn)
    H.subtype_injective (isOpenMap_subtype_of_open hC hH)

end ProCGroups.Completion
