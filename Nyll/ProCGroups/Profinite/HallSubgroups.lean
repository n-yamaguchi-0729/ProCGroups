/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.HallProducts
public import Nyll.ProCGroups.ProC.Quotients.ClosedSubgroupNeighborhoods

/-!
# Hall subgroups of closed intermediate subgroups

Every finite continuous quotient of a closed subgroup is reached from
its image in some finite quotient of the ambient profinite group.
-/

@[expose] public section

namespace ProCGroups

open ProC ProC.OpenNormalSubgroup

variable {G : Type*} [Group G] {H L : Subgroup G}

/-- Mapping an included subgroup to the image of the larger subgroup
commutes with restriction to the larger subgroup. -/
theorem map_subgroupOf_subgroupMap {Q : Type*} [Group Q] (f : G →* Q) (hle : H ≤ L) :
    (H.subgroupOf L).map (f.subgroupMap L) = (H.map f).subgroupOf (L.map f) := by
  apply Subgroup.map_subtype_inj.mp
  rw [Subgroup.map_subgroupOf_eq_of_le (Subgroup.map_mono hle), Subgroup.map_map]
  change (H.subgroupOf L).map (f.comp L.subtype) = _
  rw [← Subgroup.map_map, Subgroup.map_subgroupOf_eq_of_le hle]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G]

/-- Finite quotient images in the ambient group are cofinal among
the finite continuous quotients of a closed subgroup. -/
theorem exists_ambient_quotient_factor (hc : IsClosed (L : Set G)) (V : OpenNormalSubgroup L) :
    ∃ U : OpenNormalSubgroup G, ∃ f : L.map (quotientProj U).toMonoidHom →* L ⧸ (V : Subgroup L),
      Function.Surjective f ∧
      f.comp ((quotientProj U).toMonoidHom.subgroupMap L) = (quotientProj V).toMonoidHom := by
  obtain ⟨U, hu⟩ := exists_openNormalSubgroup_inter_closedSubgroup_le
    (⟨L, hc⟩ : ClosedSubgroup G) V.toOpenSubgroup
  let g := (quotientProj U).toMonoidHom.subgroupMap L
  have hg : Function.Surjective g := MonoidHom.subgroupMap_surjective _ _
  have hk : g.ker ≤ (quotientProj V).toMonoidHom.ker := by
    intro x hx
    have hxU : x.val ∈ (U : Subgroup G) := quotientProj_eq_one_iff.mp
      (congrArg Subtype.val (show g x = 1 from hx))
    exact quotientProj_eq_one_iff.mpr (hu hxU)
  let f := g.liftOfSurjective hg ⟨(quotientProj V).toMonoidHom, hk⟩
  have he : f.comp g = (quotientProj V).toMonoidHom :=
    g.liftOfRightInverse_comp (Function.surjInv hg) (Function.rightInverse_surjInv hg) _
  refine ⟨U, f, ?_, he⟩
  intro y
  obtain ⟨x, rfl⟩ := quotientProj_surjective V y
  exact ⟨g x, DFunLike.congr_fun he x⟩

/-- Hall subgroups are Hall in all closed intermediate subgroups. -/
theorem IsProfiniteHall.subgroupOf {σ : Set ℕ} (h : IsProfiniteHall σ H)
    (hc : IsClosed (L : Set G)) (hle : H ≤ L) :
    letI : CompactSpace L := isCompact_iff_compactSpace.mp hc.isCompact
    IsProfiniteHall σ (H.subgroupOf L) := by
  have : CompactSpace L := isCompact_iff_compactSpace.mp hc.isCompact
  apply (isProfiniteHall_iff (h.isClosed.preimage (continuous_subtypeVal :
    Continuous (Subtype.val : L → G)))).mpr
  intro V
  obtain ⟨U, f, hf, he⟩ := exists_ambient_quotient_factor hc V
  rw [← he, ← Subgroup.map_map, map_subgroupOf_subgroupMap _ hle]
  exact (((isProfiniteHall_iff h.isClosed).mp h U).subgroupOf
    (Subgroup.map_mono hle)).map f hf

end ProCGroups
