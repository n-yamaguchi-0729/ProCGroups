/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.Accessible.Characterization

/-!
# Passage through epimorphisms and accessible overgroups

Finite quotients reduce both image stability and transitivity of
accessibility to the corresponding facts for subnormal subgroups.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open _root_.Subgroup Order Ordinal

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {H : Subgroup G}

open ProC ProC.OpenNormalSubgroup

variable [IsTopologicalGroup G] [CompactSpace G]

/-- **Ribes–Zalesskii, Proposition 8.3.1(c).** Accessibility is preserved
by continuous epimorphisms of profinite groups. -/
theorem IsAccessible.map (h : IsAccessible H) {Q : Type*} [Group Q] [TopologicalSpace Q]
    [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [T2Space Q]
    (f : G →ₜ* Q) (hf : Function.Surjective f) : IsAccessible (H.map f.toMonoidHom) := by
  refine isAccessible_iff_subnormal_images.mpr
    ⟨(h.isClosed.isCompact.image f.continuous).isClosed, fun U ↦ ?_⟩
  rw [map_map]
  exact h.isSubnormal_map ((quotientProj U).comp f) ((quotientProj_surjective U).comp hf)

variable [TotallyDisconnectedSpace G]

/-- **Ribes–Zalesskii, Proposition 8.3.1(a).** An accessible subgroup
of an accessible subgroup is accessible in the original group. -/
theorem IsAccessible.trans' (h : IsAccessible H) {L : Subgroup H} (hl : IsAccessible L) :
    IsAccessible (L.map H.subtype) := by
  have : CompactSpace H := h.isClosed.isClosedEmbedding_subtypeVal.compactSpace
  refine isAccessible_iff_subnormal_images.mpr
    ⟨h.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ hl.isClosed, fun U ↦ ?_⟩
  let q := quotientProj U
  let r : H →ₜ* (H.map q.toMonoidHom) :=
    ⟨q.toMonoidHom.subgroupMap H, (q.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  have hr : Function.Surjective r := q.toMonoidHom.subgroupMap_surjective H
  have hs := (hl.isSubnormal_map r hr).trans' (h.isSubnormal_quotient U)
  rw [map_map] at hs ⊢
  exact hs

/-- Transitivity for two subgroups of a common ambient group. -/
theorem IsAccessible.trans {L : Subgroup G} (h : IsAccessible H)
    (hle : L ≤ H) (hl : IsAccessible (L.subgroupOf H)) : IsAccessible L := by
  have hw := h.trans' hl
  rw [subgroupOf_map_subtype, inf_of_le_left hle] at hw
  exact hw

/-- For nested subgroups, an accessible intermediate group can be
adjoined or removed when testing accessibility. -/
theorem IsAccessible.subgroupOf_iff {L : Subgroup G} (h : IsAccessible H) (hle : L ≤ H) :
    IsAccessible (L.subgroupOf H) ↔ IsAccessible L :=
  ⟨h.trans hle, fun hl ↦ hl.subgroupOf H⟩

end ProCGroups.NormalSubgroups
