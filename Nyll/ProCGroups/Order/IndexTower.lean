/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.SupernaturalIndex
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.BasisAtOne

/-!
# Multiplicativity of supernatural indices

The neighborhoods induced by the ambient group suffice for both factors
in the tower formula. The two finite indices then increase together
under refinement, so the sum of the suprema is the supremum of the sums.
-/

@[expose] public section

namespace ProCGroups

open ProC ProC.OpenNormalSubgroup Supernatural

variable {G : Type*} [Group G] {H K : Subgroup G}

/-- The modular law for a normal subgroup, written inside the intermediate
subgroup of a tower. -/
private theorem subgroupOf_sup_normal (h : K ≤ H) (U : Subgroup G) [U.Normal] :
    (K ⊔ U).subgroupOf H = K.subgroupOf H ⊔ U.subgroupOf H := by
  refine le_antisymm ?_ (sup_le (Subgroup.comap_mono le_sup_left)
    (Subgroup.comap_mono le_sup_right))
  intro x hx
  obtain ⟨y, hy, z, hz, he⟩ :=
    Subgroup.mem_sup_of_normal_right.mp (show x.val ∈ K ⊔ U from hx)
  have hzh : z ∈ H := by
    have hh := H.mul_mem (H.inv_mem (h hy)) x.property
    rw [← he, inv_mul_cancel_left] at hh
    exact hh
  exact Subgroup.mem_sup_of_normal_right.mpr
    ⟨⟨y, h hy⟩, hy, ⟨z, hzh⟩, hz, Subtype.ext he⟩

variable [TopologicalSpace G]

/-- The finite tower formula expressed using a single ambient quotient. -/
private theorem index_sup_openNormal (h : K ≤ H) (U : OpenNormalSubgroup G) :
    (K ⊔ (U : Subgroup G)).index =
      (H ⊔ (U : Subgroup G)).index * (K ⊔ (U : Subgroup G)).relIndex H := by
  let q := (quotientProj U).toMonoidHom
  have he := Subgroup.relIndex_comap (K.map q) q H
  rw [Subgroup.comap_map_eq, show q.ker = (U : Subgroup G) from QuotientGroup.ker_mk' _] at he
  rw [← index_map_quotientProj K U, ← index_map_quotientProj H U, he, mul_comm]
  exact (Subgroup.relIndex_mul_index (Subgroup.map_mono h)).symm

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- The index inside a subgroup may be computed using only neighborhoods
induced from the ambient profinite group. -/
theorem supernaturalIndex_subgroupOf (h : K ≤ H) :
    supernaturalIndex (K.subgroupOf H) =
      ⨆ U : OpenNormalSubgroup G, ofNat ((K ⊔ (U : Subgroup G)).relIndex H) := by
  let N (U : OpenNormalSubgroup G) :=
    OpenNormalSubgroup.comap H.subtype continuous_subtypeVal U
  have hcof (V : OpenNormalSubgroup H) : ∃ U, N U ≤ V := by
    obtain ⟨O, ho, he⟩ := isOpen_induced_iff.mp (openNormalSubgroup_isOpen V)
    have h1 : (1 : H) ∈ H.subtype ⁻¹' O := by
      rw [show H.subtype ⁻¹' O = ((V : Subgroup H) : Set H) from he]
      exact Subgroup.one_mem _
    obtain ⟨U, hu⟩ := exists_openNormalSubgroup_sub_open_nhds_of_one ho
      (show (1 : G) ∈ O from h1)
    exact ⟨U, fun x hx ↦ (show x ∈ ((V : Subgroup H) : Set H) from
      he ▸ (show x ∈ H.subtype ⁻¹' O from hu hx))⟩
  rw [supernaturalIndex_eq_iSup_of_cofinal _ N hcof]
  apply iSup_congr
  intro U
  rw [index_map_quotientProj, Subgroup.relIndex, subgroupOf_sup_normal h]
  rfl

/-- **Ribes–Zalesskii, Proposition 2.3.2(d).** Indices multiply in towers.
Addition of exponent vectors represents multiplication. -/
theorem supernaturalIndex_tower (h : K ≤ H) :
    supernaturalIndex K = supernaturalIndex H + supernaturalIndex (K.subgroupOf H) := by
  rw [supernaturalIndex_subgroupOf h]
  unfold supernaturalIndex
  refine Eq.trans ?_ (Supernatural.iSup_add_iSup ?_).symm
  · apply iSup_congr
    intro U
    rw [index_sup_openNormal h, ofNat_mul]
  · intro U V
    have hu : ((U ⊓ V : OpenNormalSubgroup G) : Subgroup G) ≤ (U : Subgroup G) :=
      show (U : Subgroup G) ⊓ V ≤ U from inf_le_left
    have hv : ((U ⊓ V : OpenNormalSubgroup G) : Subgroup G) ≤ (V : Subgroup G) :=
      show (U : Subgroup G) ⊓ V ≤ V from inf_le_right
    exact ⟨U ⊓ V, ofNat_le_ofNat.mpr (Subgroup.index_dvd_of_le (sup_le_sup_left hu H)),
      ofNat_le_ofNat.mpr (Subgroup.relIndex_dvd_of_le_left H (sup_le_sup_left hv K))⟩

/-- The order of a profinite group is the product of the index and the
order of any closed subgroup. -/
theorem supernaturalOrder_eq_index_add_order (H : Subgroup G) :
    supernaturalOrder G = supernaturalIndex H + supernaturalOrder H := by
  have he := supernaturalIndex_tower (show (⊥ : Subgroup G) ≤ H from bot_le)
  rw [Subgroup.bot_subgroupOf] at he
  exact he

/-- The order of every subgroup divides the order of the ambient group. -/
theorem supernaturalOrder_subgroup_le (H : Subgroup G) :
    supernaturalOrder H ≤ supernaturalOrder G := by
  rw [supernaturalOrder_eq_index_add_order H]
  exact le_add_self

end ProCGroups
