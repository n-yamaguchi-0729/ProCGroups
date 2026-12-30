/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.IndexTower
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Supernatural orders under continuous homomorphisms

Open surjections identify the index of a subgroup containing the kernel
with the index of its image. This gives the formula for exact sequences
and invariance under topological group isomorphism.
-/

@[expose] public section

namespace ProCGroups

open ProC ProC.OpenNormalSubgroup Supernatural

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [CompactSpace G] [CompactSpace H]

/-- The index of a subgroup image under a continuous surjection divides
the index of the original subgroup. -/
theorem supernaturalIndex_map_le (f : G →ₜ* H) (hf : Function.Surjective f) (K : Subgroup G) :
    supernaturalIndex (K.map f.toMonoidHom) ≤ supernaturalIndex K := by
  rw [supernaturalIndex_eq_iSup_open]
  refine iSup_le fun L ↦ ?_
  rw [← L.val.index_comap_of_surjective (show Function.Surjective f.toMonoidHom from hf)]
  exact ofNat_index_le_supernaturalIndex (L.property.1.preimage f.continuous)
    (Subgroup.map_le_iff_le_comap.mp L.property.2)

/-- An open epimorphism preserves indices of subgroups containing its kernel. -/
theorem supernaturalIndex_map_eq (f : G →ₜ* H) (hf : Function.Surjective f) (ho : IsOpenMap f)
    {K : Subgroup G} (h : f.toMonoidHom.ker ≤ K) :
    supernaturalIndex (K.map f.toMonoidHom) = supernaturalIndex K := by
  refine le_antisymm (supernaturalIndex_map_le f hf K) ?_
  rw [supernaturalIndex_eq_iSup_open K]
  refine iSup_le fun L ↦ ?_
  rw [← L.val.index_map_eq (show Function.Surjective f.toMonoidHom from hf)
    (h.trans L.property.2)]
  exact ofNat_index_le_supernaturalIndex (ho _ L.property.1) (Subgroup.map_mono L.property.2)

/-- The order of any continuous quotient divides the order of the source. -/
theorem supernaturalOrder_le_of_surjective (f : G →ₜ* H) (hf : Function.Surjective f) :
    supernaturalOrder H ≤ supernaturalOrder G := by
  have h := supernaturalIndex_map_le f hf ⊥
  rw [Subgroup.map_bot] at h
  exact h

/-- Topological isomorphisms preserve supernatural orders. -/
theorem supernaturalOrder_congr (e : G ≃ₜ* H) : supernaturalOrder G = supernaturalOrder H :=
  le_antisymm
    (supernaturalOrder_le_of_surjective ⟨e.symm.toMonoidHom, e.symm.continuous⟩ e.symm.surjective)
    (supernaturalOrder_le_of_surjective ⟨e.toMonoidHom, e.continuous⟩ e.surjective)

/-- The order of a quotient by a normal subgroup equals its index. -/
theorem supernaturalOrder_quotient (K : Subgroup G) [K.Normal] :
    supernaturalOrder (G ⧸ K) = supernaturalIndex K := by
  let q := ContinuousMonoidHom.quotientMk K
  have hk : q.toMonoidHom.ker = K := QuotientGroup.ker_mk' _
  have h := supernaturalIndex_map_eq q (QuotientGroup.mk'_surjective K)
    QuotientGroup.isOpenMap_coe hk.le
  rw [(K.map_eq_bot_iff).mpr hk.ge] at h
  exact h

/-- A continuous epimorphism between profinite groups identifies the index
of the kernel with the order of its target. -/
theorem supernaturalIndex_ker [T2Space H] (f : G →ₜ* H) (hf : Function.Surjective f) :
    supernaturalIndex f.toMonoidHom.ker = supernaturalOrder H := by
  have h := supernaturalIndex_map_eq f hf
    (ContinuousMonoidHom.isOpenMap_of_surjective_compact_t2 f hf) le_rfl
  rw [(_root_.Subgroup.map_eq_bot_iff _).mpr le_rfl] at h
  exact h.symm

/-- The order of a profinite extension is the product of the orders of
the quotient and the kernel. -/
theorem supernaturalOrder_eq_add_ker [T2Space H] [TotallyDisconnectedSpace G]
    (f : G →ₜ* H) (hf : Function.Surjective f) :
    supernaturalOrder G = supernaturalOrder H + supernaturalOrder f.toMonoidHom.ker := by
  rw [supernaturalOrder_eq_index_add_order f.toMonoidHom.ker, supernaturalIndex_ker f hf]

end ProCGroups
