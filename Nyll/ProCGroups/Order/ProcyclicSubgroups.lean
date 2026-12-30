/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.ProcyclicIndex
public import Nyll.ProCGroups.Order.SupernaturalDivisors
public import Nyll.ProCGroups.Order.OrderLimits

/-!
# Closed subgroups of procyclic groups and divisors

The index map identifies the closed subgroups, in reverse inclusion order,
with all supernatural divisors of the group order. This generalizes the
uniqueness assertions in Ribes–Zalesskii, Proposition 2.7.1(b) and
Theorem 2.7.2(b).
-/

@[expose] public section

namespace ProCGroups.ProC.HasCyclicOpenNormalBasis

open Supernatural

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Each divisor of the order of a procyclic group occurs as the
supernatural index of a unique closed subgroup. -/
theorem existsUnique_closed_index (hG : HasCyclicOpenNormalBasis G)
    {n : Supernatural} (hd : n ≤ supernaturalOrder G) :
    ∃! H : Subgroup G, IsClosed (H : Set G) ∧ supernaturalIndex H = n := by
  have h (m : FiniteDivisor n) := hG.exists_open_index m.property.1 (m.property.2.trans hd)
  choose K ho hi using h
  have hc (m) := (K m).isClosed_of_isOpen (ho m)
  have hdir : Directed (· ≥ ·) K := by
    intro a b
    obtain ⟨c, ha, hb⟩ := directed_finiteDivisors n a b
    refine ⟨c, (hG.open_le_iff_index_dvd (ho c) (ho a)).mpr ?_,
      (hG.open_le_iff_index_dvd (ho c) (ho b)).mpr ?_⟩
    · rwa [hi, hi]
    · rwa [hi, hi]
  have hclosed : IsClosed (↑(iInf K) : Set G) := by
    rw [Subgroup.coe_iInf]
    exact isClosed_iInter hc
  have he : supernaturalIndex (iInf K) = n := by
    rw [supernaturalIndex_iInf hc hdir]
    refine Eq.trans (iSup_congr fun m ↦ ?_) (iSup_ofNat_finiteDivisors n)
    rw [supernaturalIndex_of_isOpen (ho m), hi]
  exact ⟨iInf K, ⟨hclosed, he⟩, fun _ hH ↦
    (hG.eq_iff_supernaturalIndex_eq hH.1 hclosed).mpr (hH.2.trans he.symm)⟩

/-- Index is an order-reversing bijection from the closed subgroups of a
procyclic profinite group onto the supernatural divisors of its order. -/
noncomputable def closedSubgroupOrderIso (hG : HasCyclicOpenNormalBasis G) :
    ClosedSubgroup G ≃o (Set.Iic (supernaturalOrder G))ᵒᵈ := by
  let f : ClosedSubgroup G ↪o (Set.Iic (supernaturalOrder G))ᵒᵈ :=
    { toFun H := OrderDual.toDual ⟨supernaturalIndex H.toSubgroup, supernaturalIndex_le_order _⟩
      inj' := fun H K h ↦ ClosedSubgroup.toSubgroup_injective
        ((hG.eq_iff_supernaturalIndex_eq H.isClosed' K.isClosed').mpr
          (congrArg (fun x ↦ (OrderDual.ofDual x).val) h))
      map_rel_iff' := fun {H K} ↦ (hG.le_iff_supernaturalIndex_le
        (H := H.toSubgroup) (K := K.toSubgroup) K.isClosed').symm }
  refine OrderIso.ofSurjective f fun n ↦ ?_
  obtain ⟨H, ⟨hc, he⟩, _⟩ := hG.existsUnique_closed_index (OrderDual.ofDual n).property
  exact ⟨⟨H, hc⟩, OrderDual.ofDual.injective (Subtype.ext he)⟩

/-- The order isomorphism sends a closed subgroup to its supernatural index. -/
theorem closedSubgroupOrderIso_apply (hG : HasCyclicOpenNormalBasis G)
    (H : ClosedSubgroup G) :
    (OrderDual.ofDual (hG.closedSubgroupOrderIso H)).val = supernaturalIndex H.toSubgroup :=
  rfl

end ProCGroups.ProC.HasCyclicOpenNormalBasis
