/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.ProcyclicSubgroups
public import Nyll.ProCGroups.Order.IndexTower

/-!
# The order of a closed subgroup of a procyclic group

In each prime coordinate, subtracting the index exponent recovers the
subgroup order exponent, with infinity minus infinity interpreted as zero.
The key point is that an infinite index exponent forces the corresponding
prime to be absent from the subgroup order. Otherwise a further subgroup
of index that prime would contradict uniqueness.
-/

@[expose] public section

namespace ProCGroups.ProC.HasCyclicOpenNormalBasis

open Supernatural

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] {H : Subgroup G}

/-- An infinite exponent in the index of a closed subgroup of a procyclic
group rules out that prime in the order of the subgroup. -/
theorem order_eq_zero_of_index_eq_top (hG : HasCyclicOpenNormalBasis G)
    (hc : IsClosed (H : Set G)) {p : Nat.Primes} (ht : supernaturalIndex H p = ⊤) :
    supernaturalOrder H p = 0 := by
  by_contra hn
  have : CompactSpace H := isCompact_iff_compactSpace.mp hc.isCompact
  have hd : ofNat (p.val ^ 1) ≤ supernaturalOrder H := by
    rw [ofNat_prime_pow, primePower_le_iff, ENat.natCast_one]
    exact Order.one_le_iff_ne_zero.mpr hn
  obtain ⟨K, ho, hi⟩ := (hG.of_isClosed hc).exists_open_index
    (pow_ne_zero _ p.property.ne_zero) hd
  have hK : IsClosed (↑(K.map H.subtype) : Set G) := by
    rw [Subgroup.coe_map]
    exact hc.isClosedEmbedding_subtypeVal.isClosedMap _ (K.isClosed_of_isOpen ho)
  have hsub : (K.map H.subtype).subgroupOf H = K :=
    Subgroup.comap_map_eq_self_of_injective H.subtype_injective _
  have he : K.map H.subtype = H := by
    apply (hG.eq_iff_supernaturalIndex_eq hK hc).mpr
    rw [supernaturalIndex_tower (Subgroup.map_subtype_le K), hsub, supernaturalIndex_of_isOpen ho,
      hi, ofNat_prime_pow]
    funext q
    rw [Pi.add_apply]
    by_cases hq : q = p
    · rw [hq, ht, top_add]
    · rw [primePower_of_ne hq, add_zero]
  rw [he, Subgroup.subgroupOf_self] at hsub
  rw [← hsub, Subgroup.index_top, pow_one] at hi
  exact p.property.ne_one hi.symm

/-- The order of a closed subgroup of a procyclic profinite group is given
by truncated subtraction of prime exponents. -/
theorem subgroup_order_eq_sub_index (hG : HasCyclicOpenNormalBasis G)
    (hc : IsClosed (H : Set G)) :
    supernaturalOrder H = supernaturalOrder G - supernaturalIndex H := by
  funext p
  have h := congrFun (supernaturalOrder_eq_index_add_order H) p
  rw [Pi.add_apply] at h
  rw [Pi.sub_apply]
  by_cases ht : supernaturalIndex H p = ⊤
  · rw [hG.order_eq_zero_of_index_eq_top hc ht, ht, tsub_eq_zero_of_le le_top]
  exact le_antisymm (ENat.le_sub_of_add_le_left ht h.ge) (tsub_le_iff_left.mpr h.le)

end ProCGroups.ProC.HasCyclicOpenNormalBasis
