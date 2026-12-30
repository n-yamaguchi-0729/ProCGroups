/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.LocalWeight.ConvergentGeneratorRank
public import Nyll.ProCGroups.LocalWeight.CosetWeight
public import Nyll.ProCGroups.LocalWeight.ClosedNormalDataAndTransfiniteSeries
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Rank and local weight in infinite profinite groups

The local weight is the larger of the convergent generator rank and the
countable cardinal. A continuous injection of the underlying spaces
bounds the local weights, even when it is not a homomorphism.
-/

@[expose] public section

namespace ProCGroups.LocalWeight

open Generation ProC Set
open scoped Cardinal

universe u

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]

/-- Exact local weight of an infinite group in terms of the least size
of a generating set converging to the identity. -/
theorem localWeight_eq_max_rank [Infinite G] {m : Cardinal.{u}}
    (hm : convergentGeneratorRank G = some m) : localWeight G = max m ℵ₀ := by
  rcases le_total ℵ₀ m with h | h
  · rw [max_eq_left h]
    exact (convergentGeneratorRank_eq_localWeight hm h).symm
  rw [max_eq_right h]
  refine le_antisymm ?_ (aleph0_le_localWeight_of_infinite_profiniteGroup G)
  obtain ⟨U, _, hu⟩ := (convergentGeneratorRank_le_aleph0_iff hm).mp h
  let f (n : ℕ) : Set G := (U n : Subgroup G)
  have hb : IsNeighborhoodBasisAt G 1 (range f) := by
    constructor
    · rintro _ ⟨n, rfl⟩
      exact ⟨openNormalSubgroup_isOpen (U n), (U n).one_mem'⟩
    · intro W hW h1
      obtain ⟨n, hn⟩ := hu W hW h1
      exact ⟨f n, ⟨n, rfl⟩, hn⟩
  exact (localWeightAt_le_familyCardinal_of_basis G hb).trans
    (Cardinal.mk_le_aleph0_iff.mpr (countable_range f))

/-- A continuous injection suffices for the comparison, without
requiring any compatibility with the operations. -/
theorem localWeight_le_of_injection [Infinite G] {f : G → H}
    (hc : Continuous f) (hi : Function.Injective f) : localWeight G ≤ localWeight H := by
  have := Infinite.of_injective f hi
  have h := hc.isClosedEmbedding hi
  obtain ⟨ha, hb⟩ := localWeight_eq_weight_and_weight_eq_rho_of_infinite_profiniteGroup G
  obtain ⟨hs, ht⟩ := localWeight_eq_weight_and_weight_eq_rho_of_infinite_profiniteGroup H
  rw [ha, hb, hs, ht, rho_eq_of_homeomorph G _ h.isEmbedding.toHomeomorph]
  exact rho_subtype_le_rho_of_closed H h.isClosed_range

/-- A closed normal subgroup containing a copy of a space mapping onto
the quotient already has the full local weight. -/
theorem localWeight_eq_of_quotient_and_injection [Infinite G]
    (N : Subgroup H) [N.Normal] (hn : IsClosed (N : Set H))
    (q : G →ₜ* (H ⧸ N)) (hq : Function.Surjective q)
    {f : G → N} (hc : Continuous f) (hi : Function.Injective f) :
    localWeight N = localWeight H := by
  have := Infinite.of_injective f hi
  have : CompactSpace N := hn.isClosedEmbedding_subtypeVal.compactSpace
  have : IsClosed (N : Set H) := hn
  have hw := localWeightAt_image_le_of_continuous_open (x := 1) (f := q) q.continuous
    (ContinuousMonoidHom.isOpenMap_of_surjective_compact_t2 q hq)
  rw [map_one] at hw
  have hle : localWeight (H ⧸ N) ≤ localWeight N :=
    hw.trans (localWeight_le_of_injection hc hi)
  let L : ClosedNormalSubgroupData H := ⟨⟨N, hn⟩, inferInstanceAs N.Normal⟩
  have he : localWeight H = localWeight N + quotientLocalWeight H N :=
    localWeight_split_over_closedNormalSubgroup H L (Or.inl (inferInstanceAs (Infinite N)))
  rw [he, quotientLocalWeight_eq_localWeight, Cardinal.add_eq_max
    (aleph0_le_localWeight_of_infinite_profiniteGroup N), max_eq_left hle]

end ProCGroups.LocalWeight
