/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
public import Nyll.ProCGroups.Order.PrimeToIndex
public import Nyll.GaloisCohomology.Dimension.Equivalence
public import Nyll.GaloisCohomology.Dimension.OpenEquality
public import Nyll.GaloisCohomology.Dimension.PrimeToIndexDimension

/-!
# Dimension of a closed subgroup with finite p-part of its index

Factor the inclusion through an open overgroup on which the lower index
is prime to p. This separates the two different reasons for equality of
cohomological dimensions in Ribes–Zalesskii, Theorem 7.3.1.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

open ProCGroups

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable {p : ℕ} (hp : p.Prime) (H : Subgroup G) (hH : IsClosed (H : Set G))
  (hi : supernaturalIndex H ⟨p, hp⟩ ≠ ⊤) (hd : pDimension G p ≠ ⊤)

include hH hi hd

/-- Ribes–Zalesskii, Theorem 7.3.1 (2) for ordinary p-dimension. -/
theorem pDimension_eq_of_finite_index_exponent : pDimension G p = pDimension H p := by
  obtain ⟨U, ho, hle, hu⟩ := exists_open_overgroup_primeToIndex H hp hi
  have : CompactSpace U := (U.isClosed_of_isOpen ho).isClosedEmbedding_subtypeVal.compactSpace
  have hc : IsClosed (H.subgroupOf U : Set U) := hH.preimage continuous_subtypeVal
  exact (pDimension_open_eq_of_finite hp U ho hd).trans
    ((pDimension_eq_of_primeToIndex hp (H.subgroupOf U) hc hu).trans
      (pDimension_congr (Subgroup.subgroupOfContinuousMulEquivOfLe hle) p))

/-- Strict p-dimension agrees under the same bound on ordinary p-dimension. -/
theorem strictPDimension_eq_of_finite_index_exponent :
    strictPDimension G p = strictPDimension H p := by
  obtain ⟨U, ho, hle, hu⟩ := exists_open_overgroup_primeToIndex H hp hi
  have : CompactSpace U := (U.isClosed_of_isOpen ho).isClosedEmbedding_subtypeVal.compactSpace
  have hc : IsClosed (H.subgroupOf U : Set U) := hH.preimage continuous_subtypeVal
  exact (strictPDimension_open_eq_of_finite hp U ho hd).trans
    ((strictPDimension_eq_of_primeToIndex hp (H.subgroupOf U) hc hu).trans
      (strictPDimension_congr (Subgroup.subgroupOfContinuousMulEquivOfLe hle) p))

end ContinuousCohomology
