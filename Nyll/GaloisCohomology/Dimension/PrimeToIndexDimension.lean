/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.PrimeToIndex
public import Nyll.GaloisCohomology.Dimension.DimensionZero

/-!
# Equality of dimensions at index prime to p

In both the ordinary and the strict case the reverse inequality follows
by detecting primary torsion on the subgroup. The case of the trivial
subgroup identifies the primes of strict dimension zero.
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
  (hi : p ∉ (supernaturalIndex H).primeSupport)

include hp hH hi in
/-- Ribes–Zalesskii, Theorem 7.3.1 (1), ordinary p-dimension. -/
theorem pDimension_eq_of_primeToIndex : pDimension G p = pDimension H p := by
  refine le_antisymm ((pDimension_le_iff G p _).mpr ?_) (pDimension_closedSubgroup_le H hH p)
  rintro (_ | n) hn A _ hA ht
  · rw [Nat.cast_zero] at hn
    exact (not_lt_of_ge zero_le hn).elim
  · have : DiscreteTopology (res H.subtype A) := inferInstanceAs (DiscreteTopology A)
    apply primaryComponent_eq_bot_of_primeToIndex hp H hH hi A hA n
    exact (pDimension_le_iff H p _).mp le_rfl _ hn (res H.subtype A)
      (hA.comp (continuous_subtypeVal.prodMap continuous_id)) ht

include hp hH hi in
/-- Ribes–Zalesskii, Theorem 7.3.1 (1), strict p-dimension. -/
theorem strictPDimension_eq_of_primeToIndex :
    strictPDimension G p = strictPDimension H p := by
  refine le_antisymm ((strictPDimension_le_iff G p _).mpr ?_)
    (strictPDimension_closedSubgroup_le H hH p)
  rintro (_ | n) hn A _ hA
  · rw [Nat.cast_zero] at hn
    exact (not_lt_of_ge zero_le hn).elim
  · have : DiscreteTopology (res H.subtype A) := inferInstanceAs (DiscreteTopology A)
    apply primaryComponent_eq_bot_of_primeToIndex hp H hH hi A hA n
    exact (strictPDimension_le_iff H p _).mp le_rfl _ hn (res H.subtype A)
      (hA.comp (continuous_subtypeVal.prodMap continuous_id))

variable [Fact p.Prime]

/-- Strict dimension zero is also detected by the supernatural order. -/
theorem strictPDimension_eq_zero_iff :
    strictPDimension G p = 0 ↔ p ∉ (supernaturalOrder G).primeSupport := by
  refine ⟨fun h ↦ pDimension_eq_zero_iff.mp
    (le_antisymm ((pDimension_le_strictPDimension G p).trans h.le) zero_le), ?_⟩
  intro h
  have hc : IsClosed ((⊥ : Subgroup G) : Set G) := isClosed_singleton
  rw [strictPDimension_eq_of_primeToIndex (Fact.out : p.Prime) ⊥ hc h]
  have : CompactSpace (⊥ : Subgroup G) := hc.isClosedEmbedding_subtypeVal.compactSpace
  apply le_antisymm _ zero_le
  apply (strictPDimension_le_iff _ p _).mpr
  rintro (_ | n) hn A _ _
  · rw [Nat.cast_zero] at hn
    exact (lt_irrefl _ hn).elim
  · exact primaryComponent_eq_bot_iff.mpr fun x _ ↦ eq_zero_of_subsingleton_group A n x

end ContinuousCohomology
