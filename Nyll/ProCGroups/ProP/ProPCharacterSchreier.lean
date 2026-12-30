/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.ProPConverseSchreier
public import Nyll.ProCGroups.ProP.ProPCharacterRank

/-!
# Free pro-p sources from actual finite character counts

The exact cardinality of the continuous prime characters determines the generator rank and
supplies finite generation. Applying this to the group and each open normal subgroup gives
the converse Schreier criterion in the form supplied by geometric finite-H¹ calculations.
-/

@[expose] public section

noncomputable section

namespace ClassFieldTower.ProP

open ProCGroups ProCGroups.FreeProC ProCGroups.FiniteGeneration

universe u

variable {p : ℕ} [Fact p.Prime]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

local instance : Module (ZMod p) (ContinuousH1ZMod (p := p) (G := G)) :=
  continuousH1ZModModule

/-- Exactly p^d prime characters give generator rank d, with no finite-generation input. -/
theorem topologicalGeneratorRank_eq_of_prime_character_card
    (hG : ProC.HasPGroupOpenNormalBasis p G) (d : ℕ)
    (hc : Nat.card (G →ₜ* Multiplicative (ZMod p)) = p ^ d) :
    topologicalGeneratorRank G = d := by
  let : Finite (G →ₜ* Multiplicative (ZMod p)) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hfg := topologicallyFinitelyGenerated_of_finite_characters hG
  let : Finite (ContinuousH1ZMod (p := p) (G := G)) :=
    Finite.of_equiv (G →ₜ* Multiplicative (ZMod p)) h1CharacterEquiv.symm
  rw [topologicalGeneratorRank_eq_finrank_continuousH1 hG hfg]
  have hn := Module.natCard_eq_pow_finrank
    (K := ZMod p) (V := ContinuousH1ZMod (p := p) (G := G))
  rw [Nat.card_congr h1CharacterEquiv, hc, Nat.card_zmod] at hn
  exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le hn).symm

/-- Prime-character Schreier counts on the actual group and its open normal subgroups
construct a free pro-p source of the displayed rank. -/
theorem exists_freeProPSource_of_openNormal_prime_character_card
    (hG : ProC.HasPGroupOpenNormalBasis p G) (d : ℕ)
    (hc : Nat.card (G →ₜ* Multiplicative (ZMod p)) = p ^ d)
    (hcover : ∀ U : OpenNormalSubgroup G,
      Nat.card (U.toSubgroup →ₜ* Multiplicative (ZMod p)) =
        p ^ _root_.ReidemeisterSchreier.Schreier.rankTransform d U.toSubgroup.index) :
    ∃ sourceData : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u}
        (FiniteGroupClass.pGroup p),
      Cardinal.mk sourceData.basis = d ∧ Nonempty (sourceData.carrier ≃ₜ* G) := by
  let : Finite (G →ₜ* Multiplicative (ZMod p)) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hfg := topologicallyFinitelyGenerated_of_finite_characters hG
  have hr := topologicalGeneratorRank_eq_of_prime_character_card hG d hc
  have hschreier (U : OpenNormalSubgroup G) :
      topologicalGeneratorRank U.toSubgroup =
        _root_.ReidemeisterSchreier.Schreier.rankTransform (topologicalGeneratorRank G)
          U.toSubgroup.index := by
    let : CompactSpace U.toSubgroup :=
      isCompact_iff_compactSpace.mp U.toOpenSubgroup.isClosed.isCompact
    have hU : ProC.HasPGroupOpenNormalBasis p U.toSubgroup :=
      ProC.HasOpenNormalBasisInClass.of_isClosed_subgroup
        (FiniteGroupClass.pGroup_formation p).isomClosed
        (FiniteGroupClass.pGroup_hereditary p).subgroupClosed hG _ U.toOpenSubgroup.isClosed
    rw [hr]
    exact topologicalGeneratorRank_eq_of_prime_character_card hU _ (hcover U)
  obtain ⟨sourceData, hcard, e⟩ :=
    exists_freeProPSource_of_openNormal_schreier_generatorRank hG hfg hschreier
  refine ⟨sourceData, ?_, e⟩
  rw [hr] at hcard
  exact hcard

end ClassFieldTower.ProP
