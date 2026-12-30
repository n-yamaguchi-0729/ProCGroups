/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ProP.FinitePresentationExistence
public import Nyll.GaloisCohomology.ProP.RelationRankH2
public import Nyll.ProCGroups.ProP.Presentation.GeneratorRank

/-!
# Constructing an actual free pro-p source from vanishing H²

The existing construction of finite minimal presentations and the equality between relation
rank and H² dimension give a presentation with no relators. Its actual quotient homomorphism
is a topological group isomorphism. This supplies the free source itself, with its rank,
rather than assuming one.

This is a generic group theorem. Vanishing of continuous H² for the actual maximal pro-p
group of an open curve remains a separate geometric input; the field-level Tsen theorem
alone is not such an input.
-/

@[expose] public section

noncomputable section

namespace ClassFieldTower.ProP

open ProCGroups ProCGroups.FreeProC ProCGroups.Presentations
open ProCGroups.FiniteGeneration ClassFieldTower.Cohomology

universe u

variable {p : ℕ} [Fact p.Prime]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- No displayed relators means that the actual presentation quotient has trivial kernel. -/
theorem FiniteProPPresentation.quotient_injective_of_no_relators
    {d : ℕ}
    {sourceData : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u}
      (FiniteGroupClass.pGroup p)}
    (P : FiniteProPPresentation p d 0 sourceData G) :
    Function.Injective P.quotient := by
  apply P.quotient.toMonoidHom.ker_eq_bot_iff.mp
  rw [P.kernel_eq_closedNormalClosure]
  apply le_antisymm _ bot_le
  apply closedNormalClosure_le_closed_normal
    (N := (⊥ : Subgroup sourceData.carrier))
  · simpa only [Subgroup.coe_bot] using
      (isClosed_singleton : IsClosed ({1} : Set sourceData.carrier))
  · rintro _ ⟨i, _⟩
    exact Fin.elim0 i

/-- The actual quotient map of a zero-relator presentation is a continuous equivalence. -/
noncomputable def FiniteProPPresentation.sourceContinuousMulEquivOfNoRelators
    {d : ℕ}
    {sourceData : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u}
      (FiniteGroupClass.pGroup p)}
    (P : FiniteProPPresentation p d 0 sourceData G) : sourceData.carrier ≃ₜ* G :=
  ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2
    P.quotient.toMonoidHom P.quotient.continuous_toFun
    ⟨P.quotient_injective_of_no_relators, P.quotient_surjective⟩

/-- Vanishing continuous H² constructs an actual finite free pro-p source and its
topological identification with the original group. Its basis has precisely the original
group's generator rank. -/
theorem exists_freeProPSource_of_continuous_h2_eq_zero
    (hG : ProC.HasPGroupOpenNormalBasis p G)
    (hfg : TopologicallyFinitelyGenerated G)
    (hzero : ∀ a : continuousCohomologyZModPLifted p G 2, a = 0) :
    ∃ sourceData : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u}
        (FiniteGroupClass.pGroup p),
      Cardinal.mk sourceData.basis = topologicalGeneratorRank G ∧
        Nonempty (sourceData.carrier ≃ₜ* G) := by
  let : Subsingleton (continuousCohomologyZModPLifted p G 2) :=
    ⟨fun a b => (hzero a).trans (hzero b).symm⟩
  let : FiniteDimensional (ZMod p) (continuousCohomologyZModPLifted p G 2) :=
    Module.Finite.of_finite
  have hP : HasFiniteMinimalPresentation p G :=
    hasFiniteMinimalPresentation_of_finiteDimensional_h2 hG hfg
  have hrel : minimalRelationRank p G hP = 0 := by
    rw [minimalRelationRank_eq_h2Rank, h2Rank]
    exact Module.finrank_zero_of_subsingleton
  have hex := exists_presentation_relationCard_eq_minimal hP
  rw [hrel] at hex
  obtain ⟨sourceData, d, P, hminimal⟩ := hex
  refine ⟨sourceData, ?_, ⟨P.sourceContinuousMulEquivOfNoRelators⟩⟩
  rw [P.basisCard, P.target_topologicalGeneratorRank_eq hminimal]

end ClassFieldTower.ProP
