/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Lifting.ProblemCriteria
public import Nyll.ProCGroups.FreeProC.RankCriteria.GeneratorSolutions

/-!
# Embedding problems with bounds on both generator ranks
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

open Generation FiniteGeneration
open scoped Cardinal

/-- Every embedding problem in the class with both convergent
generator ranks at most `κ` has a proper solution. For profinite
groups the ranks here are always defined. -/
def HasRankBoundedLiftingProperty (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (E : EpimorphismClass.{u}) (κ : Cardinal.{u}) : Prop :=
  ∀ P : TopologicalEmbeddingProblem G, P.InClass E →
    convergentGeneratorRank P.B ≤ some κ → convergentGeneratorRank P.A ≤ some κ →
      Nonempty P.ProperSolution

variable {κ : Cardinal.{u}} {E : EpimorphismClass.{u}}

/-- The same lifting property expressed for a fixed epimorphism with
the two rank bounds. -/
theorem HasRankBoundedLiftingProperty.hasProperLifts
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (h : HasRankBoundedLiftingProperty G E κ)
    {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    {α : A →ₜ* B} (hα : Function.Surjective α) (he : E.Mem α)
    (hb : convergentGeneratorRank B ≤ some κ) (ha : convergentGeneratorRank A ≤ some κ) :
    HasProperLifts G α := by
  intro φ hφ
  let P : TopologicalEmbeddingProblem G := ⟨TopGrp.of A, TopGrp.of B, α, hα, φ, hφ⟩
  obtain ⟨ψ⟩ := h P ⟨inferInstance, inferInstance, inferInstance, inferInstance, he⟩ hb ha
  exact ⟨ψ.val, ψ.property⟩

variable {C : FiniteGroupClass.{u}}
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- Free groups of finite rank satisfy the bounded lifting test. -/
theorem IsFreeOfRank.hasRankBoundedLiftingProperty (h : IsFreeOfRank C G κ)
    (hκ : κ < ℵ₀) : HasRankBoundedLiftingProperty G (.proC C) κ := by
  obtain ⟨X, rfl, ι, hι⟩ := h
  have : Finite X := Cardinal.mk_lt_aleph0_iff.mp hκ
  rintro P ⟨_, _, _, _, he⟩ _ ha
  obtain ⟨ψ, hs, hp⟩ :=
    hι.hasProperLifts_of_finite_basis he.1 P.α P.surjective_α ha P.φ P.surjective_φ
  exact ⟨⟨ψ, hs, hp⟩⟩

end ProCGroups.FreeProC.Characterization
