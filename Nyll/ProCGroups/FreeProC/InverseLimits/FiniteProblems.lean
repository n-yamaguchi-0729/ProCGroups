/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.InverseLimits.FreeStageFactors
public import Nyll.ProCGroups.FreeProC.InverseLimits.FiniteCoverLifting
public import Nyll.ProCGroups.FreeProC.RankCriteria.CountableRank

/-!
# Solving finite problems over inverse limits of free groups
-/

@[expose] public section

namespace ProCGroups.InverseSystems.InverseSystem

open FiniteGeneration Generation FreeProC FreeProC.Characterization ProC LocalWeight
open scoped Cardinal

universe u

variable {I : Type u} [Preorder I] [Nonempty I] (S : InverseSystem.{u, u} (I := I))
    [∀ i, Group (S.X i)] [IsGroupSystem S] [∀ i, IsTopologicalGroup (S.X i)]
    [∀ i, CompactSpace (S.X i)] [∀ i, T2Space (S.X i)]
    [∀ i, TotallyDisconnectedSpace (S.X i)]
    (hdir : Directed (· ≤ ·) (id : I → I))
    (hsurj : ∀ {i j : I} (hij : i ≤ j), Function.Surjective (S.map hij))
    {C : FiniteGroupClass.{u}} (hC : C.Formation)
    (hfree : ∀ i, ∃ j, i ≤ j ∧ ∃ κ, IsFreeOfRank C (S.X j) κ)

include hdir hsurj hC hfree

/-- Given an infinitely generated limit with cofinally many free stages,
every finite embedding problem has a proper solution that factors through
a free stage. There is no countability assumption in this step. -/
theorem exists_proper_solution_through_free_stage
    (hf : ¬ TopologicallyFinitelyGenerated S.inverseLimit)
    (P : TopologicalEmbeddingProblem S.inverseLimit) (hp : IsFiniteCEmbeddingProblem C P) :
    ∃ (i : I) (ψ : S.X i →ₜ* P.A), (∃ κ, IsFreeOfRank C (S.X i) κ) ∧
      Function.Surjective ψ ∧ P.α.comp (ψ.comp (S.groupProjection i)) = P.φ := by
  obtain ⟨_, _, ha, _, _, _⟩ := hp
  have hfg : TopologicallyFinitelyGenerated P.A := topologicallyFinitelyGenerated_of_finite
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp
    (topologicallyFinitelyGenerated_iff_topologicalRank_lt_aleph0.mp hfg)
  obtain ⟨i, κ, φ, hi, hr, hs, he⟩ :=
    S.exists_free_stage_factor hdir hsurj hfree hf P.φ P.surjective_φ n
  have hA := HasOpenNormalBasisInClass.of_finite_discrete hC.quotientClosed ha
  have hle := hn.le.trans (hr.le.trans hi.topologicalRank_le)
  obtain ⟨ψ, hψ, ht⟩ := hi.hasProperLifts_of_finite hA P.α P.surjective_α hle φ hs
  refine ⟨i, ψ, ⟨κ, hi⟩, hψ, ?_⟩
  apply ContinuousMonoidHom.ext
  intro x
  exact (DFunLike.congr_fun ht (S.groupProjection i x)).trans (DFunLike.congr_fun he x).symm

/-- Countable local weight in the infinitely generated case gives
freeness of countably infinite rank. -/
theorem isFreeOfRank_aleph0_of_not_finitelyGenerated
    (hf : ¬TopologicallyFinitelyGenerated S.inverseLimit)
    (hw : localWeight S.inverseLimit = ℵ₀) : IsFreeOfRank C S.inverseLimit ℵ₀ := by
  have hS := ProC.inverseLimit S C.isomClosed hC.quotientClosed hdir
    (S.proC_of_cofinal_free_stages hsurj hC hfree)
  apply (isFreeOfRank_aleph0_iff hC hS hw).mpr
  intro P hp
  obtain ⟨i, ψ, _, hψ, he⟩ :=
    S.exists_proper_solution_through_free_stage hdir hsurj hC hfree hf P hp
  exact ⟨⟨ψ.comp (S.groupProjection i), hψ.comp (S.surjective_π hdir hsurj i), he⟩⟩

end ProCGroups.InverseSystems.InverseSystem
