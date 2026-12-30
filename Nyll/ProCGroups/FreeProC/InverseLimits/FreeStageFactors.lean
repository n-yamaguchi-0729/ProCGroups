/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.InverseLimits.StageRanks
public import Nyll.ProCGroups.FreeProC.RankCriteria.FreeRank
public import Nyll.ProCGroups.ProC.InverseLimits.Limits

/-!
# Factoring discrete quotients through large free stages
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

include hsurj hfree

include hC in
omit [Nonempty I] in
/-- The stages below the free stages are pro-`C` as well. -/
theorem proC_of_cofinal_free_stages (i : I) :
    HasOpenNormalBasisInClass C (S.X i) := by
  obtain ⟨j, hij, κ, h⟩ := hfree i
  let f : S.X j →ₜ* S.X i := ⟨S.transitionHom hij, S.continuous_transitionHom hij⟩
  exact HasOpenNormalBasisInClass.of_surjective hC h.proC f (hsurj hij)

include hdir

/-- When the limit is infinitely generated, a discrete epimorphism out
of it factors through some free stage of arbitrarily large finite rank
or of infinite rank. -/
theorem exists_free_stage_factor (hf : ¬ TopologicallyFinitelyGenerated S.inverseLimit)
    {B : Type u} [Group B] [TopologicalSpace B] [DiscreteTopology B]
    (φ : S.inverseLimit →ₜ* B) (hφ : Function.Surjective φ) (n : ℕ) :
    ∃ (j : I) (κ : Cardinal.{u}) (ψ : S.X j →ₜ* B),
      IsFreeOfRank C (S.X j) κ ∧ n < topologicalRank (S.X j) ∧
      Function.Surjective ψ ∧ φ = ψ.comp (S.groupProjection j) := by
  obtain ⟨i, f, hi⟩ := S.factors_through_projection_discrete_group_hom hdir φ
  obtain ⟨l, hl⟩ := S.exists_stage_rank_gt hdir hsurj hf n
  obtain ⟨k, hik, hlk⟩ := hdir i l
  obtain ⟨j, hkj, κ, hj⟩ := hfree k
  have hij : i ≤ j := le_trans hik hkj
  let ψ := f.comp (⟨S.transitionHom hij, S.continuous_transitionHom hij⟩ : S.X j →ₜ* S.X i)
  have he : φ = ψ.comp (S.groupProjection j) := by
    apply ContinuousMonoidHom.ext
    intro x
    exact (DFunLike.congr_fun hi x).trans
      (congrArg f (S.projection_compatible x i j hij).symm)
  refine ⟨j, κ, ψ, hj, hl j (le_trans hlk hkj), ?_, he⟩
  intro b
  obtain ⟨x, hx⟩ := hφ b
  exact ⟨S.groupProjection j x, (DFunLike.congr_fun he x).symm.trans hx⟩

end ProCGroups.InverseSystems.InverseSystem
