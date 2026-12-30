/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGeneration.StableRank
public import Nyll.ProCGroups.FiniteGeneration.QuotientTuples
public import Nyll.ProCGroups.InverseSystems.DiscreteFactorization

/-!
# Uniform bounds on the number of generators at profinite stages
-/

@[expose] public section

namespace ProCGroups.InverseSystems.InverseSystem

open FiniteGeneration Generation

universe u v

variable {I : Type u} [Preorder I] [Nonempty I] (S : InverseSystem.{u, v} (I := I))
    [∀ i, Group (S.X i)] [IsGroupSystem S] [∀ i, IsTopologicalGroup (S.X i)]
    [∀ i, CompactSpace (S.X i)] [∀ i, T2Space (S.X i)]
    [∀ i, TotallyDisconnectedSpace (S.X i)]
    (hdir : Directed (· ≤ ·) (id : I → I))
    (hsurj : ∀ {i j : I} (hij : i ≤ j), Function.Surjective (S.map hij))

open ProC

include hdir

/-- A uniform finite bound on the number of generators of the stages
bounds the number needed in the inverse limit, even when the stages
themselves are infinite. -/
theorem rank_le_of_stage_bound {n : ℕ} (h : ∀ i, topologicalRank (S.X i) ≤ n) :
    topologicalRank S.inverseLimit ≤ n := by
  have hg : ∃ x : Fin n → S.inverseLimit, TopologicallyGenerates (Set.range x) := by
    apply exists_generating_tuple_iff_quotients.mpr
    intro U
    let q := OpenNormalSubgroup.quotientProj U
    obtain ⟨i, f, he⟩ := S.factors_through_projection_discrete_group_hom hdir q
    have hs : Function.Surjective f := by
      intro a
      obtain ⟨x, hx⟩ := OpenNormalSubgroup.quotientProj_surjective U a
      exact ⟨S.groupProjection i x, (DFunLike.congr_fun he x).symm.trans hx⟩
    have hf := (topologicalRank_le_nat_iff.mp (h i)).of_surjective f hs
    obtain ⟨y, hy⟩ := exists_generatingTuple_of_topologicalRank_le_of_finite
      topologicallyFinitelyGenerated_of_finite (topologicalRank_le_nat_iff.mpr hf)
    exact ⟨y, topologicallyGenerates_iff_subgroupClosure_eq_top_of_discrete.mp hy⟩
  obtain ⟨x, hx⟩ := hg
  refine (topologicalRank_le_mk_of_topologicallyGenerates hx).trans ?_
  have hc := Cardinal.mk_range_le_lift (f := x)
  rw [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero] at hc
  exact hc

include hsurj

/-- In a surjective inverse system the converse holds as well. -/
theorem rank_le_iff_stage_bound {n : ℕ} :
    topologicalRank S.inverseLimit ≤ n ↔ ∀ i, topologicalRank (S.X i) ≤ n :=
  ⟨fun h i ↦ topologicalRank_le_nat_iff.mpr ((topologicalRank_le_nat_iff.mp h).of_surjective
    (S.groupProjection i) (S.surjective_π hdir hsurj i)), S.rank_le_of_stage_bound hdir⟩

end ProCGroups.InverseSystems.InverseSystem
