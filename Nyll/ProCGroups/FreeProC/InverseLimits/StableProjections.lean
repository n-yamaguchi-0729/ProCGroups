/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.InverseLimits.EqualRankMaps
public import Nyll.ProCGroups.FreeProC.InverseLimits.StageRanks

/-!
# Stabilization for finitely generated inverse limits with cofinal free stages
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

/-- In a finitely generated limit with cofinally many free stages, some
projection to a free stage of the limit rank is already an isomorphism.
No compatibility between the bases of the free stages is needed. -/
theorem exists_bijective_projection_to_free_stage {n : ℕ}
    (hn : topologicalRank S.inverseLimit = n) :
    ∃ i, IsFreeOfRank C (S.X i) n ∧ Function.Bijective (S.groupProjection i) := by
  obtain ⟨i, hi⟩ := S.exists_stage_rank_eq hdir hsurj hn
  obtain ⟨j, hij, κ, hj⟩ := hfree i
  have hs (k : I) (hk : i ≤ k) {μ : Cardinal.{u}} (h : IsFreeOfRank C (S.X k) μ) :
      IsFreeOfRank C (S.X k) n := by
    have ht := hi k hk
    have hfg := topologicallyFinitelyGenerated_iff_topologicalRank_lt_aleph0.mpr
      (ht.trans_lt Cardinal.natCast_lt_aleph0)
    exact ht ▸ h.of_finitelyGenerated hC hfg
  have hfj := hs j hij hj
  refine ⟨j, hfj, ?_, S.surjective_π hdir hsurj j⟩
  intro x y he
  apply S.ext
  intro l
  obtain ⟨k, hjk, hlk⟩ := hdir j l
  obtain ⟨m, hkm, ν, hm⟩ := hfree k
  have hjm : j ≤ m := le_trans hjk hkm
  have hlm : l ≤ m := le_trans hlk hkm
  let f : S.X m →ₜ* S.X j := ⟨S.transitionHom hjm, S.continuous_transitionHom hjm⟩
  have hin := IsFreeOfRank.injective_of_surjective (hs m (hij.trans hjm) hm)
    hfj Cardinal.natCast_lt_aleph0 f (hsurj hjm)
  have he' : S.projection m x = S.projection m y := by
    apply hin
    exact (S.projection_compatible x j m hjm).trans
      (he.trans (S.projection_compatible y j m hjm).symm)
  exact (S.projection_compatible x l m hlm).symm.trans
    ((congrArg (S.map hlm) he').trans (S.projection_compatible y l m hlm))

/-- Freeness of the finitely generated limit, of the same rank as
every sufficiently late free stage. -/
theorem isFreeOfRank_of_finitelyGenerated (hf : TopologicallyFinitelyGenerated S.inverseLimit) :
    IsFreeOfRank C S.inverseLimit (topologicalRank S.inverseLimit) := by
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp
    (topologicallyFinitelyGenerated_iff_topologicalRank_lt_aleph0.mp hf)
  obtain ⟨i, hi, hb⟩ := S.exists_bijective_projection_to_free_stage hdir hsurj hC hfree hn
  let p := S.groupProjection i
  rw [hn]
  exact hi.of_equiv
    (ContinuousMulEquiv.ofBijectiveCompactToT2 p.toMonoidHom p.continuous hb).symm

end ProCGroups.InverseSystems.InverseSystem
