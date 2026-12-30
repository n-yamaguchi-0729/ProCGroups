/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.InverseLimits.FiniteRankBounds
public import Nyll.ProCGroups.InverseSystems.Quotients

/-!
# Growth and stabilization of ranks in profinite systems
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

include hsurj

omit [Nonempty I] in
/-- A stage requiring more than a given number of generators puts the
same lower bound on every later stage. -/
theorem stage_rank_gt_mono {n : ℕ} {i j : I} (hij : i ≤ j)
    (hi : n < topologicalRank (S.X i)) : n < topologicalRank (S.X j) := by
  let f : S.X j →ₜ* S.X i := ⟨S.transitionHom hij, S.continuous_transitionHom hij⟩
  exact lt_of_not_ge fun h ↦ hi.not_ge (topologicalRank_le_nat_iff.mpr
    ((topologicalRank_le_nat_iff.mp h).of_surjective f (hsurj hij)))

include hdir

/-- If the limit needs infinitely many generators, arbitrary finite
rank bounds are eventually exceeded. -/
theorem exists_stage_rank_gt (hf : ¬TopologicallyFinitelyGenerated S.inverseLimit) (n : ℕ) :
    ∃ i, ∀ j, i ≤ j → n < topologicalRank (S.X j) := by
  have hn : ¬ ∀ i, topologicalRank (S.X i) ≤ n := fun h ↦
    hf (topologicallyFinitelyGenerated_iff_topologicalRank_lt_aleph0.mpr
      ((S.rank_le_of_stage_bound hdir h).trans_lt Cardinal.natCast_lt_aleph0))
  obtain ⟨i, hi⟩ := not_forall.mp hn
  exact ⟨i, fun _ hij ↦ S.stage_rank_gt_mono hsurj hij (lt_of_not_ge hi)⟩

/-- If the limit has finite rank, the ranks of the profinite stages
eventually equal its rank. -/
theorem exists_stage_rank_eq {n : ℕ} (hn : topologicalRank S.inverseLimit = n) :
    ∃ i, ∀ j, i ≤ j → topologicalRank (S.X j) = n := by
  have hle := (S.rank_le_iff_stage_bound hdir hsurj).mp hn.le
  cases n with
  | zero =>
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨i, fun j _ ↦ le_antisymm (hle j) (by rw [Nat.cast_zero]; exact zero_le)⟩
  | succ n =>
    have hnot : ¬ ∀ i, topologicalRank (S.X i) ≤ n := by
      intro h
      have hbad := S.rank_le_of_stage_bound hdir h
      rw [hn] at hbad
      exact (Nat.not_succ_le_self n) (by exact_mod_cast hbad)
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    refine ⟨i, fun j hij ↦ (hle j).eq_of_not_lt fun hj ↦ ?_⟩
    rw [Nat.cast_succ, Cardinal.lt_natCast_add_one_iff] at hj
    exact (S.stage_rank_gt_mono hsurj hij (lt_of_not_ge hi)).not_ge hj

end ProCGroups.InverseSystems.InverseSystem
