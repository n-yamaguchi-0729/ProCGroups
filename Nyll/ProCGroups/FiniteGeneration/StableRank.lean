/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGeneration.Basic

/-!
# The number of generators of an inverse limit

In a surjective inverse system of finite groups the minimal number of
generators either grows without bound or eventually equals that of the
limit. The rank of the limit and the ranks at finite stages may live in
different universes, so natural numbers serve as common bounds.
-/

@[expose] public section

namespace ProCGroups.FiniteGeneration

open InverseSystems Generation

section Rank

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- A finite upper bound on the rank is equivalent to an upper bound on
the size of a finite generating set. -/
theorem topologicalRank_le_nat_iff {n : ℕ} :
    topologicalRank G ≤ n ↔ TopologicallyGeneratedByAtMost n G := by
  refine ⟨fun h ↦ ?_, topologicalRank_le_of_topologicallyGeneratedByAtMost⟩
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp (h.trans_lt Cardinal.natCast_lt_aleph0)
  have hmn : m ≤ n := by exact_mod_cast (hm.ge.trans h)
  exact (topologicallyGeneratedByAtMost_of_topologicalRank_eq_nat hm).mono hmn

/-- Finite generation of a profinite group is equivalent to finite rank
in the sense of convergent generating sets. -/
theorem topologicallyFinitelyGenerated_iff_topologicalRank_lt_aleph0 :
    TopologicallyFinitelyGenerated G ↔ topologicalRank G < Cardinal.aleph0 := by
  rw [topologicallyFinitelyGenerated_iff_exists_topologicallyGeneratedByAtMost]
  constructor
  · rintro ⟨n, hn⟩
    exact (topologicalRank_le_nat_iff.mpr hn).trans_lt Cardinal.natCast_lt_aleph0
  · intro h
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp h
    exact ⟨n, topologicalRank_le_nat_iff.mp hn.le⟩

end Rank

variable {I : Type*} [Preorder I] [Nonempty I] (S : InverseSystem (I := I))
  [∀ i, Group (S.X i)] [IsGroupSystem S] [∀ i, IsTopologicalGroup (S.X i)]
  [∀ i, Finite (S.X i)] [∀ i, T2Space (S.X i)]
  (hdir : Directed (· ≤ ·) (id : I → I))
  (hsurj : ∀ {i j : I} (hij : i ≤ j), Function.Surjective (S.map hij))

include hdir hsurj

/-- A sharp bound on the rank of a surjective limit of finite groups. -/
theorem topologicalRank_inverseLimit_le_iff {n : ℕ} :
    topologicalRank S.inverseLimit ≤ n ↔ ∀ i, topologicalRank (S.X i) ≤ n := by
  refine ⟨fun h i ↦ ?_, topologicalRank_inverseLimit_le_of_componentBound S hdir hsurj⟩
  let p : S.inverseLimit →ₜ* S.X i := ⟨projectionHom S i, S.continuous_projection i⟩
  exact topologicalRank_le_of_topologicallyGeneratedByAtMost
    ((topologicalRank_le_nat_iff.mp h).of_surjective p (S.surjective_π hdir hsurj i))

/-- **Ribes–Zalesskii, Lemma 2.5.3.** A surjective inverse limit of finite
groups is finitely generated precisely when the stage ranks are bounded. -/
theorem topologicallyFinitelyGenerated_inverseLimit_iff :
    TopologicallyFinitelyGenerated S.inverseLimit ↔
      ∃ n : ℕ, ∀ i, topologicalRank (S.X i) ≤ n := by
  rw [topologicallyFinitelyGenerated_iff_exists_topologicallyGeneratedByAtMost]
  exact exists_congr fun _ ↦ topologicalRank_le_nat_iff.symm.trans
    (topologicalRank_inverseLimit_le_iff S hdir hsurj)

/-- The stabilization assertion of Ribes–Zalesskii, Lemma 2.5.3. -/
theorem eventually_topologicalRank_eq {n : ℕ} (hn : topologicalRank S.inverseLimit = n) :
    ∃ i, ∀ j, i ≤ j → topologicalRank (S.X j) = n := by
  have hle := (topologicalRank_inverseLimit_le_iff S hdir hsurj).mp hn.le
  cases n with
  | zero =>
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ⟨i, fun j _ ↦ le_antisymm (hle j) (by rw [Nat.cast_zero]; exact zero_le)⟩
  | succ n =>
    have hnot : ¬ ∀ i, topologicalRank (S.X i) ≤ n := by
      intro h
      have hbad := (topologicalRank_inverseLimit_le_iff S hdir hsurj).mpr h
      rw [hn] at hbad
      exact (Nat.not_succ_le_self n) (by exact_mod_cast hbad)
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    refine ⟨i, fun j hij ↦ (hle j).eq_of_not_lt fun hj ↦ ?_⟩
    rw [Nat.cast_succ, Cardinal.lt_natCast_add_one_iff] at hj
    let f : S.X j →ₜ* S.X i :=
      ⟨⟨⟨S.map hij, IsGroupSystem.map_one hij⟩, IsGroupSystem.map_mul hij⟩, S.continuous_map hij⟩
    exact hi (topologicalRank_le_of_topologicallyGeneratedByAtMost
      ((topologicalRank_le_nat_iff.mp hj).of_surjective f (hsurj hij)))

end ProCGroups.FiniteGeneration
