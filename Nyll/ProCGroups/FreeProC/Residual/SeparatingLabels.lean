/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Adjusting generating labels
-/

@[expose] public section

namespace ProCGroups.FreeProC.Residual

universe u

variable {X A : Type u} [Group A] (a : X → A) (ha : Subgroup.closure (Set.range a) = ⊤)

include ha

/-- Changing a redundant label preserves generation. -/
theorem generates_update [DecidableEq X] (x : X) (c : A)
    (h : a x = 1 ∨ ∃ y, y ≠ x ∧ a y = a x) :
    Subgroup.closure (Set.range (Function.update a x c)) = ⊤ := by
  apply top_unique
  rw [← ha, Subgroup.closure_le]
  rintro _ ⟨z, rfl⟩
  by_cases hz : z = x
  · subst z
    rcases h with he | ⟨y, hy, he⟩
    · rw [he]
      exact Subgroup.one_mem _
    · exact Subgroup.subset_closure ⟨y, (Function.update_of_ne hy c a).trans he⟩
  · exact Subgroup.subset_closure ⟨z, Function.update_of_ne hz c a⟩

variable [Nontrivial A]

/-- Prescribe a nonidentity value at a chosen position, retaining generation. -/
theorem exists_generating_ne_one (x : X) :
    ∃ a' : X → A, Subgroup.closure (Set.range a') = ⊤ ∧ a' x ≠ 1 := by
  classical
  by_cases hx : a x = 1
  · obtain ⟨c, hc⟩ := exists_ne (1 : A)
    exact ⟨_, generates_update a ha x c (Or.inl hx), by rw [Function.update_self]; exact hc⟩
  exact ⟨a, ha, hx⟩

/-- Choose generating labels with distinct values at two distinct positions. -/
theorem exists_generating_separating {x y : X} (hxy : x ≠ y) :
    ∃ a' : X → A, Subgroup.closure (Set.range a') = ⊤ ∧ a' x ≠ a' y := by
  classical
  by_cases hx : a x = a y
  · obtain ⟨c, hc⟩ := exists_ne (a y)
    refine ⟨_, generates_update a ha x c (Or.inr ⟨y, Ne.symm hxy, hx.symm⟩), ?_⟩
    rw [Function.update_self, Function.update_of_ne (Ne.symm hxy)]
    exact hc
  exact ⟨a, ha, hx⟩

end ProCGroups.FreeProC.Residual
