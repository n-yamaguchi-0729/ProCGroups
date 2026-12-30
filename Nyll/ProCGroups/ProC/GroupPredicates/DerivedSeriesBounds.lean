/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.Solvable

/-!
# Bounds on derived length

The derived series of a term in the derived series is the corresponding
tail. This gives a test for the vanishing of the next derived group
inside the commutator subgroup.
-/

@[expose] public section

namespace ProCGroups

open Subgroup

variable (G : Type*) [Group G]

/-- Applying the derived series twice adds the two indices. -/
theorem map_derivedSeries_derivedSeries (m n : ℕ) :
    (Subgroup.derivedSeries (Subgroup.derivedSeries G m) n).map
      (Subgroup.derivedSeries G m).subtype = Subgroup.derivedSeries G (m + n) := by
  induction n with
  | zero => rw [Subgroup.derivedSeries_zero, map_top, range_subtype, Nat.add_zero]
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ, map_commutator, ih, Nat.add_succ, Subgroup.derivedSeries_succ]

/-- Vanishing after m plus n steps can be tested inside the m-th term. -/
theorem derivedSeries_add_eq_bot_iff (m n : ℕ) :
    Subgroup.derivedSeries G (m + n) = ⊥ ↔
      Subgroup.derivedSeries (Subgroup.derivedSeries G m) n = ⊥ := by
  rw [← map_derivedSeries_derivedSeries, ← map_subtype_inj, map_bot]

/-- Bound on derived length in terms of the commutator subgroup. -/
theorem derivedSeries_succ_eq_bot_iff (n : ℕ) :
    Subgroup.derivedSeries G (n + 1) = ⊥ ↔
      Subgroup.derivedSeries (commutator G) n = ⊥ := by
  rw [Nat.add_comm, derivedSeries_add_eq_bot_iff, Subgroup.derivedSeries_one]

/-- A common bound on the derived lengths of the quotients of a
separating family also bounds the derived length of the source. -/
theorem derivedSeries_eq_bot_of_separating {ι : Type*} {A : ι → Type*} [∀ i, Group (A i)]
    (f : ∀ i, G →* A i) (hsep : ∀ g : G, (∀ i, f i g = 1) → g = 1)
    {n : ℕ} (h : ∀ i, Subgroup.derivedSeries (A i) n = ⊥) :
    Subgroup.derivedSeries G n = ⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  apply hsep g
  intro i
  have hm :=
    Subgroup.map_derivedSeries_le_derivedSeries (f i) n (Subgroup.mem_map_of_mem _ hg)
  rwa [h i, Subgroup.mem_bot] at hm

end ProCGroups
