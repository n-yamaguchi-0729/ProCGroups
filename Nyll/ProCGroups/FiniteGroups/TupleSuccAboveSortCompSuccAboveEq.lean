/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Logic.Equiv.Fin.Basic

import Nyll.ProCGroups.FiniteGroups.EquivPermCompSuccAboveEqSuccAboveCompSignEq

/-! # Deleting an entry of a sorted tuple -/

@[expose] public section

/-- Sorting the remaining entries agrees with deleting the position of the removed entry
from the original sorted tuple. -/
theorem Tuple.succAbove_sort_comp_succAbove_eq
    {n : ℕ} {ι : Type*} [LinearOrder ι] (u : Fin (n + 1) → ι) (hu : Function.Injective u)
    (i : Fin (n + 1)) (k : Fin n) :
    i.succAbove (Tuple.sort (u ∘ i.succAbove) k) =
      Tuple.sort u (((Tuple.sort u).symm i).succAbove k) := by
  let p := (Tuple.sort u).symm i
  obtain ⟨τ, hτ, -⟩ := Equiv.Perm.exists_comp_succAbove_eq_succAbove_comp_and_sign_eq
    (Tuple.sort u) p
  have hp : Tuple.sort u p = i := (Tuple.sort u).apply_symm_apply i
  rw [hp] at hτ
  have hm : Monotone ((u ∘ i.succAbove) ∘ τ) := by
    intro a b hab
    change u (i.succAbove (τ a)) ≤ u (i.succAbove (τ b))
    rw [← hτ a, ← hτ b]
    exact Tuple.monotone_sort u ((Fin.strictMono_succAbove p).monotone hab)
  have h := congrFun (Tuple.unique_monotone hm (Tuple.monotone_sort (u ∘ i.succAbove))) k
  exact (hu h).symm.trans (hτ k).symm
