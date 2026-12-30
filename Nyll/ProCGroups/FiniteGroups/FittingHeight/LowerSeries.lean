/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.FittingHeight.NilpotentResidual

/-!
# The lower Fitting series

Iteration of the nilpotent residual gives the canonical descending
normal series with nilpotent factors. Its finite stages detect the
least normal subgroup giving a quotient of prescribed Fitting height.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open Subgroup

universe u v

variable {G : Type u} [Group G] {Q : Type v} [Group Q]
    {H K L N : Subgroup G}

/-- The descending lower Fitting series, starting with the whole group. -/
def lowerFittingSeries (G : Type u) [Group G] : ℕ → Subgroup G
  | 0 => ⊤
  | i + 1 => nilpotentResidual (lowerFittingSeries G i)

/-- The first term is the whole group. -/
theorem lowerFittingSeries_zero : lowerFittingSeries G 0 = ⊤ := rfl

/-- Each successive term is the nilpotent residual of its predecessor. -/
theorem lowerFittingSeries_succ (i : ℕ) :
    lowerFittingSeries G (i + 1) = nilpotentResidual (lowerFittingSeries G i) := rfl

/-- The lower Fitting series is normal in the ambient group. -/
instance lowerFittingSeries_normal (i : ℕ) : (lowerFittingSeries G i).Normal := by
  induction i with
  | zero => rw [lowerFittingSeries_zero]; infer_instance
  | succ i ih => rw [lowerFittingSeries_succ]; infer_instance

/-- The lower Fitting series is descending. -/
theorem lowerFittingSeries_antitone : Antitone (lowerFittingSeries G) :=
  antitone_nat_of_succ_le fun i ↦ nilpotentResidual_le (lowerFittingSeries G i)

variable [Finite G]

/-- Homomorphisms of finite groups preserve the lower Fitting series. -/
theorem map_lowerFittingSeries_le (f : G →* Q) (i : ℕ) :
    (lowerFittingSeries G i).map f ≤ lowerFittingSeries Q i := by
  induction i with
  | zero => exact le_top
  | succ i ih =>
    rw [lowerFittingSeries_succ, lowerFittingSeries_succ, map_nilpotentResidual]
    exact nilpotentResidual_mono ih

/-- The lower Fitting series maps onto that of a quotient. -/
theorem map_lowerFittingSeries {f : G →* Q} (hf : Function.Surjective f) (i : ℕ) :
    (lowerFittingSeries G i).map f = lowerFittingSeries Q i := by
  induction i with
  | zero => exact map_top_of_surjective _ hf
  | succ i ih =>
    rw [lowerFittingSeries_succ, lowerFittingSeries_succ, map_nilpotentResidual, ih]

/-- **Ribes–Zalesskii, Lemma 4.2.8.** The `i`-th term is the least
normal subgroup whose quotient has Fitting height at most `i`. -/
theorem lowerFittingSeries_le_iff [N.Normal] (i : ℕ) :
    lowerFittingSeries G i ≤ N ↔ lowerFittingSeries (G ⧸ N) i = ⊥ := by
  rw [← map_lowerFittingSeries (QuotientGroup.mk'_surjective N), Subgroup.map_eq_bot_iff,
    QuotientGroup.ker_mk']

/-- Successive factors of the lower Fitting series are nilpotent. -/
theorem lowerFittingSeries_nilpotent_factor (i : ℕ) :
    Group.IsNilpotent ((lowerFittingSeries G i).map
      (QuotientGroup.mk' (lowerFittingSeries G (i + 1)))) := by
  rw [← nilpotentResidual_le_ker_iff, QuotientGroup.ker_mk']
  exact le_rfl

/-- Every term of positive index equals its commutator with the
ambient group. -/
theorem commutator_lowerFittingSeries (i : ℕ) :
    ⁅lowerFittingSeries G (i + 1), (⊤ : Subgroup G)⁆ = lowerFittingSeries G (i + 1) := by
  apply le_antisymm (commutator_le_left _ _)
  exact (commutator_nilpotentResidual (lowerFittingSeries G i)).ge.trans
    (commutator_mono le_rfl le_top)

end ProCGroups.FiniteGroups
