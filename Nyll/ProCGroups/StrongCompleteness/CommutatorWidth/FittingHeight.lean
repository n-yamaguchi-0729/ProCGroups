/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.FittingHeight.NilpotentFactors
public import Nyll.ProCGroups.FiniteGroups.FittingHeight.ResidualGenerators
public import Nyll.ProCGroups.StrongCompleteness.CommutatorWidth.Extensions

/-!
# The commutator width bound for finite groups of bounded Fitting height

Removing a terminal nilpotent layer costs at most two commutators
per generator. The last quotient costs only one per generator.
-/

@[expose] public section

namespace ProCGroups.CommutatorWidth

open FiniteGroups FiniteGroupClass Subgroup

universe u

variable {G : Type u} [Group G] {k n : ℕ}

/-- **Ribes–Zalesskii, proof of Theorem 4.2.7.** In a finite group
of Fitting height at most `n + 1` with `k` generators, every element
of the commutator subgroup is a product of `k + 2nk` commutators. -/
theorem bounded_of_fittingHeightLE (hG : fittingHeightLE (n + 1) G)
    {x : Fin k → G} (hx : closure (Set.range x) = ⊤) :
    Bounded G (k + n * (2 * k)) := by
  induction n generalizing G with
  | zero =>
    have : Finite G := hG.1
    have : Group.IsNilpotent G := lowerFittingSeries_one_eq_bot_iff.mp hG.2
    rw [zero_mul, add_zero]
    exact bounded_of_nilpotent hx
  | succ n ih =>
    have : Finite G := hG.1
    let H := lowerFittingSeries G (n + 1)
    have : Group.IsNilpotent H := nilpotentResidual_eq_bot_iff.mp hG.2
    let q := QuotientGroup.mk' H
    have hq : fittingHeightLE (n + 1) (G ⧸ H) :=
      ⟨inferInstance, (lowerFittingSeries_le_iff _).mp le_rfl⟩
    have hxq : closure (Set.range (q ∘ x)) = ⊤ := by
      rw [Set.range_comp, ← MonoidHom.map_closure, hx,
        map_top_of_surjective q (QuotientGroup.mk'_surjective H)]
    obtain ⟨y, hy⟩ := exists_normal_generators_lowerFittingSeries hx (n + 1)
    simpa only [Nat.succ_mul, ← add_assoc, two_mul] using
      Bounded.of_nilpotent_kernel (commutator_lowerFittingSeries n) hx hy (ih hq hxq)

end ProCGroups.CommutatorWidth
