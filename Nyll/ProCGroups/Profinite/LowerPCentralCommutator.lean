/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.LowerPCentralFactors

/-!
# Commutator estimates for the lower p-central series

Pass to a successive quotient in which the old commutators are central
of exponent dividing `p`. Powers then commute, and the three subgroups
lemma treats the other generators. The centralizer is closed, so the
estimate extends to topological generators.
-/

@[expose] public section

namespace ProCGroups

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (p : ℕ)

private theorem commutator_lowerPStep_le {A B : Subgroup G} {n : ℕ}
    (h : ⁅A, B⁆ ≤ lowerPCentral p G n)
    (hr : ⁅⁅(⊤ : Subgroup G), B⁆, A⁆ ≤ lowerPCentral p G (n + 1)) :
    ⁅lowerPStep p A, B⁆ ≤ lowerPCentral p G (n + 1) := by
  let N := lowerPCentral p G (n + 1)
  have : IsClosed (N : Set G) := isClosed_lowerPCentral p _
  let q := QuotientGroup.mk' N
  let C := centralizer (B.map q : Set (G ⧸ N))
  have hc : IsClosed (C : Set (G ⧸ N)) := Set.isClosed_centralizer _
  have hh : ⁅⁅B, A⁆, ⊤⁆ ≤ N := by
    rw [commutator_comm B A]
    exact (commutator_mono_left h).trans (commutator_le_lowerPStep p _)
  rw [← quotient_commutator_eq_bot_iff, commutator_eq_bot_iff_le_centralizer,
    Subgroup.map_le_iff_le_comap]
  apply lowerPStep_le p (hc.preimage (show Continuous q from QuotientGroup.continuous_mk))
  · intro x hx
    change q (x ^ p) ∈ C
    rw [map_pow]
    rintro _ ⟨y, hy, rfl⟩
    apply Eq.symm
    apply commutatorElement_eq_one_iff_mul_comm.mp
    have hm := h (commutator_mem_commutator hx hy)
    have hz : ⁅q x, q y⁆ ∈ center (G ⧸ N) :=
      lowerPCentral_map_le_center p n ⟨⁅x, y⁆, hm, map_commutatorElement q x y⟩
    have hcomm : Commute (q x) ⁅q x, q y⁆ := mem_center_iff.mp hz (q x)
    rw [← hcomm.commutatorElement_pow_left, ← map_commutatorElement, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (pow_mem_lowerPStep p hm)
  · rw [← Subgroup.map_le_iff_le_comap, ← commutator_eq_bot_iff_le_centralizer,
      Subgroup.map_commutator]
    apply commutator_commutator_eq_bot_of_rotate
    · rw [← Subgroup.map_commutator]
      exact quotient_commutator_eq_bot_iff.mpr hr
    · rw [← Subgroup.map_commutator]
      exact quotient_commutator_eq_bot_iff.mpr hh

/-- **Ribes–Zalesskii, Exercise 2.8.14(c).** Commutator weights add.
The additional one is due to our indexing from zero. -/
theorem commutator_lowerPCentral_le (n m : ℕ) :
    ⁅lowerPCentral p G n, lowerPCentral p G m⁆ ≤ lowerPCentral p G (n + m + 1) := by
  induction n generalizing m with
  | zero =>
    rw [Nat.zero_add, lowerPCentral_zero, commutator_comm]
    exact commutator_le_lowerPStep p _
  | succ n ih =>
    rw [Nat.succ_add, lowerPCentral_succ p n]
    apply commutator_lowerPStep_le p (ih m)
    rw [commutator_comm, commutator_comm (⊤ : Subgroup G)]
    exact (commutator_mono_right (commutator_le_lowerPStep p _)).trans (ih (m + 1))

end ProCGroups
