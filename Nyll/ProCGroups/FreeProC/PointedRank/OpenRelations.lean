/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.PointedRank.ClopenPartitions

/-!
# Counting the open equivalence relations of a profinite space
-/

@[expose] public section

namespace ProCGroups.LocalWeight

open TopologicalSpace
open scoped Cardinal

universe u

variable (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X]

/-- Infinitely many points yield infinitely many discrete quotients. -/
theorem infinite_discreteQuotient [Infinite X] : Infinite (DiscreteQuotient X) := by
  obtain ⟨e⟩ := exists_embedding_clopens_discreteQuotient X
  refine ⟨fun hf ↦ ?_⟩
  have ht : Finite (Clopens X) := Finite.of_injective e e.injective
  exact (aleph0_le_rho X).not_gt ((mk_clopens X) ▸ Cardinal.mk_lt_aleph0_iff.mpr ht)

/-- Finiteness can be detected on the set of all open equivalence relations. -/
theorem finite_discreteQuotient_iff : Finite (DiscreteQuotient X) ↔ Finite X := by
  constructor
  · intro h
    by_contra hn
    have : Infinite X := not_finite_iff_infinite.mp hn
    exact (infinite_discreteQuotient X).not_finite h
  intro h
  have : Finite (Clopens X) :=
    Finite.of_injective (fun U : Clopens X ↦ (U : Set X)) (fun _ _ ↦ Clopens.ext)
  exact Finite.of_injective _ (Finset.coe_injective.comp (DiscreteQuotient.finsetClopens_inj X))

/-- For an infinite profinite space, its open equivalence relations and
its clopen subsets have the same cardinality. -/
theorem mk_discreteQuotient [Infinite X] : #(DiscreteQuotient X) = rho X := by
  have : Infinite (DiscreteQuotient X) := infinite_discreteQuotient X
  have : Infinite (Clopens X) :=
    Cardinal.aleph0_le_mk_iff.mp ((aleph0_le_rho X).trans_eq (mk_clopens X).symm)
  rw [← mk_clopens X]
  refine le_antisymm ?_ ?_
  · exact (Cardinal.mk_le_of_injective (DiscreteQuotient.finsetClopens_inj X)).trans_eq
      (Cardinal.mk_finset_of_infinite _)
  obtain ⟨e⟩ := exists_embedding_clopens_discreteQuotient X
  have h := Cardinal.mk_le_of_injective e.injective
  rw [Cardinal.mk_prod, Cardinal.mk_bool, Cardinal.lift_ofNat, Cardinal.lift_uzero,
    Cardinal.mul_eq_left (Cardinal.aleph0_le_mk _)
      (Cardinal.ofNat_lt_aleph0.le.trans (Cardinal.aleph0_le_mk _)) two_ne_zero] at h
  exact h

end ProCGroups.LocalWeight
