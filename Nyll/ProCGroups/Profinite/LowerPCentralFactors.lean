/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.LowerPCentralSeries

/-!
# Central elementary abelian factors of the lower p-central series
-/

@[expose] public section

namespace ProCGroups

open Subgroup

variable {G : Type*} [Group G]

/-- Commutators vanish in a quotient exactly when the commutator
subgroup is contained in its kernel. -/
theorem quotient_commutator_eq_bot_iff {N : Subgroup G} [N.Normal] {A B : Subgroup G} :
    ⁅A.map (QuotientGroup.mk' N), B.map (QuotientGroup.mk' N)⁆ = ⊥ ↔ ⁅A, B⁆ ≤ N := by
  rw [← Subgroup.map_commutator, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']

variable [TopologicalSpace G] [IsTopologicalGroup G] (p n : ℕ)

/-- **Ribes–Zalesskii, Exercise 2.8.14(d).** Modulo the next term
every element of a term is central in the ambient quotient. -/
theorem lowerPCentral_map_le_center :
    (lowerPCentral p G n).map (QuotientGroup.mk' (lowerPCentral p G (n + 1))) ≤
      center (G ⧸ lowerPCentral p G (n + 1)) := by
  apply commutator_top_right_eq_bot_iff_le_center.mp
  have hh := quotient_commutator_eq_bot_iff.mpr
    (show ⁅lowerPCentral p G n, ⊤⁆ ≤ lowerPCentral p G (n + 1) from
      commutator_le_lowerPStep p _)
  rwa [map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at hh

/-- The successive quotient of the lower p-central series. -/
abbrev lowerPCentralFactor (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :=
  lowerPCentral p G n ⧸ (lowerPCentral p G (n + 1)).subgroupOf (lowerPCentral p G n)

/-- **Ribes–Zalesskii, Exercise 2.8.14(b).** The successive quotients
are abelian and killed by `p`, in particular elementary abelian for prime `p`. -/
theorem lowerPCentralFactor_elementary :
    IsMulCommutative (lowerPCentralFactor p n G) ∧
      ∀ x : lowerPCentralFactor p n G, x ^ p = 1 := by
  let A := lowerPCentral p G n
  let B := lowerPCentral p G (n + 1)
  constructor
  · apply Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr
    change _root_.commutator A ≤ B.comap A.subtype
    rw [← map_le_iff_le_comap, map_subtype_commutator]
    exact (commutator_mono_right le_top).trans (commutator_le_lowerPStep p _)
  · intro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (B.subgroupOf A) x
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact pow_mem_lowerPStep p a.property

end ProCGroups
