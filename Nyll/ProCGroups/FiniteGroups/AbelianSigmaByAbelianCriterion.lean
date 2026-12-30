/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.AbelianSigmaByAbelian

/-!
# The normal-subgroup description of the mixed formation

The subgroup witnessing abelian-by-abelian structure can always be the commutator itself.
-/

@[expose] public section

namespace ProCGroups.FiniteGroupClass

universe u

/-- In a finite group, having abelian Σ-commutator is equivalent to having a normal
abelian Σ-subgroup with abelian quotient. -/
theorem abelianSigmaByAbelian_iff_exists_normal (sigma : Set ℕ)
    (G : Type u) [Group G] [Finite G] :
    abelianSigmaByAbelian sigma G ↔
      ∃ (N : Subgroup G) (_ : N.Normal),
        abelian N ∧ sigmaGroup sigma N ∧ IsMulCommutative (G ⧸ N) := by
  constructor
  · intro hG
    exact ⟨commutator G, inferInstance, ⟨inferInstance, hG.2.1⟩,
      ⟨inferInstance, hG.2.2⟩, inferInstance⟩
  · rintro ⟨N, hNormal, hAb, hSigma, hQuotient⟩
    have hle : commutator G ≤ N :=
      Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hQuotient
    let f : commutator G →* N := Subgroup.inclusion hle
    have hf : Function.Injective f := Subgroup.inclusion_injective hle
    refine ⟨inferInstance, ?_, hSigma.2.of_dvd (Subgroup.card_dvd_of_injective f hf)⟩
    intro a b
    apply hf
    rw [map_mul, map_mul]
    exact hAb.2 (f a) (f b)

end ProCGroups.FiniteGroupClass
