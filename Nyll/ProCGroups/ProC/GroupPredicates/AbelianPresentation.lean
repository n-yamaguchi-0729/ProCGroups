/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.InverseLimits.Characterizations
public import Nyll.ProCGroups.ProC.GroupPredicates.Abelian

/-!
# Proabelian presentations

Commutativity descends from the stages of any presentation. Conversely
a commutative profinite group has a presentation by abelian groups.
-/

@[expose] public section

namespace ProCGroups.ProC

open FiniteGroupClass

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Commutativity follows from any pro-C presentation with abelian stages,
without formation or subgroup closure assumptions on C. -/
theorem HasProCPresentation.isMulCommutative {C : FiniteGroupClass.{u}}
    (h : HasProCPresentation C G)
    (ha : ∀ (H : Type u) [Group H], C H → IsMulCommutative H) :
    IsMulCommutative G := by
  obtain ⟨I, _, _, _, S, _, _, _, hc, _, ⟨e⟩⟩ := h
  rw [isMulCommutative_iff]
  intro a b
  apply e.injective
  rw [map_mul, map_mul]
  apply S.ext
  intro i
  exact isMulCommutative_iff.mp (ha _ (hc i)) _ _

/-- **Ribes–Zalesskii, Exercise 2.1.7.** The proabelian groups are
precisely the commutative profinite groups. -/
theorem hasProAbelianPresentation_iff [IsTopologicalGroup G] :
    HasProCPresentation abelian G ↔ CompactSpace G ∧ T2Space G ∧
      TotallyDisconnectedSpace G ∧ IsMulCommutative G := by
  constructor
  · intro h
    obtain ⟨hc, ht, hd⟩ := h.profinite
    exact ⟨hc, ht, hd, h.isMulCommutative fun _ _ hA ↦ isMulCommutative_iff.mpr hA.2⟩
  rintro ⟨hc, ht, hd, ha⟩
  apply (hasProCPresentation_iff_basis abelian_formation).mpr
  apply HasOpenNormalBasisInClass.of_allOpenNormalQuotients
  intro U
  refine ⟨inferInstance, ?_⟩
  intro x y
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (U : Subgroup G) x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (U : Subgroup G) y
  rw [← map_mul, ← map_mul, mul_comm' a b]

end ProCGroups.ProC
