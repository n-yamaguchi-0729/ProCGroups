/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Embedding.AbelianChiefKernel
public import Nyll.ProCGroups.FiniteGroups.StandardClasses
public import Mathlib.GroupTheory.Sylow

/-!
# Prime support of a finite abelian chief kernel

A Sylow subgroup for any divisor of its order is characteristic,
so minimal normality makes the kernel a p-group.
-/

@[expose] public section

namespace ContinuousCohomology

open ProCGroups ProCGroups.FiniteGroupClass ProCGroups.LocalWeight
open scoped IsMulCommutative

variable {E : Type*} [Group E] {K : Subgroup E} [K.Normal]
  [Finite K] [IsMulCommutative K]

/-- A prime dividing the order of an abelian minimal normal subgroup
determines its elementary abelian structure. -/
theorem IsFiniteElementaryAbelian.of_chief_prime_dvd (h : IsChiefStep K ⊥)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card K) : IsFiniteElementaryAbelian p K := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p K := default
  have : P.toSubgroup.Characteristic := P.characteristic_of_normal inferInstance
  have he : P.toSubgroup.map K.subtype = K := by
    by_contra hne
    have hbot := h.2.2 _ inferInstance bot_le (lt_of_le_of_ne
      (Subgroup.map_subtype_le P.toSubgroup) hne)
    exact P.ne_bot_of_dvd_card hd
      ((P.toSubgroup.map_eq_bot_iff_of_injective K.subtype_injective).mp hbot)
  have hP := P.isPGroup.map K.subtype
  rw [he] at hP
  exact of_chief hP h

/-- The prime attached to a finite abelian chief kernel in a given class
of σ-groups belongs to σ. -/
theorem IsFiniteElementaryAbelian.exists_of_sigmaGroup_chief {σ : Set ℕ}
    (hK : sigmaGroup σ K) (h : IsChiefStep K ⊥) :
    ∃ p ∈ σ, p.Prime ∧ IsFiniteElementaryAbelian p K := by
  have ht := K.one_lt_card_iff_ne_bot.mpr h.2.1.ne'
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd ht.ne'
  exact ⟨p, Classical.byContradiction fun hn ↦ hK.2 p hp hn hd, hp, of_chief_prime_dvd h hp hd⟩

end ContinuousCohomology
