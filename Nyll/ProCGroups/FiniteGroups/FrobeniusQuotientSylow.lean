/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.FrobeniusPrimeSubgroups
public import Nyll.ProCGroups.FiniteGroups.CyclicIndexTwo

/-!
# Prime-power sections of a Frobenius complement

In a quotient of a finite Frobenius complement the odd p-subgroups
are cyclic. Every 2-subgroup has a cyclic normal subgroup of index
at most two. The second property passes to quotients even when the
quotient need not have a unique involution.
-/

@[expose] public section

namespace ProCGroups

open _root_.Subgroup FiniteGroups

variable {G Q P : Type*} [Group G] [Group Q] [Group P] [Finite G] {H : Subgroup G}

/-- The order of an exponent-two subgroup is at most four when the
ambient group has a cyclic normal subgroup of index at most two. -/
theorem FiniteGroups.card_le_four_of_exponent_two [Finite P]
    {A : Subgroup P} [A.Normal] [IsCyclic A] (hi : A.index ≤ 2)
    {T : Subgroup P} (ht : ∀ x ∈ T, x ^ 2 = 1) : Nat.card T ≤ 4 := by
  have h₁ : A.relIndex T ≤ 2 :=
    (Nat.le_of_dvd A.index_pos (A.relIndex_dvd_index_of_normal T)).trans hi
  have : IsCyclic (A ⊓ T : Subgroup P) := Subgroup.isCyclic_of_le inf_le_left
  have h₂ : Nat.card (A ⊓ T : Subgroup P) ∣ 2 := by
    rw [← IsCyclic.exponent_eq_card]
    exact Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ Subtype.ext (ht _ x.property.2)
  rw [← A.relIndex_mul_card T]
  exact Nat.mul_le_mul h₁ (Nat.le_of_dvd (by decide) h₂)

/-- Sylow bounds for every p-subgroup of a quotient of a Frobenius
complement. The odd-prime cyclicity uses the corresponding result for
the original p-subgroup, and the index bound survives passage to sections. -/
theorem IsIsolatedSubgroup.pSubgroup_of_quotient (h : IsIsolatedSubgroup H)
    (f : H →* Q) (hf : Function.Surjective f) {p : ℕ} [Fact p.Prime]
    {S : Subgroup Q} (hs : IsPGroup p S) :
    IsCyclic S ∨ p = 2 ∧ ∃ B : Subgroup S, B.Normal ∧ IsCyclic B ∧ B.index ≤ 2 := by
  have : Finite Q := Finite.of_surjective f hf
  obtain ⟨T, hT⟩ := hs.exists_le_sylow
  obtain ⟨U, rfl⟩ := Sylow.mapSurjective_surjective hf p T
  rw [Sylow.coe_mapSurjective] at hT
  let e := f.subgroupMap U.toSubgroup
  have he := f.subgroupMap_surjective U.toSubgroup
  have hp := h.hasCyclicPrimeTorsion U.toSubgroup.subtype
    U.toSubgroup.subtype_injective U.isPGroup
  by_cases h2 : p = 2
  · subst p
    obtain ⟨A, hn, ha, hi⟩ := hp.exists_cyclic_index_le_two U.isPGroup
    let B := A.map e
    have hb : B.Normal := hn.map e he
    have : IsCyclic B := isCyclic_of_surjective _ (e.subgroupMap_surjective A)
    let j := Subgroup.inclusion hT
    refine Or.inr ⟨rfl, B.comap j, hb.comap j, ?_, ?_⟩
    · exact isCyclic_of_injective (j.subgroupComap B) fun _ _ he' ↦
        Subtype.ext (Subgroup.inclusion_injective hT (congrArg Subtype.val he'))
    · rw [index_comap]
      exact (Nat.le_of_dvd A.index_pos ((B.relIndex_dvd_index_of_normal _).trans
        (A.index_map_dvd he))).trans hi
  · have := hp.isCyclic_of_odd U.isPGroup h2
    have : IsCyclic (U.toSubgroup.map f) := isCyclic_of_surjective e he
    exact Or.inl (Subgroup.isCyclic_of_le hT)

end ProCGroups
