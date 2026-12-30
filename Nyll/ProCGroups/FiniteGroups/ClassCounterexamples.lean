/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.ExactSequenceClosure
public import Nyll.ProCGroups.FiniteGroups.NilpotentVariety
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Failure of product and extension closure

Ribes–Zalesskii, §2.1. The square of a cyclic group of order two rules
out product closure of the cyclic class. The dihedral group of order six
is an extension of two cyclic groups but is not nilpotent.
-/

@[expose] public section

namespace ProCGroups.FiniteGroupClass

universe u

/-- The finite cyclic groups are not closed under finite products. -/
theorem cyclic_not_finiteProductClosed : ¬FiniteProductClosed cyclic.{u} := by
  intro hp
  let A := ULift.{u} (Multiplicative (ZMod 2))
  have hA : cyclic A := ⟨inferInstance, MulEquiv.ulift.isCyclic.mpr inferInstance⟩
  have : IsCyclic (A × A) := (hp.prod hA hA).2
  exact (Finite.one_lt_card (α := A)).ne'
    ((Nat.coprime_self _).mp (coprime_card_of_isCyclic_prod A A))

/-- Subdirect products can also fail to be cyclic. -/
theorem cyclic_not_finiteSubdirectProductClosed : ¬FiniteSubdirectProductClosed cyclic.{u} :=
  fun h ↦ cyclic_not_finiteProductClosed h.finiteProductClosed

/-- The subgroup of rotations of the dihedral group of order six is
cyclic, with cyclic quotient. The group has trivial center. -/
theorem exists_cyclic_extension_not_nilpotent :
    ∃ (G : Type u) (_ : Group G) (N : Subgroup G) (_ : N.Normal),
      cyclic N ∧ cyclic (G ⧸ N) ∧ ¬nilpotent G := by
  let G := ULift.{u} (DihedralGroup 3)
  let e : G ≃* DihedralGroup 3 := MulEquiv.ulift
  let a := e.symm (DihedralGroup.r 1)
  let N := Subgroup.zpowers a
  have hc : Nat.card N = 3 := (Nat.card_zpowers a).trans
    ((e.symm.orderOf_eq _).trans DihedralGroup.orderOf_r_one)
  have hi : N.index = 2 := by
    have h := N.index_mul_card
    rw [hc, Nat.card_congr e.toEquiv, DihedralGroup.nat_card] at h
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3) h
  have hn : N.Normal := Subgroup.normal_of_index_eq_two hi
  have hq : Nat.card (G ⧸ N) = 2 := N.index_eq_card.symm.trans hi
  refine ⟨G, inferInstance, N, hn, ⟨inferInstance, inferInstance⟩,
    ⟨inferInstance, isCyclic_of_prime_card hq⟩, ?_⟩
  rintro ⟨_, h⟩
  have := Group.nilpotent_of_mulEquiv e
  exact Group.IsNilpotent.center_ne_bot _ (DihedralGroup.center_eq_bot_of_odd_ne_one
    (show Odd 3 from ⟨1, rfl⟩) (by decide))

/-- No class lying between the cyclic and nilpotent classes is closed
under extensions. -/
theorem not_extensionClosed_of_cyclic_of_nilpotent {C : FiniteGroupClass.{u}}
    (hc : ∀ {G : Type u} [Group G], cyclic G → C G)
    (hn : ∀ {G : Type u} [Group G], C G → nilpotent G) : ¬ExtensionClosed C := by
  intro h
  obtain ⟨G, _, N, _, hN, hQ, he⟩ := exists_cyclic_extension_not_nilpotent.{u}
  exact he (hn (h N (hc hN) (hc hQ)))

theorem cyclic_not_extensionClosed : ¬ExtensionClosed cyclic.{u} :=
  not_extensionClosed_of_cyclic_of_nilpotent (fun h ↦ h) cyclic_to_nilpotent

theorem abelian_not_extensionClosed : ¬ExtensionClosed abelian.{u} :=
  not_extensionClosed_of_cyclic_of_nilpotent cyclic_to_abelian abelian_to_nilpotent

theorem nilpotent_not_extensionClosed : ¬ExtensionClosed nilpotent.{u} :=
  not_extensionClosed_of_cyclic_of_nilpotent cyclic_to_nilpotent (fun h ↦ h)

/-- The nilpotent variety cannot be specified by a set of allowed
composition factors. -/
theorem nilpotent_ne_compositionClass (Δ : FiniteGroupClass.{u}) :
    nilpotent ≠ compositionClass Δ := by
  intro h
  exact nilpotent_not_extensionClosed (h.symm ▸ compositionClass_extensionClosed Δ)

end ProCGroups.FiniteGroupClass
