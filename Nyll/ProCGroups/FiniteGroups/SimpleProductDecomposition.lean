/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.SimpleSubdirectProducts
public import Nyll.ProCGroups.FiniteGroups.SimpleProductFormation

/-!
# Direct product characterization of the simple product formation

The formation introduced using separating maps agrees with the class
of finite direct products of allowed simple groups in Ribes–Zalesskii, §2.1.
The empty direct product accounts for the trivial group.
-/

@[expose] public section

namespace ProCGroups.FiniteGroupClass

universe u

variable {Δ : FiniteGroupClass.{u}} {G : Type u} [Group G]

/-- Groups separated by simple quotients in Δ are finite direct products of
simple groups in Δ, and conversely. -/
theorem simpleProducts_iff_exists_mulEquiv_pi :
    simpleProducts Δ G ↔ ∃ (ι : Type u) (_ : Finite ι) (S : ι → Type u)
      (_ : ∀ i, Group (S i)), (∀ i, IsSimpleGroup (S i) ∧ Δ (S i)) ∧
        Nonempty (G ≃* ∀ i, S i) := by
  classical
  constructor
  · intro hG
    have := hG.1
    let ι := {x : G // x ≠ 1}
    choose S g h using fun i : ι ↦ hG.2 i i.property
    have : ∀ i, IsSimpleGroup (S i) := fun i ↦ (h i).1
    choose f hf using fun i ↦ (h i).2.2
    have hsep : ∀ x, (∀ i, f i x = 1) → x = 1 := by
      intro x hx
      by_contra hne
      exact (hf ⟨x, hne⟩).2 (hx _)
    obtain ⟨t, ht⟩ := exists_bijective_pi_of_separating_simple f (fun i ↦ (hf i).1) hsep
    exact ⟨t, inferInstance, fun i ↦ S i.val, fun i ↦ g i.val,
      fun i ↦ ⟨(h i.val).1, (h i.val).2.1⟩, ⟨MulEquiv.ofBijective _ ht⟩⟩
  · rintro ⟨ι, hι, S, g, hS, ⟨e⟩⟩
    let := Fintype.ofFinite ι
    have : ∀ i, IsSimpleGroup (S i) := fun i ↦ (hS i).1
    exact (simpleProducts Δ).mem_of_mulEquiv e.symm <|
      (simpleProducts_formation Δ).finiteProductClosed fun i ↦
        (simpleProducts_simple_iff Δ _).mpr (hS i).2

end ProCGroups.FiniteGroupClass
