/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.Index

/-! # The cardinality of the kernel of a composite additive homomorphism -/

@[expose] public section

/-- Counting a composite kernel by its image under the first map. -/
theorem AddMonoidHom.natCard_ker_comp_eq_mul_card_map {A B C : Type*}
    [AddGroup A] [AddGroup B] [AddGroup C] (f : A →+ B) (g : B →+ C) :
    Nat.card (g.comp f).ker = Nat.card f.ker * Nat.card ((g.comp f).ker.map f) := by
  have hle : f.ker ≤ (g.comp f).ker := AddSubgroup.ker_le_comap f g.ker
  rw [← AddSubgroup.relIndex_bot_left ((g.comp f).ker),
    ← AddSubgroup.relIndex_mul_relIndex ⊥ f.ker (g.comp f).ker bot_le hle,
    AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_ker]

/-- If the first homomorphism is surjective, the kernel of the composite has cardinality
the product of the cardinalities of the two kernels. -/
theorem AddMonoidHom.natCard_ker_comp_eq_mul_of_surjective {A B C : Type*}
    [AddGroup A] [AddGroup B] [AddGroup C]
    (f : A →+ B) (g : B →+ C) (hf : Function.Surjective f) :
    Nat.card (g.comp f).ker = Nat.card g.ker * Nat.card f.ker := by
  rw [f.natCard_ker_comp_eq_mul_card_map g, ← AddMonoidHom.comap_ker,
    AddSubgroup.map_comap_eq_self_of_surjective hf, mul_comm]
