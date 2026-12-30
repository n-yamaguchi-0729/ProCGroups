/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.NatInt
public import Mathlib.SetTheory.Cardinal.Finite

import Nyll.ProCGroups.Abelian.AddMonoidHomNatCardKerCompEqMul

/-! # The size of torsion in a divisible group -/

@[expose] public section

/-- The cardinality of the torsion killed by a product of natural numbers is the product of
the two torsion cardinalities in a divisible group. -/
theorem card_torsion_mul_of_divisible
    {A : Type*} [AddCommGroup A]
    (hdiv : ∀ m : ℕ, m ≠ 0 → ∀ x : A, ∃ y : A, m • y = x)
    (a b : ℕ) (ha : a ≠ 0)
    (hfa : Finite {x : A // a • x = 0}) (hfb : Finite {x : A // b • x = 0}) :
    Finite {x : A // (a * b) • x = 0} ∧
      Nat.card {x : A // (a * b) • x = 0} =
        Nat.card {x : A // a • x = 0} * Nat.card {x : A // b • x = 0} := by
  let μ (n : ℕ) : A →+ A := nsmulAddMonoidHom n
  let e (n : ℕ) : ((μ n).ker : Type _) ≃ {x : A // n • x = 0} :=
    Equiv.subtypeEquivRight fun x ↦ by
      simp only [AddMonoidHom.mem_ker, μ, nsmulAddMonoidHom_apply]
  have hcomp : (μ b).comp (μ a) = μ (a * b) := by
    ext x
    change b • (a • x) = (a * b) • x
    rw [mul_comm a b, mul_nsmul']
  have hsurj : Function.Surjective (μ a) := hdiv a ha
  have hcard := AddMonoidHom.natCard_ker_comp_eq_mul_of_surjective (μ a) (μ b) hsurj
  rw [hcomp, Nat.card_congr (e (a * b)), Nat.card_congr (e b), Nat.card_congr (e a)] at hcard
  have ha' : Nat.card {x : A // a • x = 0} ≠ 0 :=
    ne_of_gt (Nat.card_pos_iff.mpr ⟨⟨⟨0, nsmul_zero a⟩⟩, hfa⟩)
  have hb' : Nat.card {x : A // b • x = 0} ≠ 0 :=
    ne_of_gt (Nat.card_pos_iff.mpr ⟨⟨⟨0, nsmul_zero b⟩⟩, hfb⟩)
  refine ⟨(Nat.card_pos_iff.mp (Nat.pos_of_ne_zero ?_)).2, hcard.trans (mul_comm _ _)⟩
  rw [hcard]
  exact mul_ne_zero hb' ha'
