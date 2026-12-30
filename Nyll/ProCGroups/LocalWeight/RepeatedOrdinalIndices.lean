/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.SetTheory.Ordinal.Basic
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Repetition of indices for a transfinite refinement

On the initial ordinal of an infinite cardinal, a family of at most that
cardinality can be enumerated with each member occurring infinitely often.
An antitone map to a finite partial order must stabilize at some successor
among these occurrences.
-/

@[expose] public section

namespace ProCGroups.LocalWeight

open Order Set
open scoped Cardinal

universe u

/-- Reindex a nonempty family so that every index occurs infinitely often
before the given initial ordinal. -/
theorem exists_repeated_ordinal_enumeration {ι : Type u} [Nonempty ι]
    {κ : Cardinal.{u}} (hinf : ℵ₀ ≤ κ) (hcard : #ι ≤ κ) :
    ∃ σ : Ordinal.{u} → ι, ∀ a : ι, ∃ e : ℕ ↪ Iio κ.ord, ∀ n, σ (e n).val = a := by
  have hsize : #(ι × ℕ) ≤ κ := by
    rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_uzero, Cardinal.lift_aleph0]
    exact (mul_le_mul' hcard hinf).trans (Cardinal.mul_eq_self hinf).le
  have he : Nonempty ((ι × ℕ) ↪ Iio κ.ord) := by
    apply Cardinal.lift_mk_le'.mp
    rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord, Cardinal.lift_lift]
    exact Cardinal.lift_le.mpr hsize
  obtain ⟨e⟩ := he
  let j : ι × ℕ → Ordinal.{u} := fun t ↦ (e t).val
  have hj : Function.Injective j := Subtype.val_injective.comp e.injective
  refine ⟨fun i ↦ (Function.invFun j i).1, fun a ↦ ?_⟩
  let k : ℕ ↪ Iio κ.ord :=
    ⟨fun n ↦ e (a, n), fun _ _ h ↦ congrArg Prod.snd (e.injective h)⟩
  exact ⟨k, fun n ↦ congrArg Prod.fst (Function.leftInverse_invFun hj (a, n))⟩

/-- A descending family in a finite partial order cannot decrease strictly
at infinitely many specified successor steps. -/
theorem exists_stationary_index_of_antitone {μ : Ordinal.{u}} {P : Ordinal.{u} → Prop}
    (h : ∃ e : ℕ ↪ Iio μ, ∀ n, P (e n).val) {α : Type*} [PartialOrder α] [Finite α]
    {f : Ordinal.{u} → α} (ha : Antitone f) :
    ∃ i < μ, P i ∧ f (succ i) = f i := by
  obtain ⟨e, he⟩ := h
  obtain ⟨m, n, hmn, hne⟩ := Function.not_injective_iff.mp
    (not_injective_infinite_finite (fun n ↦ f (e n).val))
  have hs (a b : ℕ) (hab : (e a).val < (e b).val) (heq : f (e a).val = f (e b).val) :
      f (succ (e a).val) = f (e a).val :=
    le_antisymm (ha (le_succ _)) (heq.le.trans (ha (succ_le_of_lt hab)))
  rcases lt_or_gt_of_ne (show (e m).val ≠ (e n).val from
    fun h ↦ hne (e.injective (Subtype.ext h))) with hlt | hgt
  · exact ⟨_, (e m).property, he m, hs m n hlt hmn⟩
  · exact ⟨_, (e n).property, he n, hs n m hgt hmn.symm⟩

end ProCGroups.LocalWeight
