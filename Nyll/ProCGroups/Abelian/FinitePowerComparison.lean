/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.FinitePowerKernel
public import Mathlib.Order.Lattice.Nat

/-! # Power torsion in quotients of finite abelian groups -/

public section

universe u v

open Function

namespace ProCGroups.Abelian

variable {A : Type u} {B : Type v} [CommGroup A] [CommGroup B] [Finite A] [Finite B]

/-- The number of elements killed by a given power cannot increase
under a quotient of finite abelian groups. -/
theorem card_pow_ker_le_of_surjective (n : ℕ) (f : A →* B) (hf : Surjective f) :
    Nat.card (powMonoidHom (α := B) n).ker ≤ Nat.card (powMonoidHom (α := A) n).ker := by
  rw [card_pow_ker_eq_card_quotient, card_pow_ker_eq_card_quotient]
  let N := (powMonoidHom (α := A) n).range
  let M := (powMonoidHom (α := B) n).range
  have h : N ≤ M.comap f := by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, (map_pow f x n).symm⟩
  exact Nat.card_le_card_of_surjective _ (QuotientGroup.map_surjective_of_surjective
    N M f ((QuotientGroup.mk'_surjective M).comp hf) h)

/-- A subgroup which maps onto a group with at least as much
power torsion as the ambient group contains all that torsion. -/
theorem mem_of_pow_eq_one_of_surjective (n : ℕ) (H : Subgroup A)
    (f : H →* B) (hf : Surjective f)
    (hcard : Nat.card (powMonoidHom (α := A) n).ker ≤ Nat.card (powMonoidHom (α := B) n).ker)
    (x : A) (hx : x ^ n = 1) : x ∈ H := by
  let i : (powMonoidHom (α := H) n).ker → (powMonoidHom (α := A) n).ker :=
    fun y ↦ ⟨y.val.val, congrArg Subtype.val (show y.val ^ n = 1 from y.property)⟩
  have hi : Injective i := by
    intro a b h
    have he := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext he)
  have hs : Surjective i := ((Nat.bijective_iff_injective_and_card i).mpr
    ⟨hi, le_antisymm (Nat.card_le_card_of_injective i hi)
      (hcard.trans (card_pow_ker_le_of_surjective n f hf))⟩).2
  obtain ⟨y, hy⟩ := hs ⟨x, hx⟩
  exact (show y.val.val = x from congrArg Subtype.val hy) ▸ y.val.property

end ProCGroups.Abelian
