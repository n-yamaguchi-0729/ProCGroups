/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.GroupPredicates.UpperUnitriangular
public import Mathlib.Data.Set.PowersetCard
public import Mathlib.GroupTheory.PGroup

/-!
# Orders of upper unitriangular groups over finite rings

Each unordered pair of indices supports exactly one entry strictly
above the diagonal. Thus over a ring of prime-power cardinality the
unitriangular group is a finite group of the same prime power type.
-/

@[expose] public section

namespace ProCGroups.upperUnitriangular

variable (n : Type*) [Fintype n] [LinearOrder n]

omit [Fintype n] in
/-- Positions above the diagonal are in bijection with two-element subsets. -/
theorem card_position : Nat.card (Position n) = (Nat.card n).choose 2 := by
  let f : Position n → Set.powersetCard n 2 :=
    fun x ↦ ⟨{x.val.1, x.val.2}, Finset.card_pair x.property.ne⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ h
      have he : ({a, b} : Finset n) = {c, d} := congrArg Subtype.val h
      have hs := congrArg (fun t : Finset n ↦ (t : Set n)) he
      simp only [Finset.coe_pair, Set.pair_eq_pair_iff] at hs
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact False.elim (lt_asymm hab hcd)
    · rintro ⟨s, hs⟩
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hs
      rcases lt_or_gt_of_ne hij with h | h
      · exact ⟨⟨(i, j), h⟩, rfl⟩
      · exact ⟨⟨(j, i), h⟩, Subtype.ext (Finset.pair_comm _ _)⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).trans (Set.powersetCard.card _ _)

/-- Over a finite ring with q elements the order is q raised to
the number of pairs of indices. -/
theorem card (R : Type*) [CommRing R] :
    Nat.card (upperUnitriangular n R) = Nat.card R ^ (Nat.card n).choose 2 := by
  rw [Nat.card_congr (entriesEquiv n R), Nat.card_fun, card_position]

/-- A coefficient ring of p-power size yields a p-group. -/
theorem isPGroup_of_card {R : Type*} [CommRing R] {p k : ℕ}
    (h : Nat.card R = p ^ k) : IsPGroup p (upperUnitriangular n R) := by
  apply IsPGroup.of_card (n := k * (Nat.card n).choose 2)
  rw [card, h, pow_mul]

end ProCGroups.upperUnitriangular
