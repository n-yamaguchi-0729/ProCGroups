/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.Index

/-!
# Presentations of generalized quaternion groups

The two cosets are represented by the constructors of `QuaternionGroup`.
A cyclic subgroup of index two together with a lift of the nontrivial
coset satisfying the conjugation and square relations gives an isomorphism.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open Multiplicative QuaternionGroup _root_.Subgroup

variable {P : Type*} [Group P] {n : ℕ}

/-- Realize the quaternion relations as a homomorphism out of the
generalized quaternion group. -/
def quaternionHom (r : Multiplicative (ZMod (2 * n)) →* P) (x : P)
    (hc : ∀ i, r (ofAdd i) * x = x * (r (ofAdd i))⁻¹)
    (hs : x ^ 2 = r (ofAdd (n : ZMod (2 * n)))) : QuaternionGroup n →* P where
  toFun
    | a i => r (ofAdd i)
    | xa i => x * r (ofAdd i)
  map_one' := map_one r
  map_mul' := by
    rintro (i | i) (j | j)
    · change r (ofAdd (i + j)) = r (ofAdd i) * r (ofAdd j)
      rw [ofAdd_add, map_mul]
    · change x * r (ofAdd (j - i)) = r (ofAdd i) * (x * r (ofAdd j))
      rw [← mul_assoc, hc, mul_assoc, sub_eq_neg_add, ofAdd_add, ofAdd_neg, map_mul, map_inv]
    · change x * r (ofAdd (i + j)) = x * r (ofAdd i) * r (ofAdd j)
      rw [ofAdd_add, map_mul, mul_assoc]
    · change r (ofAdd (↑n + j - i)) = x * r (ofAdd i) * (x * r (ofAdd j))
      rw [add_sub_assoc, ofAdd_add, map_mul, ← hs, sub_eq_neg_add, ofAdd_add,
        ofAdd_neg, map_mul, map_inv, sq, mul_assoc x, mul_assoc x (r _),
        ← mul_assoc (r _), hc, mul_assoc x]

/-- The quaternion presentation is exact when the cyclic group maps
isomorphically onto a subgroup of index two. -/
theorem nonempty_quaternionEquiv [Finite P] [NeZero n] {A : Subgroup P}
    (e : Multiplicative (ZMod (2 * n)) ≃* A) (hi : A.index = 2)
    {x : P} (hx : x ∉ A) (hc : ∀ y ∈ A, y * x = x * y⁻¹)
    (hs : x ^ 2 = (e (ofAdd (n : ZMod (2 * n)))).val) :
    Nonempty (QuaternionGroup n ≃* P) := by
  let φ := quaternionHom (A.subtype.comp e.toMonoidHom) x
    (fun i ↦ hc _ (e (ofAdd i)).property) hs
  have hs' : Function.Surjective φ := by
    intro g
    by_cases hg : g ∈ A
    · obtain ⟨i, he⟩ := e.surjective ⟨g, hg⟩
      exact ⟨a i.toAdd, congrArg Subtype.val he⟩
    · have hm : x⁻¹ * g ∈ A := (mul_mem_iff_of_index_two hi).mpr
        (iff_of_false (mt A.inv_mem_iff.mp hx) hg)
      obtain ⟨i, he⟩ := e.surjective ⟨x⁻¹ * g, hm⟩
      exact ⟨xa i.toAdd, (congrArg (fun b : A ↦ x * b.val) he).trans (mul_inv_cancel_left x g)⟩
  let : Fintype P := Fintype.ofFinite P
  have hcard : Nat.card A = 2 * n := by
    rw [Nat.card_congr e.symm.toEquiv, Nat.card_congr toAdd, Nat.card_eq_fintype_card,
      ZMod.card]
  refine ⟨MulEquiv.ofBijective φ ((Fintype.bijective_iff_surjective_and_card φ).mpr
    ⟨hs', ?_⟩)⟩
  rw [QuaternionGroup.card, ← Nat.card_eq_fintype_card, ← A.card_mul_index, hcard, hi]
  omega

end ProCGroups.FiniteGroups
