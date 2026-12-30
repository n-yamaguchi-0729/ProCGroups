/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.Data.Fintype.Pigeonhole

/-! # Finite sets with two reciprocal symmetries -/

public section

universe u

open Function

namespace ProCGroups.Abelian

variable {A : Type u} [CommGroup A]

/-- Two reciprocal operations preserving the same finite set
of weights up to torsion have centers differing by torsion. -/
theorem isOfFinOrder_div_of_reflections {S : Set A} (hs : S.Finite)
    {a b : A} (ha : a ∈ S) (hb : b ∈ S)
    (ra : ∀ x ∈ S, ¬IsOfFinOrder (a / x) → a / x ∈ S)
    (rb : ∀ x ∈ S, ¬IsOfFinOrder (b / x) → b / x ∈ S) :
    IsOfFinOrder (a / b) := by
  let q := QuotientGroup.mk' (CommGroup.torsion A)
  let T := insert 1 (q '' S)
  have ht : T.Finite := (hs.image q).insert _
  have h (c : A) (hc : c ∈ S)
      (r : ∀ x ∈ S, ¬IsOfFinOrder (c / x) → c / x ∈ S) :
      ∀ y ∈ T, q c / y ∈ T := by
    rintro _ (rfl | ⟨x, hx, rfl⟩)
    · rw [div_one]
      exact Set.mem_insert_of_mem _ ⟨c, hc, rfl⟩
    rw [← map_div]
    by_cases he : IsOfFinOrder (c / x)
    · exact Set.mem_insert_iff.mpr (Or.inl
        ((QuotientGroup.eq_one_iff _).mpr ((CommGroup.mem_torsion _).mpr he)))
    exact Set.mem_insert_of_mem _ ⟨_, r x hx he, rfl⟩
  have hpow (n : ℕ) : q (a / b) ^ n ∈ T := by
    induction n with
    | zero => rw [pow_zero]; exact Set.mem_insert _ _
    | succ n ih =>
      have hz := h a ha ra _ (h b hb rb _ ih)
      have he : q a / (q b / q (a / b) ^ n) = q (a / b) ^ (n + 1) := by
        rw [pow_succ', map_div]
        simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
        ac_rfl
      exact he ▸ hz
  have : Finite T := ht
  obtain ⟨m, n, hmn, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ ↦ (⟨_, hpow i⟩ : T))
  apply (CommGroup.mem_torsion _).mp
  apply (QuotientGroup.eq_one_iff _).mp
  apply IsOfFinOrder.eq_one'
  by_contra hne
  exact hmn ((pow_inj_iff_of_orderOf_eq_zero (orderOf_eq_zero_iff.mpr hne)).mp
    (congrArg Subtype.val he))

end ProCGroups.Abelian
