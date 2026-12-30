/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Simple

/-! # Primary quotients of arbitrary torsion groups -/

@[expose] public section

namespace ProCGroups.Abelian

variable {A : Type*} [AddCommGroup A] {ℓ : ℕ}

/-- The subgroup of elements annihilated by an integer prime to `ℓ`. -/
def primeToTorsion (A : Type*) [AddCommGroup A] (ℓ : ℕ) : AddSubgroup A where
  carrier := {x | ∃ m : ℕ, ℓ.Coprime m ∧ m • x = 0}
  zero_mem' := ⟨1, Nat.coprime_one_right _, smul_zero _⟩
  add_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    refine ⟨m * n, hm.mul_right hn, ?_⟩
    rw [smul_add, mul_smul m n y, hy, smul_zero, add_zero, mul_comm, mul_smul, hx, smul_zero]
  neg_mem' := by
    rintro x ⟨m, hm, hx⟩
    exact ⟨m, hm, by rw [smul_neg, hx, neg_zero]⟩

/-- The quotient retains only the primary part, with no bounded exponent hypothesis. -/
theorem isAddPGroup_quotient_primeToTorsion (ht : IsAddTorsion A) (hℓ : ℓ.Prime) :
    IsAddPGroup ℓ (A ⧸ primeToTorsion A ℓ) := by
  intro x
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (primeToTorsion A ℓ) x
  obtain ⟨n, hn, he⟩ := (ht a).exists_nsmul_eq_zero
  obtain ⟨e, m, hm, hd⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' ℓ hℓ.ne_one
  refine ⟨e, ?_⟩
  rw [← map_nsmul]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨m, hℓ.coprime_iff_not_dvd.mpr hm, ?_⟩
  rw [← mul_smul, mul_comm, ← hd, he]

/-- All the primary quotients together separate elements. -/
theorem eq_zero_of_mem_primeToTorsion {a : A}
    (h : ∀ ℓ : ℕ, ℓ.Prime → a ∈ primeToTorsion A ℓ) : a = 0 := by
  by_contra ha
  obtain ⟨ℓ, hℓ, hd⟩ := Nat.exists_prime_and_dvd
    (show addOrderOf a ≠ 1 from mt AddMonoid.addOrderOf_eq_one_iff.mp ha)
  obtain ⟨_, hc, he⟩ := h ℓ hℓ
  exact (hℓ.coprime_iff_not_dvd.mp hc) (hd.trans (addOrderOf_dvd_of_nsmul_eq_zero he))

/-- A nontrivial finite primary abelian group has a quotient of order `ℓ`. -/
theorem exists_prime_order_quotient [Finite A] [Nontrivial A]
    (hℓ : ℓ.Prime) (hp : IsAddPGroup ℓ A) :
    ∃ H : AddSubgroup A, Nat.card (A ⧸ H) = ℓ := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : Finite (AddSubgroup A) :=
    Finite.of_injective (fun H : AddSubgroup A ↦ (H : Set A)) SetLike.coe_injective
  obtain ⟨H, hH, -⟩ := (eq_top_or_exists_le_coatom (⊥ : AddSubgroup A)).resolve_left bot_ne_top
  have hc := AddCommGroup.is_simple_iff_prime_card.mp
    (AddCommGroup.isSimpleAddGroup_iff_isCoatom.mpr hH)
  obtain ⟨n, hn⟩ := (hp.to_quotient H).exists_card_eq
  exact ⟨H, (Nat.prime_dvd_prime_iff_eq hc hℓ).mp (hc.dvd_of_dvd_pow hn.dvd)⟩

end ProCGroups.Abelian
