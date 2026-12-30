/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.ProcyclicInvariant
public import Mathlib.Data.Nat.Prime.Basic

/-! # Bounds on invariant characters from the arithmetic abelianization -/

public section

namespace ProCGroups.Abelian

variable {G B A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [Group B] [TopologicalSpace B] [T2Space B]
    [CommGroup A] [TopologicalSpace A] [T1Space A]

/-- The cardinality of the kernel on abelianizations annihilates every
invariant character on the original kernel, even without a splitting. -/
theorem pow_card_eq_one_of_procyclic_invariant (π : G →ₜ* B) (hs : Function.Surjective π)
    (b : B) (hb : Dense (Subgroup.zpowers b : Set B))
    (f : TopologicalAbelianization G →ₜ* B)
    (hf : ∀ g : G, f (TopologicalAbelianization.mk G g) = π g)
    (χ : π.toMonoidHom.ker →ₜ* A)
    (hχ : ∀ (g : G) (x : π.toMonoidHom.ker), χ (MulAut.conjNormal g x) = χ x)
    (x : π.toMonoidHom.ker) : χ x ^ Nat.card f.toMonoidHom.ker = 1 := by
  obtain ⟨D, _, hD⟩ := exists_commutative_supplement π hs b hb
  have hc : IsClosed (π.toMonoidHom.ker : Set G) :=
    (isClosed_singleton.preimage π.continuous)
  rw [← map_pow]
  apply eq_one_of_commutative_supplement π.toMonoidHom.ker hc χ hχ D hD
  let t : f.toMonoidHom.ker :=
    ⟨TopologicalAbelianization.mk G x.val, (hf x.val).trans x.property⟩
  rw [Subgroup.coe_pow, map_pow]
  exact congrArg Subtype.val (pow_card_eq_one' : t ^ Nat.card f.toMonoidHom.ker = 1)

omit [TopologicalSpace A] [T1Space A] in
/-- If a primary value has order dividing a positive integer `m`, the
crude exponent `m` suffices for a uniform bound by a power of the prime. -/
theorem pow_prime_eq_one_of_pow_eq_one {ℓ m : ℕ} (hℓ : ℓ.Prime) (hm : 0 < m)
    {a : A} (ha : a ^ m = 1) {n : ℕ} (hn : a ^ (ℓ ^ n) = 1) : a ^ (ℓ ^ m) = 1 := by
  have hd := orderOf_dvd_of_pow_eq_one ha
  obtain ⟨s, _, he⟩ := (Nat.dvd_prime_pow hℓ).mp (orderOf_dvd_of_pow_eq_one hn)
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [he]
  apply pow_dvd_pow
  exact le_trans (Nat.lt_two_pow_self (n := s)).le
    ((Nat.pow_le_pow_left hℓ.two_le s).trans (he ▸ Nat.le_of_dvd hm hd))

end ProCGroups.Abelian
