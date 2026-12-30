/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.FrobeniusCommutators

/-!
# Small primes in a profinite Frobenius complement

Divisibility by two forces the kernel to be abelian, and divisibility
by three forces nilpotency of class at most two. Both conclusions are
about the abstract group underlying the full profinite kernel.
-/

@[expose] public section

namespace ProCGroups.IsIsolatedSubgroup

open _root_.Subgroup _root_.MonoidHom

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {K H : Subgroup G} [K.Normal] {σ : Set ℕ}

/-- Each prime divisor of the order of the complement gives an
automorphism with trivial fixed subgroup and surjective commutator map. -/
theorem exists_kernel_automorphism (h : IsIsolatedSubgroup H) (hh : IsProfiniteHall σ H)
    (hk : IsProfiniteHall σᶜ K) {p : ℕ} [Fact p.Prime] (hd : p ∣ Nat.card H) :
    ∃ φ : MulAut K, φ ^ p = 1 ∧ FixedPointFree φ ∧ Function.Surjective (commutatorMap φ) := by
  have := h.finite_of_hall hh
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' p hd
  obtain ⟨ha', hn⟩ := orderOf_eq_prime_iff.mp ha
  have hn' : a.val ≠ 1 := fun he ↦ hn (Subtype.ext he)
  have hc := (hh.isComplement hk).symm
  have hf := h.fixedPointFree hc.disjoint
  refine ⟨MulAut.conjNormal a.val, ?_, ?_,
    hf.surjective_commutatorMap hk hh.isClosed hc a.property hn'⟩
  · rw [← map_pow, show a.val ^ p = 1 from congrArg Subtype.val ha', map_one]
  · exact fun x he ↦ Subtype.ext (hf _ a.property hn' _ x.property
      (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val he)))

/-- **Ribes–Zalesskii, Corollary 4.6.10(a).** A profinite Frobenius
kernel is abelian if the complement has even order. -/
theorem kernel_commutative_of_two_dvd (h : IsIsolatedSubgroup H)
    (hh : IsProfiniteHall σ H) (hk : IsProfiniteHall σᶜ K)
    (hd : 2 ∣ Nat.card H) : IsMulCommutative K := by
  obtain ⟨φ, he, _, hs⟩ := h.exists_kernel_automorphism hh hk hd
  exact commutative_of_surjective_commutatorMap_involution hs he

/-- **Ribes–Zalesskii, Corollary 4.6.10(b).** A profinite Frobenius
kernel is nilpotent of class at most two if the complement order is
divisible by three. -/
theorem kernel_nilpotent_of_three_dvd (h : IsIsolatedSubgroup H)
    (hh : IsProfiniteHall σ H) (hk : IsProfiniteHall σᶜ K)
    (hd : 3 ∣ Nat.card H) : ∃ _ : Group.IsNilpotent K, Group.nilpotencyClass K ≤ 2 := by
  obtain ⟨φ, he, _, hs⟩ := h.exists_kernel_automorphism hh hk hd
  exact nilpotent_of_surjective_commutatorMap_cube hs he

end ProCGroups.IsIsolatedSubgroup
