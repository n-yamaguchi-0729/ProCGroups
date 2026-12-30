/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.CoprimeIndices

/-!
# Inheritance of prime complements

The existence of complements for all primes passes to each complement.
A normal prime-power subgroup in one complement lies in the core of
every other complement except possibly that for its own prime.
-/

@[expose] public section

namespace ProCGroups

open _root_.Subgroup FiniteGroupClass

variable {G : Type*} [Group G] [Finite G] {H K : Subgroup G} {p q r : ℕ}

/-- Complements at different primes have coprime indices. -/
theorem IsFiniteHall.coprime_index_of_ne (h : IsFiniteHall {p}ᶜ H)
    (hk : IsFiniteHall {q}ᶜ K) (hn : p ≠ q) : H.index.Coprime K.index := by
  apply h.2.coprime_compl
  apply hk.2.mono
  rw [compl_compl, compl_compl]
  rintro _ rfl hp
  exact hn (Set.mem_singleton_iff.mp hp).symm

/-- Every p-complement in a finite group having all prime complements
has all prime complements itself. -/
theorem IsFiniteHall.exists_prime_complements (h : IsFiniteHall {p}ᶜ H)
    (hall : ∀ q : ℕ, q.Prime → ∃ L : Subgroup G, IsFiniteHall {q}ᶜ L)
    (q : ℕ) (hq : q.Prime) : ∃ L : Subgroup H, IsFiniteHall {q}ᶜ L := by
  by_cases he : p = q
  · subst q
    refine ⟨⊤, ?_, ?_⟩
    · rw [card_top]
      exact h.1
    · rw [index_top]
      exact fun _ ht _ hd ↦ ht.not_dvd_one hd
  obtain ⟨L, hl⟩ := hall q hq
  exact ⟨L.subgroupOf H, hl.restrict_coprime (hl.coprime_index_of_ne h (Ne.symm he))⟩

/-- A normal r-subgroup of a p-complement belongs to the normal core
of every q-complement when q is different from p and r. -/
theorem IsFiniteHall.le_normalCore_of_prime_complement (h : IsFiniteHall {p}ᶜ H)
    (hk : IsFiniteHall {q}ᶜ K) (hpq : p ≠ q) {A : Subgroup H} [A.Normal]
    (hr : r.Prime) (ha : IsPGroup r A) (hrq : r ≠ q) :
    A ≤ K.normalCore.subgroupOf H := by
  have hc := hk.coprime_index_of_ne h hpq.symm
  apply le_normalCore_of_coprime_index hc
  apply relIndex_eq_one.mp
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨n, hn⟩ := ha.exists_card_eq
  have hs : IsSigmaNumber {q}ᶜ (Nat.card A) := by
    rw [hn]
    exact IsSigmaNumber.prime_pow_of_mem (fun h ↦ hrq (Set.mem_singleton_iff.mp h)) hr
  exact Nat.eq_one_of_dvd_coprimes (hs.coprime_compl (hk.restrict_coprime hc).2)
    (relIndex_dvd_card _ _) (relIndex_normal_dvd_index _ A)

end ProCGroups
