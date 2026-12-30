/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.Hall
public import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Complements of finite Hall subgroups

A complementary set of primes recovers complementary subgroups without
assuming normality. When one Hall subgroup is normal, Schur–Zassenhaus
ensures the existence of the other one.
-/

@[expose] public section

namespace ProCGroups

open FiniteGroupClass

variable {G : Type*} [Group G] [Finite G] {N H : Subgroup G} {σ : Set ℕ}

/-- A complement has precisely the complementary prime support. -/
theorem IsFiniteHall.complement (hN : IsFiniteHall σ N) (h : N.IsComplement' H) :
    IsFiniteHall σᶜ H := by
  unfold IsFiniteHall
  rw [← h.symm.index_eq_card, h.index_eq_card, compl_compl]
  exact ⟨hN.2, hN.1⟩

/-- Hall subgroups for complementary prime sets form an exact factorization. -/
theorem IsFiniteHall.isComplement (hN : IsFiniteHall σ N) (hH : IsFiniteHall σᶜ H) :
    N.IsComplement' H := by
  have hc := hN.1.coprime_compl hH.1
  have hi := hN.2.coprime_compl hH.2
  have he : N.index = Nat.card H := by
    apply Nat.dvd_antisymm
    · exact hi.dvd_of_dvd_mul_right (H.card_mul_index.symm ▸ N.index_dvd_card)
    · exact hc.symm.dvd_of_dvd_mul_left (N.card_mul_index.symm ▸ H.card_subgroup_dvd_card)
  apply Subgroup.isComplement'_of_coprime _ hc
  rw [← he, N.card_mul_index]

/-- Schur–Zassenhaus in terms of Hall subgroups for complementary sets. -/
theorem IsFiniteHall.exists_complementary_hall [N.Normal] (hN : IsFiniteHall σ N) :
    ∃ H : Subgroup G, IsFiniteHall σᶜ H := by
  obtain ⟨H, hH⟩ := Subgroup.exists_right_complement'_of_coprime
    (N := N) (hN.1.coprime_compl hN.2)
  exact ⟨H, hN.complement hH⟩

end ProCGroups
