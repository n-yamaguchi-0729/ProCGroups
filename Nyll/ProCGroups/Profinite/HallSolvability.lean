/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.HallSolvability
public import Nyll.ProCGroups.Profinite.SylowSpan

/-!
# Hall's criterion for prosolvability

Here a p-complement is a closed p′-Hall subgroup. This formulation
expresses both the condition on the index and the absence of p from
the subgroup order, including for infinite exponents.
-/

@[expose] public section

namespace ProCGroups

open ProC FiniteGroupClass ProC.OpenNormalSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- **Ribes–Zalesskii, Proposition 2.3.10.** A profinite group is
prosolvable exactly when it has a p′-Hall subgroup for every prime. -/
theorem prosolvable_iff_prime_complements :
    HasOpenNormalBasisInClass solvable G ↔
      ∀ p : ℕ, p.Prime → ∃ H : Subgroup G, IsProfiniteHall {p}ᶜ H := by
  refine ⟨fun h p _ ↦ (hasProfiniteHallTheory_of_prosolvable {p}ᶜ h).exists_hall, ?_⟩
  intro h W ho h1
  obtain ⟨U, hu⟩ := exists_openNormalSubgroup_sub_open_nhds_of_one ho h1
  refine ⟨U, hu, inferInstance, FiniteGroups.solvable_of_prime_complements ?_⟩
  intro p hp
  obtain ⟨H, hh⟩ := h p hp
  exact ⟨_, (isProfiniteHall_iff hh.isClosed).mp hh U⟩

/-- A profinite group is prosolvable exactly when it admits a
pairwise permuting family of Sylow subgroups, one for each prime. -/
theorem prosolvable_iff_exists_sylow_basis :
    HasOpenNormalBasisInClass solvable G ↔
      ∃ S : Nat.Primes → Subgroup G, IsProfiniteSylowBasis S := by
  refine ⟨exists_profiniteSylowBasis, ?_⟩
  rintro ⟨S, h⟩
  exact prosolvable_iff_prime_complements.mpr fun p _ ↦ ⟨_, h.isHall_span {p}ᶜ⟩

/-- Existence alone, for every prime set, is equivalent to all three
assertions of Hall theory for every prime set. -/
theorem hasHallTheory_iff_exists_hall :
    (∀ σ : Set ℕ, HasProfiniteHallTheory σ G) ↔
      ∀ σ : Set ℕ, ∃ H : Subgroup G, IsProfiniteHall σ H :=
  ⟨fun h σ ↦ (h σ).exists_hall, fun h σ ↦ hasProfiniteHallTheory_of_prosolvable σ
    (prosolvable_iff_prime_complements.mpr fun p _ ↦ h {p}ᶜ)⟩

end ProCGroups
