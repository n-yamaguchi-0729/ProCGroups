/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.StrongCompleteness.AbstractIndex
public import Nyll.ProCGroups.Profinite.HallSolvability
public import Nyll.ProCGroups.Profinite.HallComplements

/-!
# Solvability of abstract finite images

Complementary Hall subgroups descend through abstract epimorphisms
onto finite groups, since their images have coprime orders and still
factor the target.
-/

@[expose] public section

namespace ProCGroups

open ProC ProC.OpenNormalSubgroup Supernatural

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

open FiniteGroupClass

variable {A : Type v} [Group A] [Finite A] {σ : Set ℕ} {H K : Subgroup G}

/-- Abstract finite images of a pro-σ group have order supported on σ. -/
theorem isSigmaNumber_of_surjective (hG : HasOpenNormalBasisInClass (sigmaGroup σ) G)
    (f : G →* A) (hf : Function.Surjective f) : IsSigmaNumber σ (Nat.card A) := by
  intro p hp hn hd
  obtain ⟨U, hu⟩ := exists_prime_dvd_openIndex_of_surjective f hf hp hd
  exact (hG.quotient_mem (sigmaGroup_formation σ) U).2 p hp hn hu

/-- A complementary pair of profinite Hall subgroups maps to a
complementary pair of finite Hall subgroups, without continuity. -/
theorem IsProfiniteHall.abstract_image (hH : IsProfiniteHall σ H)
    (hK : IsProfiniteHall σᶜ K) (f : G →* A) (hf : Function.Surjective f) :
    IsFiniteHall σ (H.map f) ∧ IsFiniteHall σᶜ (K.map f) := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isClosed.isCompact
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isClosed.isCompact
  have hh := isSigmaNumber_of_surjective hH.proSigma (f.subgroupMap H)
    (f.subgroupMap_surjective H)
  have hk := isSigmaNumber_of_surjective hK.proSigma (f.subgroupMap K)
    (f.subgroupMap_surjective K)
  have hc : (H.map f).IsComplement' (K.map f) := by
    apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
      (Subgroup.disjoint_of_coprime_natCard (hh.coprime_compl hk))
    apply Set.eq_univ_iff_forall.mpr
    intro a
    obtain ⟨g, rfl⟩ := hf a
    obtain ⟨⟨x, y⟩, rfl⟩ := (hH.isComplement hK).2 g
    exact ⟨f x, Subgroup.mem_map_of_mem f x.property, f y,
      Subgroup.mem_map_of_mem f y.property, (map_mul f x.val y.val).symm⟩
  have hs : IsFiniteHall σ (H.map f) := ⟨hh, hc.symm.index_eq_card.symm ▸ hk⟩
  exact ⟨hs, hs.complement hc⟩

/-- **Ribes–Zalesskii, Corollary 4.2.4.** Every abstract finite image
of a prosolvable group is solvable. -/
theorem solvable_of_prosolvable_surjective (hG : HasOpenNormalBasisInClass solvable G)
    (f : G →* A) (hf : Function.Surjective f) : Group.IsSolvable A := by
  apply FiniteGroups.solvable_of_prime_complements
  intro p _
  obtain ⟨P, hp⟩ := (hasProfiniteHallTheory_of_prosolvable {p} hG).exists_hall
  obtain ⟨K, hk⟩ := (hasProfiniteHallTheory_of_prosolvable {p}ᶜ hG).exists_hall
  exact ⟨K.map f, (hp.abstract_image hk f hf).2⟩

end ProCGroups
