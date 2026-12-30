/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.IsolatedQuotients
public import Nyll.ProCGroups.FiniteGroups.FrobeniusPrimeSubgroups
public import Nyll.ProCGroups.FiniteGroups.CyclicOrQuaternion

/-!
# Sylow subgroups of profinite Frobenius complements

A proper finite image recovers the entire complement up to isomorphism.
The p-subgroup restrictions for finite Frobenius groups therefore apply
without any hypothesis on the order of the ambient profinite group.
-/

@[expose] public section

namespace ProCGroups.IsIsolatedSubgroup

open FiniteGroups ProC.OpenNormalSubgroup _root_.Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {H : Subgroup G} {σ : Set ℕ} {p : ℕ} [Fact p.Prime]

/-- A profinite Frobenius complement embeds as a Frobenius complement
in a finite quotient. -/
theorem exists_isolated_image (h : IsIsolatedSubgroup H) (hh : IsProfiniteHall σ H) :
    ∃ U : OpenNormalSubgroup G, IsIsolatedSubgroup (H.map (quotientProj U).toMonoidHom) ∧
      Function.Injective ((quotientProj U).toMonoidHom.subgroupMap H) := by
  obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr h.ne_top)
  obtain ⟨U, hu⟩ := not_forall.mp (mt
    (mem_closed_iff_forall_openNormal_quotient hh.isClosed).mpr hx)
  have ht : H.map (quotientProj U).toMonoidHom ≠ ⊤ := fun he ↦
    hu (show quotientProj U x ∈ H.map (quotientProj U).toMonoidHom from he.symm ▸ mem_top _)
  refine ⟨U, h.map_of_ne_top hh _ (quotientProj_surjective U) ht, ?_⟩
  exact fun _ _ he ↦ h.injective_of_map_ne_top hh _ (quotientProj_surjective U) ht
    (congrArg Subtype.val he)

/-- The order-p subgroup of a nontrivial p-subgroup is unique. -/
theorem primeTorsion_of_hall (h : IsIsolatedSubgroup H) (hh : IsProfiniteHall σ H)
    {P : Subgroup H} (hP : IsPGroup p P) : HasCyclicPrimeTorsion p P := by
  obtain ⟨U, hu, hi⟩ := h.exists_isolated_image hh
  exact hu.hasCyclicPrimeTorsion
    (((quotientProj U).toMonoidHom.subgroupMap H).comp P.subtype)
    (hi.comp P.subtype_injective) hP

/-- **Ribes–Zalesskii, Lemma 4.6.4(b).** Each Sylow subgroup is cyclic
or, at the prime two, generalized quaternion. -/
theorem sylow_cyclic_or_quaternion (h : IsIsolatedSubgroup H) (hh : IsProfiniteHall σ H)
    (S : Sylow p H) : IsCyclic S ∨
      p = 2 ∧ ∃ k : ℕ, 0 < k ∧ Nonempty (QuaternionGroup (2 ^ k) ≃* S) := by
  have := h.finite_of_hall hh
  exact (h.primeTorsion_of_hall hh S.isPGroup).isCyclic_or_quaternion S.isPGroup

/-- The uniqueness assertion for primes dividing the complement order. -/
theorem sylow_unique_subgroup (h : IsIsolatedSubgroup H) (hh : IsProfiniteHall σ H)
    (S : Sylow p H) (hd : p ∣ Nat.card H) : ∃! L : Subgroup S, Nat.card L = p := by
  have := h.finite_of_hall hh
  apply (h.primeTorsion_of_hall hh S.isPGroup).existsUnique_subgroup
  exact S.isPGroup.card_eq_or_dvd.resolve_left
    (mt card_eq_one.mp (S.ne_bot_of_dvd_card hd))

end ProCGroups.IsIsolatedSubgroup
