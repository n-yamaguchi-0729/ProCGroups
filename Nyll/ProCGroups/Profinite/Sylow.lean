/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.HallTransfer

/-!
# Sylow's theorems for profinite groups

The singleton case of Hall theory uses Mathlib's Sylow subgroups of the
finite quotients. A profinite Sylow subgroup need not be a torsion group.
-/

@[expose] public section

namespace ProCGroups

open FiniteGroupClass ProC ProC.OpenNormalSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] {p : ℕ} [Fact p.Prime]

/-- A closed subgroup is Sylow exactly when every finite quotient image
is a Sylow subgroup in the sense of Mathlib. -/
theorem isProfiniteSylow_iff {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    IsProfiniteSylow p H ↔ ∀ U : OpenNormalSubgroup G, ∃ P : Sylow p (G ⧸ (U : Subgroup G)),
      P.toSubgroup = H.map (quotientProj U).toMonoidHom :=
  (isProfiniteHall_iff hH).trans (forall_congr' fun _ ↦ isFiniteHall_singleton_iff)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- A profinite Sylow subgroup is pro-p. -/
theorem IsProfiniteSylow.proP {H : Subgroup G} (h : IsProfiniteSylow p H) :
    HasOpenNormalBasisInClass (pGroup p) H := by
  rw [← sigmaGroup_singleton_eq_pGroup]
  exact h.proSigma

variable [T2Space G]

/-- **Ribes–Zalesskii, Corollary 2.3.6(a).** Every profinite group has
a Sylow subgroup for every prime. -/
theorem exists_profiniteSylow (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (p : ℕ) [Fact p.Prime] :
    ∃ H : Subgroup G, IsProfiniteSylow p H :=
  (hasProfiniteHallTheory_of_quotients (G := G)
    (fun _ ↦ hasFiniteHallTheory_singleton p _)).exists_hall

/-- **Ribes–Zalesskii, Corollary 2.3.6(b).** Every pro-p subgroup is
contained in a Sylow subgroup. -/
theorem exists_profiniteSylow_ge {H : Subgroup G} (h : HasOpenNormalBasisInClass (pGroup p) H) :
    ∃ K : Subgroup G, H ≤ K ∧ IsProfiniteSylow p K := by
  rw [← sigmaGroup_singleton_eq_pGroup] at h
  exact (hasProfiniteHallTheory_of_quotients (G := G)
    (fun _ ↦ hasFiniteHallTheory_singleton p _)).exists_over H h

/-- **Ribes–Zalesskii, Corollary 2.3.6(c).** All pro-p Sylow subgroups
are conjugate. -/
theorem IsProfiniteSylow.conjugate {H K : Subgroup G} (h : IsProfiniteSylow p H)
    (k : IsProfiniteSylow p K) : ∃ g : G, H.map (MulAut.conj g).toMonoidHom = K :=
  (hasProfiniteHallTheory_of_quotients (G := G)
    (fun _ ↦ hasFiniteHallTheory_singleton p _)).conjugate H K h k

end ProCGroups
