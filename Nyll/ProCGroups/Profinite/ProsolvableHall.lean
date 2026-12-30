/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.SolvableHall
public import Nyll.ProCGroups.FiniteGroups.Solvable
public import Nyll.ProCGroups.Profinite.HallQuotients

/-!
# P. Hall's theorem and coprime extensions with prosolvable quotient

Complements are shown conjugate by an element of the kernel even when
only the quotient is prosolvable.
-/

@[expose] public section

namespace ProCGroups

open FiniteGroupClass FiniteGroups ProC ProC.OpenNormalSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- **Ribes–Zalesskii, Corollary 2.3.7.** Hall subgroups exist, contain
all pro-σ subgroups up to conjugacy, and form a single conjugacy class. -/
theorem hasProfiniteHallTheory_of_prosolvable (σ : Set ℕ)
    (h : HasOpenNormalBasisInClass solvable G) : HasProfiniteHallTheory σ G := by
  apply hasProfiniteHallTheory_of_quotients
  intro U
  have : Group.IsSolvable (G ⧸ (U : Subgroup G)) := (h.quotient_mem solvable_formation U).2
  exact hasFiniteHallTheory_of_solvable σ _

/-- Conjugacy in Schur–Zassenhaus for a prosolvable quotient. The
conjugator can be taken in the closed normal Hall subgroup. -/
theorem IsProfiniteHall.conjugate_complements_of_prosolvable_quotient
    {σ : Set ℕ} {N C H : Subgroup G} [hn : N.Normal] (hN : IsProfiniteHall σ N)
    (hq : HasOpenNormalBasisInClass solvable (G ⧸ N))
    (hc : IsClosed (C : Set G)) (hh : IsClosed (H : Set G))
    (hC : N.IsComplement' C) (hH : N.IsComplement' H) :
    ∃ n ∈ N, C.map (MulAut.conj n).toMonoidHom = H := by
  have hs := hq.ofContinuousMulEquiv (complementEquivQuotient hN.isClosed hh hH).symm
  apply exists_conjugator_of_quotient_images hc hh hN.isClosed
  intro U
  have := hn.map (quotientProj U).toMonoidHom (quotientProj_surjective U)
  have : Group.IsSolvable (H.map (quotientProj U).toMonoidHom) :=
    ((hasOpenNormalBasisInClass_subgroup_iff solvable_formation).mp hs U).2
  have h := (isProfiniteHall_iff hN.isClosed).mp hN U
  obtain ⟨n, he⟩ := conjugate_complements_of_solvable (h.1.coprime_compl h.2)
    (hN.complement_image hc hC U) (hN.complement_image hh hH U)
  exact ⟨n.val, n.property, he⟩

end ProCGroups
