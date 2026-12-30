/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.SolvableKernel
public import Nyll.ProCGroups.Profinite.ProsolvableHall

/-!
# Schur–Zassenhaus with prosolvable kernel
-/

@[expose] public section

namespace ProCGroups

open FiniteGroupClass FiniteGroups ProC ProC.OpenNormalSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- Conjugacy in Schur–Zassenhaus when the normal Hall subgroup is
prosolvable. The complement need not be prosolvable. -/
theorem IsProfiniteHall.conjugate_complements_of_prosolvable_kernel
    {σ : Set ℕ} {N C H : Subgroup G} [hn : N.Normal] (hN : IsProfiniteHall σ N)
    (hs : HasOpenNormalBasisInClass solvable N)
    (hc : IsClosed (C : Set G)) (hh : IsClosed (H : Set G))
    (hC : N.IsComplement' C) (hH : N.IsComplement' H) :
    ∃ n ∈ N, C.map (MulAut.conj n).toMonoidHom = H := by
  apply exists_conjugator_of_quotient_images hc hh hN.isClosed
  intro U
  have := hn.map (quotientProj U).toMonoidHom (quotientProj_surjective U)
  have : Group.IsSolvable (N.map (quotientProj U).toMonoidHom) :=
    ((hasOpenNormalBasisInClass_subgroup_iff solvable_formation).mp hs U).2
  have h := (isProfiniteHall_iff hN.isClosed).mp hN U
  obtain ⟨n, he⟩ := conjugate_complements_of_solvable_kernel (h.1.coprime_compl h.2)
    (hN.complement_image hc hC U) (hN.complement_image hh hH U)
  exact ⟨n.val, n.property, he⟩

end ProCGroups
