/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Embedding.ProPExtensions

/-!
# Cohomological p-dimension one and embedding problems

The five tests of Ribes–Zalesskii are stated together. The elementary
embedding problems have finite covering group, but the elementary
extension test permits arbitrary profinite covering groups.
-/

@[expose] public section

namespace ContinuousCohomology

open ProCGroups.FreeProC.Characterization ProCGroups.FiniteGroupClass

universe u

/-- **Ribes–Zalesskii, Theorem 7.5.1.** The cohomological p-dimension
bound, the two weak solution tests, and the two extension splitting
tests are equivalent. -/
theorem pDimension_le_one_tfae (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (p : ℕ) [Fact p.Prime] :
    List.TFAE [pDimension G p ≤ 1, SolvesFiniteElementaryProblems G p,
      SplitsElementaryExtensions G p, HasWeakLiftingProperty G (proPKernelCovers p),
      SplitsProKernelExtensions G (pGroup p)] := by
  have hp : p.Prime := Fact.out
  have hab := pDimension_le_one_iff_finite_elementary_lifts (G := G) hp
  have hac := pDimension_le_one_iff_splits_elementary_extensions (G := G) hp
  have had := pDimension_le_one_iff_pro_p_lifting (G := G) (p := p)
  rw [List.tfae_cons_cons, List.tfae_cons_cons, List.tfae_cons_cons, List.tfae_cons_cons]
  exact ⟨hab, hab.symm.trans hac, hac.symm.trans had, weakLifting_iff_splits_proKernel,
    List.tfae_singleton _⟩

end ContinuousCohomology
