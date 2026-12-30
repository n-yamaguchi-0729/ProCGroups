/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Projectivity.Absolute
public import Nyll.GaloisCohomology.Dimension.Torsion

/-! # Torsion-freeness of projective profinite groups -/

@[expose] public section

namespace ContinuousCohomology

open ProCGroups ProCGroups.ProC ProCGroups.Categorical
open FreeProC.Characterization FreeProC.Characterization.EpimorphismClass FiniteGroupClass

/-- Ribes–Zalesskii, Corollary 7.7.6. A projective profinite group is torsion-free. -/
theorem isMulTorsionFree_of_projective {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (h : HasWeakLiftingProperty G (proC allFinite)) : IsMulTorsionFree G :=
  isMulTorsionFree_of_dimension_ne_top
    (ne_top_of_le_ne_top ENat.one_ne_top (dimension_le_one_iff_projective.mpr h))

end ContinuousCohomology
