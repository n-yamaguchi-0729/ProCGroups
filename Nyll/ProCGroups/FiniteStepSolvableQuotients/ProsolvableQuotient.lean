/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualCore
public import Nyll.ProCGroups.FiniteGroups.StandardClasses

/-! # The maximal prosolvable quotient of a topological group -/

@[expose] public section

namespace ProCGroups

/-- The maximal prosolvable quotient, using the existing closed residual core. -/
abbrev ProsolvableQuotient (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :=
  G ⧸ ProCGroups.ProC.proCResidualCore ProCGroups.FiniteGroupClass.solvable G

end ProCGroups
