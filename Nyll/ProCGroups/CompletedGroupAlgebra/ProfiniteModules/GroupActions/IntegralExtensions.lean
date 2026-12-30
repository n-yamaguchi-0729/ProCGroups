/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.IntegerAlgebra

/-!
# Integral extensions for profinite and discrete group modules

A profinite group action on a profinite abelian group extends uniquely
to the completed integral group ring. For discrete modules, torsion is
necessary and sufficient (Ribes–Zalesskii, Proposition 5.3.6(c,e)).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

open ProCGroups.Completion GroupAction

namespace IntegerGroupRing

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {M : Type*} [AddCommGroup M] [TopologicalSpace M] [DistribMulAction G M]
variable [CompactSpace G] [TotallyDisconnectedSpace G] [ContinuousSMul G M]

/-- Profinite group modules have a unique continuous extension to the
completed integral group ring. -/
theorem existsUnique_profinite [T2Space G] [IsTopologicalAddGroup M] [CompactSpace M]
    [T2Space M] [TotallyDisconnectedSpace M] :
    ∃! a : Module (CompletedGroupAlgebraCarrier ProfiniteInteger G) M, Extends G M a := by
  let _ := IntegerAction.profiniteModule (M := M)
  have := IntegerAction.continuous_profiniteModule (M := M)
  have := IntegerAction.smulCommClass (M := M) G
  exact existsUnique_of_continuousExtension GroupAction.existsUnique_profinite.exists

variable [DiscreteTopology M]

/-- Discrete torsion group modules have a unique continuous extension to
the completed integral group ring. -/
theorem existsUnique_discrete_torsion (h : IsAddTorsion M) :
    ∃! a : Module (CompletedGroupAlgebraCarrier ProfiniteInteger G) M, Extends G M a := by
  let _ := IntegerAction.torsionModule h
  have := IntegerAction.continuous_torsionModule h
  have := IntegerAction.smulCommClass (M := M) G
  exact existsUnique_of_continuousExtension GroupAction.existsUnique_discrete.exists

/-- A discrete group module comes from the completed integral group algebra
exactly when its underlying additive group is torsion. -/
theorem exists_discrete_iff_isAddTorsion :
    (∃ a : Module (CompletedGroupAlgebraCarrier ProfiniteInteger G) M, Extends G M a) ↔
      IsAddTorsion M :=
  ⟨fun ⟨_, h⟩ ↦ h.torsion, fun h ↦ (existsUnique_discrete_torsion h).exists⟩

end IntegerGroupRing

end CompletedGroupAlgebra
