/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.CompatibleScalarSystems

/-!
# The two module structures over a limit of rings

A compatible inverse system and a compatible direct system have limits
which carry continuous actions of the inverse limit ring. Their actions
are given by the coordinate formulas of Ribes–Zalesskii, Lemma 5.1.4(a).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompatibleModules

open ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

attribute [local instance] stageModule isModuleSystem continuousSMul_stage

variable {I : Type*} [Preorder I] (L : InverseSystem (I := I))
  [∀ i, Ring (L.X i)] [IsRingSystem L]

variable (S : InverseSystem (I := I)) [∀ i, AddCommGroup (S.X i)]
  [∀ i, Module (L.X i) (S.X i)] [InverseCompatible L S]

variable {B : I → Type*} [∀ i, AddCommGroup (B i)] [∀ i, Module (L.X i) (B i)]
  (g : ∀ i j : I, i ≤ j → B i →+ B j) [DirectCompatible L g] [DirectedSystem B (g · · ·)]

/-- Projection of the action on the inverse limit is the action at that index. -/
theorem inverseLimit_smul (r : L.inverseLimit) (x : S.inverseLimit) (i : I) :
    S.projection i (r • x) = L.projection i r • S.projection i x := rfl

/-- The limit action on an inverse system of topological modules is continuous. -/
theorem continuousSMul_inverseLimit [∀ i, ContinuousSMul (L.X i) (S.X i)] :
    ContinuousSMul L.inverseLimit S.inverseLimit :=
  instContinuousSMulInverseLimitOfIsModuleSystem S

variable [IsDirectedOrder I] [Nonempty I]

/-- The direct limit of the original additive maps with its induced action
of the inverse limit ring. -/
abbrev discreteLimit := DirectLimit B (directLinear L g)

/-- On any representative, the action on the direct limit is given by the
corresponding coordinate of the scalar. -/
theorem directLimit_smul (r : L.inverseLimit) (i : I) (x : B i) :
    r • (⟦⟨i, x⟩⟧ : discreteLimit L g) = ⟦⟨i, L.projection i r • x⟩⟧ :=
  DirectLimit.smul_def i x r

omit [Nonempty I] in
/-- The underlying set of the direct limit is unchanged by bundling the
linear structure of the maps. -/
theorem discreteLimit_eq : discreteLimit L g = DirectLimit B g := rfl

/-- Continuity for the direct limit of discrete modules. -/
theorem continuousSMul_discreteLimit [∀ i, TopologicalSpace (B i)]
    [∀ i, DiscreteTopology (B i)] [∀ i, ContinuousSMul (L.X i) (B i)]
    [TopologicalSpace (discreteLimit L g)] [DiscreteTopology (discreteLimit L g)] :
    ContinuousSMul L.inverseLimit (discreteLimit L g) :=
  ModuleDirectLimit.continuousSMul_directLimit (directLinear L g)

end CompatibleModules

end CompletedGroupAlgebra
