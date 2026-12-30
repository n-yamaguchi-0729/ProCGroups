/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Free.Presentation

/-!
# The canonical free profinite module

Use the inverse system of all finite discrete quotients of the generating
space. This supplies a functorial choice of module for a space with a
prescribed vanishing subset, without choosing a presentation.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace FreeModule

open ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

instance {X : Type*} [TopologicalSpace X] [CompactSpace X] (Q : (DiscreteQuotient X)ᵒᵈ) :
    Finite ((discreteQuotientSystem X).X Q) := by
  change Finite (Quotient (show DiscreteQuotient X from Q).toSetoid)
  infer_instance

instance {X : Type*} [TopologicalSpace X] (Q : (DiscreteQuotient X)ᵒᵈ) :
    DiscreteTopology ((discreteQuotientSystem X).X Q) := by
  change DiscreteTopology (Quotient (show DiscreteQuotient X from Q).toSetoid)
  infer_instance

variable (R : Type*) [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
  {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
  (Z : Set X)

/-- The inverse limit of coordinate modules on all finite quotients. -/
abbrev quotientLimit :=
  LimitModule R (discreteQuotientSystem X) (homeomorph_inverseLimit_discreteQuotientSystem X '' Z)

/-- The free profinite module on a profinite space with the designated
generators in `Z` set equal to zero. -/
def On := quotientLimit R Z

instance : TopologicalSpace (On R Z) := inferInstanceAs (TopologicalSpace (quotientLimit R Z))

instance : AddCommGroup (On R Z) := inferInstanceAs (AddCommGroup (quotientLimit R Z))

instance : Module R (On R Z) := inferInstanceAs (Module R (quotientLimit R Z))

instance : IsTopologicalAddGroup (On R Z) :=
  inferInstanceAs (IsTopologicalAddGroup (quotientLimit R Z))

instance : ContinuousSMul R (On R Z) := inferInstanceAs (ContinuousSMul R (quotientLimit R Z))

instance [T2Space R] : T2Space (On R Z) := inferInstanceAs (T2Space (quotientLimit R Z))

instance [T2Space R] [CompactSpace R] : CompactSpace (On R Z) :=
  inferInstanceAs (CompactSpace (quotientLimit R Z))

instance [TotallyDisconnectedSpace R] : TotallyDisconnectedSpace (On R Z) :=
  inferInstanceAs (TotallyDisconnectedSpace (quotientLimit R Z))

/-- The canonical map from the generating space to the free module. -/
def generator : X → On R Z :=
  presentedBasis R (discreteQuotientSystem X) Z (homeomorph_inverseLimit_discreteQuotientSystem X)

/-- The generators in the designated subset vanish. -/
theorem generator_zero {x : X} (hx : x ∈ Z) : generator R Z x = 0 :=
  presentedBasis_zero R (discreteQuotientSystem X) Z
    (homeomorph_inverseLimit_discreteQuotientSystem X) hx

/-- Continuity of the canonical generator map. -/
theorem continuous_generator : Continuous (generator R Z) :=
  continuous_presentedBasis R (discreteQuotientSystem X) Z
    (homeomorph_inverseLimit_discreteQuotientSystem X)

/-- The canonical generators topologically generate the module. -/
theorem dense_span_generator :
    Dense (Submodule.span R (Set.range (generator R Z)) : Set (On R Z)) :=
  dense_span_presentedBasis R (discreteQuotientSystem X) Z
    (homeomorph_inverseLimit_discreteQuotientSystem X)

end FreeModule

end CompletedGroupAlgebra
