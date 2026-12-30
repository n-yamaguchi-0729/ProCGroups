/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Pointed.FreeSystemLimit

/-!
# A finite-alphabet model over all discrete quotients

Each pointed profinite space gives a directed system of finite
quotient spaces with surjective transitions. Its free groups have
finite bases obtained by removing the respective basepoints.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC.Space

open FiniteGroupClass Generation InverseSystems ProC

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation)
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] (b : X)

omit [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] in
/-- The maps between discrete quotients are surjective. -/
theorem discreteSystem_surjective {Q R : OrderDual (DiscreteQuotient X)} (h : Q ≤ R) :
    Function.Surjective ((discreteQuotientSystem X).map h) := by
  intro q
  obtain ⟨x, rfl⟩ := (Q : DiscreteQuotient X).proj_surjective q
  exact ⟨(R : DiscreteQuotient X).proj x, DiscreteQuotient.ofLE_proj h x⟩

/-- The system of free groups over the finite quotients of a pointed space. -/
abbrev discreteFreeSystem : InverseSystem (I := OrderDual (DiscreteQuotient X)) :=
  freeSystem hC (discreteQuotientSystem X)
    (homeomorph_inverseLimit_discreteQuotientSystem X b)
    (fun h ↦ Or.inr (discreteSystem_surjective h))

instance : IsGroupSystem (discreteFreeSystem hC b) :=
  instIsGroupSystemFreeSystem hC (discreteQuotientSystem X)
    (homeomorph_inverseLimit_discreteQuotientSystem X b)
    (fun h ↦ Or.inr (discreteSystem_surjective h))

/-- All transitions between the free groups on discrete quotients are onto. -/
theorem discreteFreeSystem_surjective {Q R : OrderDual (DiscreteQuotient X)} (h : Q ≤ R) :
    Function.Surjective ((discreteFreeSystem hC b).map h) :=
  transition_surjective _ _ _ _ h (discreteSystem_surjective h)

/-- Each stage is free on the finite set obtained by removing the image
of the basepoint from the quotient space. -/
theorem discreteFreeSystem_isFree (Q : DiscreteQuotient X) :
    IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) {x : Q // x ≠ Q.proj b}
      ((discreteFreeSystem hC b).X (OrderDual.toDual Q))
      (fun x ↦ generator hC {Q.proj b} x.val) :=
  freeOnFinitePointedDiscreteSpace_has_convergingSetBasis (pointedFree hC (Q.proj b))

end ProCGroups.FreeProC.Space
