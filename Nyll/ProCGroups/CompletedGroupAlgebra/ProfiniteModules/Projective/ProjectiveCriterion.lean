/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.DualDiagrams

/-!
# Finite tests for projective profinite modules

Dualizing finite lifting problems gives the finite extension test on the
discrete character module. Its injectivity gives the full lifting property
back on the original module (Ribes–Zalesskii, Lemma 5.4.1).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

universe w v

variable {R P : Type*} [Ring R] [TopologicalSpace R] [AddCommGroup P] [Module R P]
  [TopologicalSpace P]

/-- A retract of a projective profinite module is projective. -/
theorem ProfiniteProjective.retract {A : Type*} [AddCommGroup A] [Module R A]
    [TopologicalSpace A] (h : ProfiniteProjective.{w} R P)
    (e : A →L[R] P) (r : P →L[R] A) (hr : Function.LeftInverse r e) :
    ProfiniteProjective.{w} R A := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact (h X Y).retract e r hr

/-- The dual of a module satisfying the finite lifting test satisfies the
finite extension test over the opposite ring. -/
theorem FiniteLifting.dual [LocallyCompactSpace P] [ContinuousConstSMul R P]
    (h : FiniteLifting.{w} R P) : FiniteExtension.{v} Rᵐᵒᵖ (ModuleDual P) := by
  intro A B _ _ _ _ _ _ _ _ _ _ _ _ _ _
  apply HasModuleLifting.dual_extension
  exact h.lifting

variable [CompactSpace R] [CompactSpace P] [IsTopologicalAddGroup P]
  [TotallyDisconnectedSpace P] [ContinuousSMul R P]

/-- Extensions into the character module suffice to lift mappings from the
original profinite module. -/
theorem DiscreteInjective.projective_of_dual
    (h : DiscreteInjective.{w} Rᵐᵒᵖ (ModuleDual P)) : ProfiniteProjective.{v} R P := by
  intro A B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  apply HasModuleExtension.profinite_lifting
  exact h.extension

/-- The finite lifting test implies projectivity. -/
theorem FiniteLifting.projective (h : FiniteLifting.{w} R P) : ProfiniteProjective.{v} R P :=
  DiscreteInjective.projective_of_dual
    (show DiscreteInjective.{w} Rᵐᵒᵖ (ModuleDual P) from
      (h.dual : FiniteExtension.{w} Rᵐᵒᵖ (ModuleDual P)).injective)

/-- Projectivity of a profinite module is equivalent to the finite lifting
property (Ribes–Zalesskii, Lemma 5.4.1). -/
theorem profiniteProjective_iff_finiteLifting :
    ProfiniteProjective.{v} R P ↔ FiniteLifting.{w} R P :=
  ⟨fun h ↦ h.finite.changeUniverse, fun h ↦ h.projective⟩

/-- Projectivity extends across choices of the universe of test diagrams. -/
theorem ProfiniteProjective.changeUniverse (h : ProfiniteProjective.{w} R P) :
    ProfiniteProjective.{v} R P :=
  h.finite.projective

/-- A profinite module is projective if and only if its discrete character
module is injective. -/
theorem profiniteProjective_iff_dual_injective :
    ProfiniteProjective.{v} R P ↔ DiscreteInjective.{w} Rᵐᵒᵖ (ModuleDual P) :=
  ⟨fun h ↦ (h.finite.dual : FiniteExtension.{w} Rᵐᵒᵖ (ModuleDual P)).injective,
    fun h ↦ h.projective_of_dual⟩

/-- Projectivity solves lifting problems with test objects in distinct universes. -/
theorem ProfiniteProjective.lifting {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalAddGroup A] [IsTopologicalAddGroup B] [ContinuousSMul R A]
    [ContinuousSMul R B] [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B]
    [TotallyDisconnectedSpace A] [TotallyDisconnectedSpace B]
    (h : ProfiniteProjective.{w} R P) : HasModuleLifting R P A B :=
  HasModuleExtension.profinite_lifting
    (FiniteExtension.extend (h.finite.dual : FiniteExtension.{w} Rᵐᵒᵖ (ModuleDual P)))

end CompletedGroupAlgebra
