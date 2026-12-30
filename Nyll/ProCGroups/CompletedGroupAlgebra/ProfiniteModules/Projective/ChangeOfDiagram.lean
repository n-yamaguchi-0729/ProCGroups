/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.Definitions
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-!
# Transporting lifting and extension problems

The test objects of a lifting or extension problem can be replaced by
isomorphic modules without changing solvability.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

variable {R M A B : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [AddCommGroup A] [Module R A] [TopologicalSpace A] [AddCommGroup B] [Module R B]
  [TopologicalSpace B]
variable {A' B' : Type*} [AddCommGroup A'] [Module R A'] [TopologicalSpace A']
  [AddCommGroup B'] [Module R B'] [TopologicalSpace B']

/-- The extension property is preserved by isomorphisms of test objects. -/
theorem HasModuleExtension.congr (h : HasModuleExtension R M A B)
    (e : A ≃L[R] A') (d : B ≃L[R] B') : HasModuleExtension R M A' B' := by
  intro i hi f
  let j := d.symm.toContinuousLinearMap.comp (i.comp e.toContinuousLinearMap)
  have hj : Function.Injective j := d.symm.injective.comp (hi.comp e.injective)
  obtain ⟨g, hg⟩ := h j hj (f.comp e.toContinuousLinearMap)
  refine ⟨g.comp d.symm.toContinuousLinearMap, ContinuousLinearMap.ext fun x ↦ ?_⟩
  obtain ⟨a, rfl⟩ := e.surjective x
  exact DFunLike.congr_fun hg a

/-- The lifting property is preserved by isomorphisms of test objects. -/
theorem HasModuleLifting.congr (h : HasModuleLifting R M A B)
    (e : A ≃L[R] A') (d : B ≃L[R] B') : HasModuleLifting R M A' B' := by
  intro p hp f
  let q := e.symm.toContinuousLinearMap.comp (p.comp d.toContinuousLinearMap)
  have hq : Function.Surjective q := e.symm.surjective.comp (hp.comp d.surjective)
  obtain ⟨g, hg⟩ := h q hq (e.symm.toContinuousLinearMap.comp f)
  refine ⟨d.toContinuousLinearMap.comp g, ContinuousLinearMap.ext fun x ↦ ?_⟩
  exact e.symm.injective (DFunLike.congr_fun hg x)

/-- A retract inherits the extension property. -/
theorem HasModuleExtension.retract {Q : Type*} [AddCommGroup Q] [Module R Q]
    [TopologicalSpace Q] (h : HasModuleExtension R M A B)
    (e : Q →L[R] M) (r : M →L[R] Q) (hr : Function.LeftInverse r e) :
    HasModuleExtension R Q A B := by
  intro i hi f
  obtain ⟨g, hg⟩ := h i hi (e.comp f)
  exact ⟨r.comp g, ContinuousLinearMap.ext fun x ↦
    (congrArg r (DFunLike.congr_fun hg x)).trans (hr (f x))⟩

/-- A retract inherits the lifting property. -/
theorem HasModuleLifting.retract {P : Type*} [AddCommGroup P] [Module R P]
    [TopologicalSpace P] (h : HasModuleLifting R M A B)
    (e : P →L[R] M) (r : M →L[R] P) (hr : Function.LeftInverse r e) :
    HasModuleLifting R P A B := by
  intro p hp f
  obtain ⟨g, hg⟩ := h p hp (f.comp r)
  exact ⟨g.comp e, ContinuousLinearMap.ext fun x ↦
    (DFunLike.congr_fun hg (e x)).trans (congrArg f (hr x))⟩

end CompletedGroupAlgebra
