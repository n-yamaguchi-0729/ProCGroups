/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.ProjectiveCriterion
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Free.Bundled

/-!
# Lifting from profinite modules with a free basis

For a surjection of discrete modules we may choose a continuous section
preserving zero as a map of spaces. Lifting the basis by this section
suffices for the finite criterion for projectivity.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace FreeModule

universe v w

variable {R X : Type*} [Ring R] [TopologicalSpace X]
variable {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M]
variable {Z : Set X} {ι : X → M}

/-- Choose a section fixing zero as a map of pointed sets. -/
theorem exists_pointed_section {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N]
    (p : N →L[R] M) (hp : Function.Surjective p) :
    ∃ s : M → N, Function.RightInverse s p ∧ s 0 = 0 := by
  classical
  let s : M → N := fun x ↦ if x = 0 then 0 else Function.surjInv hp x
  refine ⟨s, fun x ↦ ?_, ite_eq_left rfl⟩
  dsimp only [s]
  split
  · exact (map_zero p).trans (Eq.symm ‹x = 0›)
  · exact Function.surjInv_eq hp x

/-- The extension properties of a generating family for each term of a
discrete diagram yield the lifting property for that diagram. -/
theorem HasLiftTo.lifting {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology A]
    (ha : HasLiftTo R Z ι A) (hb : HasLiftTo R Z ι B)
    (hc : Continuous ι) (hz : ∀ x ∈ Z, ι x = 0) : HasModuleLifting R M A B := by
  intro p hp f
  obtain ⟨s, hs, hs0⟩ := exists_pointed_section p hp
  have hg : Continuous (s ∘ f ∘ ι) := continuous_of_discreteTopology.comp (f.continuous.comp hc)
  have h0 : ∀ x ∈ Z, (s ∘ f ∘ ι) x = 0 := fun x hx ↦
    (congrArg s ((congrArg f (hz x hx)).trans (map_zero f))).trans hs0
  obtain ⟨g, he, _⟩ := hb _ hg h0
  refine ⟨g, ha.ext hc hz fun x ↦ ?_⟩
  exact (congrArg p (he x)).trans (hs _)

variable [TopologicalSpace R]

/-- A module with generators satisfying the extension property for every
profinite target in a fixed universe. -/
def IsFreeOn (R : Type*) [Ring R] [TopologicalSpace R] {X : Type*} [TopologicalSpace X]
    (Z : Set X) {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M] (ι : X → M) :
    Prop :=
  Continuous ι ∧ (∀ x ∈ Z, ι x = 0) ∧
    ∀ (A : Type w) [AddCommGroup A] [Module R A] [TopologicalSpace A]
      [IsTopologicalAddGroup A] [ContinuousSMul R A] [CompactSpace A] [T2Space A]
      [TotallyDisconnectedSpace A], HasLiftTo R Z ι A

/-- A free family yields every finite lifting, for pointed or unpointed
generating spaces. -/
theorem IsFreeOn.finiteLifting (h : IsFreeOn.{w} R Z ι) : FiniteLifting.{w} R M := by
  intro A B _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact (h.2.2 A).lifting (h.2.2 B) h.1 h.2.1

/-- Free profinite modules are projective (Ribes–Zalesskii, Proposition
5.4.2(a)). -/
theorem IsFreeOn.projective [CompactSpace R] [CompactSpace M] [IsTopologicalAddGroup M]
    [TotallyDisconnectedSpace M] [ContinuousSMul R M]
    (h : IsFreeOn.{w} R Z ι) : ProfiniteProjective.{v} R M :=
  h.finiteLifting.projective

end FreeModule

end CompletedGroupAlgebra
