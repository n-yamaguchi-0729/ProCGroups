/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.IntegralExtensions

/-!
# The equivalence on continuous actions

On a fixed profinite abelian group or discrete torsion abelian group,
restriction of continuous integral group ring actions to the group is
a bijection onto the continuous actions of the group.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

open ProCGroups.Completion GroupAction

namespace IntegerGroupRing

variable (G M : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [TopologicalSpace M]

/-- Continuous actions of the completed integral group algebra. -/
abbrev AlgebraActions :=
  {a : Module (CompletedGroupAlgebraCarrier ProfiniteInteger G) M //
    letI := a; ContinuousSMul (CompletedGroupAlgebraCarrier ProfiniteInteger G) M}

/-- Continuous additive actions of the group. -/
abbrev GroupActions :=
  {ρ : DistribMulAction G M // letI := ρ; ContinuousSMul G M}

/-- Forget all completed scalars except the group elements. -/
def restrictAction (a : AlgebraActions G M) : GroupActions G M := by
  let _ := a.val
  have := a.property
  exact ⟨restrict ProfiniteInteger G M, continuous_restrict ProfiniteInteger G M⟩

variable {G M}

/-- The fibers of the restriction map are exactly the extensions of the
specified group action. -/
theorem restrictAction_eq_iff (a : AlgebraActions G M) (ρ : GroupActions G M) :
    restrictAction G M a = ρ ↔ (letI := ρ.val; Extends G M a.val) := by
  constructor
  · rintro rfl
    exact ⟨a.property, fun _ _ ↦ rfl⟩
  · intro h
    exact Subtype.ext (DistribMulAction.ext (funext fun g ↦ funext (h.2 g)))

/-- Uniqueness of the extensions is injectivity of restriction. -/
theorem restrictAction_injective [T2Space M] : Function.Injective (restrictAction G M) := by
  intro a b he
  let _ := (restrictAction G M b).val
  exact Subtype.ext (((restrictAction_eq_iff a _).mp he).unique
    ((restrictAction_eq_iff b _).mp rfl))

variable (G M) [CompactSpace G] [TotallyDisconnectedSpace G]

/-- On a profinite abelian group, restriction gives a bijection of
continuous action structures. -/
def profiniteEquiv [T2Space G] [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M]
    [TotallyDisconnectedSpace M] : AlgebraActions G M ≃ GroupActions G M := by
  refine Equiv.ofBijective (restrictAction G M) ⟨restrictAction_injective, ?_⟩
  intro ρ
  let _ := ρ.val
  have := ρ.property
  obtain ⟨a, ha, _⟩ := existsUnique_profinite (G := G) (M := M)
  exact ⟨⟨a, ha.1⟩, (restrictAction_eq_iff _ ρ).mpr ha⟩

/-- On a discrete torsion abelian group, restriction gives a bijection of
continuous action structures. -/
def discreteEquiv [DiscreteTopology M] (h : IsAddTorsion M) :
    AlgebraActions G M ≃ GroupActions G M := by
  refine Equiv.ofBijective (restrictAction G M) ⟨restrictAction_injective, ?_⟩
  intro ρ
  let _ := ρ.val
  have := ρ.property
  obtain ⟨a, ha, _⟩ := existsUnique_discrete_torsion (G := G) h
  exact ⟨⟨a, ha.1⟩, (restrictAction_eq_iff _ ρ).mpr ha⟩

end IntegerGroupRing

end CompletedGroupAlgebra
