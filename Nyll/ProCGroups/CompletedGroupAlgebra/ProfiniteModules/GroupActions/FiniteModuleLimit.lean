/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.IntegralExtensions
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.OpenSubmoduleLimit

/-!
# Profinite group modules as limits of finite group modules

Extend the group action to the completed integral group ring, take the
system of open submodule quotients, and restrict the actions back to
the group. All transition maps and projections are equivariant and
surjective (Ribes–Zalesskii, Lemma 5.3.3(c)).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace GroupModule

open ProCGroups.Completion
open ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

universe v

/-- A presentation by finite discrete group modules with surjective maps.
The intertwining relation is stated on every coordinate of the limit. -/
structure FiniteQuotientPresentation (G : Type*) (M : Type v) [Group G] [TopologicalSpace G]
    [AddCommGroup M] [TopologicalSpace M] [DistribMulAction G M] where
  /-- The preorder of stages. -/
  I : Type v
  /-- Comparison of stages. -/
  [preorder : Preorder I]
  /-- There is at least one stage. -/
  nonempty : Nonempty I
  /-- Any pair has a common refinement. -/
  directed : Directed (· ≤ ·) (id : I → I)
  /-- The underlying topological system. -/
  diagram : InverseSystem.{v, v} (I := I)
  /-- Each stage is an abelian group. -/
  [addGroup : ∀ i, AddCommGroup (diagram.X i)]
  /-- The maps between stages are additive. -/
  [addSystem : IsAddGroupSystem diagram]
  /-- Each stage carries an action. -/
  [action : ∀ i, DistribMulAction G (diagram.X i)]
  /-- The actions are continuous. -/
  continuous : ∀ i, ContinuousSMul G (diagram.X i)
  /-- The stages are finite. -/
  finite : ∀ i, Finite (diagram.X i)
  /-- The stages are discrete. -/
  discrete : ∀ i, DiscreteTopology (diagram.X i)
  /-- The transition maps are equivariant. -/
  equivariant : ∀ {i j} (h : i ≤ j) (g : G) (x : diagram.X j),
    diagram.map h (g • x) = g • diagram.map h x
  /-- The transition maps are surjective. -/
  surjective : ∀ {i j} (h : i ≤ j), Function.Surjective (diagram.map h)
  /-- A topological additive isomorphism onto the limit. -/
  equiv : M ≃ₜ+ diagram.inverseLimit
  /-- The isomorphism intertwines the actions on each coordinate. -/
  equiv_smul : ∀ (g : G) (x : M) i, (equiv (g • x)).val i = g • (equiv x).val i
  /-- Every projection is a surjection. -/
  onto : ∀ i, Function.Surjective (fun x ↦ (equiv x).val i)

variable (G : Type*) (M : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [AddCommGroup M]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M]
  [TotallyDisconnectedSpace M] [DistribMulAction G M] [ContinuousSMul G M]

/-- Every profinite group module is the inverse limit of a surjective
system of finite discrete group modules. -/
theorem exists_finiteQuotientPresentation : Nonempty (FiniteQuotientPresentation G M) := by
  obtain ⟨a, ha, _⟩ := IntegerGroupRing.existsUnique_profinite (G := G) (M := M)
  let Λ := CompletedGroupAlgebraCarrier ProfiniteInteger G
  let _ := a
  have := ha.1
  have : CompactSpace Λ := completedGroupAlgebra_compactSpace G ProfiniteInteger
  let S := openSubmoduleSystem Λ M
  let e := openSubmoduleLimitEquiv Λ M
  refine ⟨{
    I := (ProfiniteModuleOpenSubmodule Λ M)ᵒᵈ
    preorder := inferInstance
    nonempty := ⟨OrderDual.toDual ⟨⊤, isOpen_univ⟩⟩
    directed := openSubmoduleFamily_directed Λ M
    diagram := S
    addGroup := inferInstance
    addSystem := inferInstance
    action := fun i ↦ GroupAction.restrict ProfiniteInteger G (S.X i)
    continuous := fun i ↦ GroupAction.continuous_restrict ProfiniteInteger G (S.X i)
    finite := fun i ↦ (openSubmoduleSystem_finite_discrete Λ M i).1
    discrete := fun i ↦ (openSubmoduleSystem_finite_discrete Λ M i).2
    equivariant := fun h g x ↦ IsModuleSystem.map_smul (S := S) h
      (completedGroupAlgebraOf ProfiniteInteger G g) x
    surjective := fun h ↦ openSubmoduleSystem_surjective Λ M h
    equiv := e.toContinuousAddEquiv
    equiv_smul := ?_
    onto := fun i ↦ (openSubmoduleFamily Λ M i).mkQ_surjective }⟩
  intro g x i
  rw [← ha.2 g x]
  exact map_smul (openSubmoduleFamily Λ M i).mkQ (completedGroupAlgebraOf ProfiniteInteger G g) x

end GroupModule

end CompletedGroupAlgebra
