/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.HomDirectSystem
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.HomScalarRestriction

/-!
# Compatible systems over varying rings

Restriction along the projections of an inverse system of rings turns
compatible systems of modules, covariant or contravariant, into systems
over a single ring. These are the compatibility conditions in
Ribes–Zalesskii, Lemma 5.1.4(a).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompatibleModules

open ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

variable {I : Type*} [Preorder I] (L : InverseSystem (I := I))
  [∀ i, Ring (L.X i)] [IsRingSystem L]

/-- Regard each module as a module over the inverse limit via projection. -/
abbrev stageModule (M : I → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module (L.X i) (M i)]
    (i : I) : Module L.inverseLimit (M i) :=
  Module.compHom (M i) (projectionRingHom L i)

attribute [local instance] stageModule

/-- The inverse limit action is continuous on every topological module stage. -/
theorem continuousSMul_stage (M : I → Type*) [∀ i, AddCommGroup (M i)]
    [∀ i, Module (L.X i) (M i)] [∀ i, TopologicalSpace (M i)]
    [∀ i, ContinuousSMul (L.X i) (M i)] (i : I) : ContinuousSMul L.inverseLimit (M i) :=
  ⟨((L.continuous_projection i).comp continuous_fst).smul continuous_snd⟩

variable (S : InverseSystem (I := I)) [∀ i, AddCommGroup (S.X i)]
  [∀ i, Module (L.X i) (S.X i)]

/-- Compatibility of the inverse maps of modules with the inverse maps of rings. -/
class InverseCompatible : Prop where
  /-- Transition maps intertwine the two actions. -/
  map_smul : ∀ {i j : I} (h : i ≤ j) (r : L.X j) (x : S.X j),
    S.map h (r • x) = L.map h r • S.map h x

/-- A compatible inverse system becomes a module system over the inverse limit ring. -/
theorem isModuleSystem [InverseCompatible L S] : IsModuleSystem L.inverseLimit S where
  map_smul {i j} h r x := by
    change S.map h (L.projection j r • x) = L.projection i r • S.map h x
    rw [InverseCompatible.map_smul (L := L) (S := S), L.projection_compatible]

variable {B : I → Type*} [∀ i, AddCommGroup (B i)] [∀ i, Module (L.X i) (B i)]
  (g : ∀ i j : I, i ≤ j → B i →+ B j)

/-- Compatibility for a direct system of modules over an inverse system of rings. -/
class DirectCompatible : Prop where
  /-- A transition is linear when the earlier module is regarded as a module
  over the later ring. -/
  map_smul : ∀ i j (h : i ≤ j) (r : L.X j) (x : B i),
    g i j h (L.map h r • x) = r • g i j h x

variable [DirectCompatible L g]

/-- The direct transition maps bundled as linear maps over the limit ring. -/
def directLinear (i j : I) (h : i ≤ j) : B i →ₗ[L.inverseLimit] B j where
  toFun := g i j h
  map_add' := map_add (g i j h)
  map_smul' r x := by
    change g i j h (L.projection i r • x) = L.projection j r • g i j h x
    rw [← L.projection_compatible r i j h, DirectCompatible.map_smul (L := L) (g := g)]

instance [DirectedSystem B (g · · ·)] : DirectedSystem B (directLinear L g · · ·) where
  map_self {_} x := DirectedSystem.map_self' g x
  map_map {_ _ _} h k x := DirectedSystem.map_map' g h k x

end CompatibleModules

end CompletedGroupAlgebra
