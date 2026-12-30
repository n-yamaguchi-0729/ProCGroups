/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.CompatibleScalarSystems

/-!
# The direct system of homomorphisms over varying rings

The compatibility conditions make composition with the two structure maps
linear over the new coefficient ring at each transition.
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
  [∀ i, Module (L.X i) (S.X i)] [IsAddGroupSystem S] [InverseCompatible L S]

variable {B : I → Type*} [∀ i, AddCommGroup (B i)] [∀ i, Module (L.X i) (B i)]
  (g : ∀ i j : I, i ≤ j → B i →+ B j) [DirectCompatible L g] [DirectedSystem B (g · · ·)]

variable [∀ i, TopologicalSpace (B i)] [∀ i, DiscreteTopology (B i)]
  [∀ i, IsTopologicalAddGroup (B i)]

/-- The direct transition on the Hom groups taken over the stage rings. -/
def homTransition (i j : I) (h : i ≤ j) :
    CompactOpenHom (L.X i) (S.X i) (B i) →+ CompactOpenHom (L.X j) (S.X j) (B j) where
  toFun f := CompactOpenHom.ofMap {
    toFun x := g i j h (f (S.map h x))
    map_add' := by
      intro x y
      rw [IsAddGroupSystem.map_add (S := S), map_add, map_add]
    map_smul' := by
      intro r x
      change g i j h (f (S.map h (r • x))) = r • g i j h (f (S.map h x))
      rw [InverseCompatible.map_smul (L := L) (S := S), map_smul,
        DirectCompatible.map_smul (L := L) (g := g)]
    cont := (continuous_of_discreteTopology (f := g i j h)).comp
      (f.continuous.comp (S.continuous_map h)) }
  map_zero' := CompactOpenHom.ext fun _ ↦ map_zero (g i j h)
  map_add' _ _ := CompactOpenHom.ext fun _ ↦ map_add (g i j h) _ _

omit [IsRingSystem L] [DirectedSystem B (g · · ·)] in
/-- The transition acts by composing the original additive maps. -/
theorem homTransition_apply (i j : I) (h : i ≤ j)
    (f : CompactOpenHom (L.X i) (S.X i) (B i)) (x : S.X j) :
    homTransition L S g i j h f x = g i j h (f (S.map h x)) := rfl

instance : DirectedSystem (fun i ↦ CompactOpenHom (L.X i) (S.X i) (B i))
    (homTransition L S g · · ·) where
  map_self {i} f := CompactOpenHom.ext fun x ↦
    (DirectedSystem.map_self' g (f (S.map le_rfl x))).trans (congrArg f (S.map_id_apply i x))
  map_map {k _ i} h l f := CompactOpenHom.ext fun x ↦
    (DirectedSystem.map_map' g h l (f (S.map h (S.map l x)))).trans
      (congrArg (g i k (h.trans l)) (congrArg f (S.map_comp_apply h l x)))

omit [DirectedSystem B (g · · ·)] in
/-- Restriction of scalars along the projections intertwines the original
transitions and the transitions over the inverse limit ring. -/
theorem restrictScalars_transition (i j : I) (h : i ≤ j)
    (f : CompactOpenHom (L.X i) (S.X i) (B i)) :
    CompactOpenHom.diagonalTransition S (directLinear L g) i j h
        (CompactOpenHom.restrictScalars (projectionRingHom L i)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) f) =
      CompactOpenHom.restrictScalars (projectionRingHom L j)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (homTransition L S g i j h f) :=
  CompactOpenHom.ext fun _ ↦ rfl

end CompatibleModules

end CompletedGroupAlgebra
