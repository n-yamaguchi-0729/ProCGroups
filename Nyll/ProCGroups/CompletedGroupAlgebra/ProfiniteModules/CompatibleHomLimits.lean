/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.CompatibleModuleLimits
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.CompatibleHomTransport
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.HomDirectLimit

/-!
# Hom between limits over varying coefficient rings

For a surjective inverse system of compact Hausdorff rings, a compatible
surjective inverse system of profinite modules and a compatible direct
system of discrete modules, the canonical map from the direct limit of Hom
groups to Hom between the limits is an isomorphism. Direct transitions
need not be injective.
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

variable [IsDirectedOrder I] [∀ i, CompactSpace (L.X i)] [∀ i, T2Space (L.X i)]
  (hL : ∀ {i j : I} (h : i ≤ j), Function.Surjective (L.map h))

variable [Nonempty I] [∀ i, CompactSpace (S.X i)] [∀ i, T2Space (S.X i)]
  [∀ i, IsTopologicalAddGroup (S.X i)] [∀ i, TotallyDisconnectedSpace (S.X i)]
  [∀ i, ContinuousSMul (L.X i) (B i)]
  [TopologicalSpace (discreteLimit L g)] [DiscreteTopology (discreteLimit L g)]
  [IsTopologicalAddGroup (discreteLimit L g)]
  (hs : ∀ {i j : I} (h : i ≤ j), Function.Surjective (S.map h))

/-- The natural additive isomorphism of Ribes–Zalesskii, Lemma 5.1.4(a)
with the given stage rings and their inverse limit. -/
def homLimitEquiv :
    DirectLimit (fun i ↦ CompactOpenHom (L.X i) (S.X i) (B i)) (homTransition L S g) ≃+
      CompactOpenHom L.inverseLimit S.inverseLimit (discreteLimit L g) :=
  (transportEquiv L S g hL).trans (CompactOpenHom.diagonalEquiv S (directLinear L g) hs)

/-- On a stage homomorphism the equivalence is projection, application of
the homomorphism, and passage to the direct limit. -/
theorem homLimitEquiv_apply (i : I) (f : CompactOpenHom (L.X i) (S.X i) (B i))
    (x : S.inverseLimit) :
    homLimitEquiv L S g hL hs ⟦⟨i, f⟩⟧ x = ⟦⟨i, f (S.projection i x)⟩⟧ := rfl

variable [TopologicalSpace
    (DirectLimit (fun i ↦ CompactOpenHom (L.X i) (S.X i) (B i)) (homTransition L S g))]
  [DiscreteTopology
    (DirectLimit (fun i ↦ CompactOpenHom (L.X i) (S.X i) (B i)) (homTransition L S g))]

/-- With the direct limit taken in discrete groups and the Hom groups given
their compact-open topology the comparison is a topological isomorphism. -/
def homLimitTopologicalEquiv :
    DirectLimit (fun i ↦ CompactOpenHom (L.X i) (S.X i) (B i)) (homTransition L S g) ≃ₜ+
      CompactOpenHom L.inverseLimit S.inverseLimit (discreteLimit L g) where
  __ := homLimitEquiv L S g hL hs
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- Evaluation formula for the topological comparison. -/
theorem homLimitTopologicalEquiv_apply (i : I) (f : CompactOpenHom (L.X i) (S.X i) (B i))
    (x : S.inverseLimit) :
    homLimitTopologicalEquiv L S g hL hs ⟦⟨i, f⟩⟧ x = ⟦⟨i, f (S.projection i x)⟩⟧ := rfl

end CompatibleModules

end CompletedGroupAlgebra
