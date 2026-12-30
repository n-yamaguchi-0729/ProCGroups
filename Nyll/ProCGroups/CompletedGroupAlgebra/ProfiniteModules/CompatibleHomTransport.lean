/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.CompatibleHomSystem
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.DirectLimitTransport

/-!
# Reduction to Hom groups over the limit ring

Surjectivity of all ring transitions gives surjectivity of every ring
projection. Restriction along these projections transports the direct
limit of Hom groups to the direct limit taken over one fixed ring.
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

/-- Restrict scalars at a stage along the projection of the ring limit.
Surjectivity makes this a topological isomorphism. -/
def stageEquiv (i : I) :
    CompactOpenHom (L.X i) (S.X i) (B i) ≃ₜ+
      CompactOpenHom L.inverseLimit (S.X i) (B i) :=
  CompactOpenHom.restrictScalarsEquiv (projectionRingHom L i)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (L.surjective_π (fun i j ↦ exists_ge_ge i j) hL i)

/-- Passage from the original Hom diagram to the Hom diagram over the limit ring. -/
def transportEquiv :
    DirectLimit (fun i ↦ CompactOpenHom (L.X i) (S.X i) (B i)) (homTransition L S g) ≃+
      DirectLimit (fun i ↦ CompactOpenHom L.inverseLimit (S.X i) (B i))
        (CompactOpenHom.diagonalTransition S (directLinear L g)) :=
  ModuleDirectLimit.transport _ _ (fun i ↦ (stageEquiv L S (B := B) hL i).toAddEquiv)
    (restrictScalars_transition L S g)

/-- The comparison acts on a representative by restriction of the scalars. -/
theorem transportEquiv_apply (i : I) (f : CompactOpenHom (L.X i) (S.X i) (B i)) :
    transportEquiv L S g hL ⟦⟨i, f⟩⟧ = ⟦⟨i, stageEquiv L S (B := B) hL i f⟩⟧ := rfl

end CompatibleModules

end CompletedGroupAlgebra
