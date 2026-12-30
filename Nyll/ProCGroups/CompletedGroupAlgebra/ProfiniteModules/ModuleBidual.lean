/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.ModuleDualMaps

/-!
# The natural isomorphism to the character bidual

The double character module is a left module over the original coefficient ring.
For profinite modules and discrete modules over compact coefficients, evaluation
is a continuous linear equivalence. The naturality identities are the squares in
Ribes–Zalesskii, §5.1.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

open ProCGroups.Duality

/-- The double character module, with scalars restricted along the identification
of a ring with the opposite of its opposite. -/
def ModuleBidual (M : Type*) [AddCommGroup M] [TopologicalSpace M] :=
  ModuleDual (ModuleDual M)
  deriving AddCommGroup, TopologicalSpace

namespace ModuleBidual

variable {R : Type*} [Ring R] {M N : Type*} [AddCommGroup M] [AddCommGroup N] [TopologicalSpace M]
  [TopologicalSpace N]

instance : IsTopologicalAddGroup (ModuleBidual M) :=
  inferInstanceAs (IsTopologicalAddGroup (ModuleDual (ModuleDual M)))

/-- Evaluate at a character of the original module. -/
def eval (η : ModuleBidual M) (χ : ModuleDual M) : Circle :=
  ModuleDual.eval η χ

/-- Two bidual elements agree if their values agree on all characters. -/
@[ext] theorem ext {η ξ : ModuleBidual M} (h : ∀ χ, η.eval χ = ξ.eval χ) : η = ξ :=
  ModuleDual.ext h

variable [Module R M] [Module R N]

section

variable [ContinuousConstSMul R M] [ContinuousConstSMul R N]

instance : Module R (ModuleBidual M) :=
  Module.compHom (ModuleDual (ModuleDual M)) (RingEquiv.opOp R).toRingHom

/-- Transpose a homomorphism of right character modules to the original scalar ring. -/
def transpose (f : ModuleDual N →L[Rᵐᵒᵖ] ModuleDual M) :
    ModuleBidual M →L[R] ModuleBidual N where
  toFun := ModuleDual.map f
  map_add' := map_add (ModuleDual.map f)
  map_smul' r := map_smul (ModuleDual.map f) (RingEquiv.opOp R r)
  cont := (ModuleDual.map f).continuous

/-- The induced covariant map of biduals. -/
def map (f : M →L[R] N) : ModuleBidual M →L[R] ModuleBidual N :=
  transpose (ModuleDual.map f)

/-- The bidual map precomposes the argument with the dual map. -/
theorem map_eval (f : M →L[R] N) (η : ModuleBidual M) (χ : ModuleDual N) :
    (map f η).eval χ = η.eval (ModuleDual.map f χ) := rfl

variable (R M)

/-- Evaluation is an isomorphism of topological modules in the profinite case. -/
def profiniteEquiv [IsTopologicalAddGroup M] [CompactSpace M] [TotallyDisconnectedSpace M] :
    M ≃L[R] ModuleBidual M := by
  let e := profiniteBidualEquiv (G := Multiplicative M)
  let a : M ≃+ ModuleBidual M := MulEquiv.toAdditiveRight
    (G := M) (H := PontryaginDual (PontryaginDual (Multiplicative M))) e.toMulEquiv
  exact ⟨a.toLinearEquiv (fun _ _ ↦ ext fun _ ↦ rfl), e.continuous, e.symm.continuous⟩

/-- The canonical isomorphism of a profinite module is evaluation. -/
theorem profiniteEquiv_eval [IsTopologicalAddGroup M] [CompactSpace M]
    [TotallyDisconnectedSpace M] (x : M) (χ : ModuleDual M) :
    (profiniteEquiv R M x).eval χ = χ.eval x := rfl

variable {R M} in
/-- Naturality of profinite biduality for arbitrary continuous module homomorphisms. -/
theorem profiniteEquiv_natural [IsTopologicalAddGroup M] [CompactSpace M]
    [TotallyDisconnectedSpace M] [IsTopologicalAddGroup N] [CompactSpace N]
    [TotallyDisconnectedSpace N] (f : M →L[R] N) (x : M) :
    map f (profiniteEquiv R M x) = profiniteEquiv R N (f x) :=
  ext fun _ ↦ rfl

end

variable (R M) [TopologicalSpace R] [CompactSpace R]

/-- Evaluation is an isomorphism of topological modules for a discrete module
over a compact coefficient ring. -/
def discreteEquiv [ContinuousSMul R M] [DiscreteTopology M] : M ≃L[R] ModuleBidual M := by
  let e := discreteBidualEquiv (A := Multiplicative M) (discreteModule_isAddTorsion R M)
  let a : M ≃+ ModuleBidual M := MulEquiv.toAdditiveRight
    (G := M) (H := PontryaginDual (PontryaginDual (Multiplicative M))) e.toMulEquiv
  exact ⟨a.toLinearEquiv (fun _ _ ↦ ext fun _ ↦ rfl), e.continuous, e.symm.continuous⟩

/-- The canonical isomorphism of a discrete module is evaluation. -/
theorem discreteEquiv_eval [ContinuousSMul R M] [DiscreteTopology M]
    (x : M) (χ : ModuleDual M) : (discreteEquiv R M x).eval χ = χ.eval x := rfl

variable {R M} in
/-- Naturality of discrete biduality for arbitrary continuous module homomorphisms. -/
theorem discreteEquiv_natural [ContinuousSMul R M] [DiscreteTopology M]
    [ContinuousSMul R N] [DiscreteTopology N] (f : M →L[R] N) (x : M) :
    map f (discreteEquiv R M x) = discreteEquiv R N (f x) :=
  ext fun _ ↦ rfl

end ModuleBidual

end CompletedGroupAlgebra
