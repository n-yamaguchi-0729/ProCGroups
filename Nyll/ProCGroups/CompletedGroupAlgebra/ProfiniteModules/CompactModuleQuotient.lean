/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule

/-!
# Compact module quotients

A surjective continuous linear map from a compact module to a Hausdorff
one identifies its target with the topological quotient by its kernel.
A map from a compact module is already onto when its image contains
a family of topological generators.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

variable {R : Type*} [Ring R]
variable {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M]
variable {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N]
variable [CompactSpace M] [T2Space N]

/-- The target of a compact-to-Hausdorff linear epimorphism is topologically
linearly isomorphic to the quotient by the kernel. -/
def compactQuotientEquiv (f : M →L[R] N) (hf : Function.Surjective f) :
    (M ⧸ LinearMap.ker f.toLinearMap) ≃L[R] N := by
  have : CompactSpace (M ⧸ LinearMap.ker f.toLinearMap) :=
    (LinearMap.ker f.toLinearMap).mkQ_surjective.compactSpace
      (LinearMap.ker f.toLinearMap).continuous_mkQ
  let e := f.toLinearMap.quotKerEquivOfSurjective hf
  have he : Continuous e := (LinearMap.ker f.toLinearMap).isQuotientMap_mkQ.continuous_iff.mpr
    f.continuous
  exact {
    toLinearEquiv := e
    continuous_toFun := he
    continuous_invFun :=
      (show Continuous e.toEquiv from he).homeoOfEquivCompactToT2.continuous_invFun }

/-- The quotient equivalence is induced by the given homomorphism. -/
theorem compactQuotientEquiv_mk (f : M →L[R] N) (hf : Function.Surjective f) (x : M) :
    compactQuotientEquiv f hf (Submodule.Quotient.mk x) = f x :=
  f.toLinearMap.quotKerEquivOfSurjective_apply_mk hf x

/-- A compact-to-Hausdorff linear map reaching every member of a family
with dense span is surjective. -/
theorem surjective_of_dense_generators (f : M →L[R] N) {X : Type*} (j : X → N)
    (hd : Dense (Submodule.span R (Set.range j) : Set N))
    (h : ∀ x, j x ∈ Set.range f) : Function.Surjective f := by
  have hs : Submodule.span R (Set.range j) ≤ LinearMap.range f.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    exact h x
  exact fun y ↦ closure_minimal hs (isCompact_range f.continuous).isClosed (hd y)

/-- Every continuous linear epimorphism from a compact module to a Hausdorff
one gives a presentation by a closed submodule. -/
theorem exists_closed_quotient_equiv (f : M →L[R] N) (hf : Function.Surjective f) :
    ∃ K : Submodule R M, IsClosed (K : Set M) ∧ Nonempty ((M ⧸ K) ≃L[R] N) :=
  ⟨LinearMap.ker f.toLinearMap, f.isClosed_ker, ⟨compactQuotientEquiv f hf⟩⟩

end CompletedGroupAlgebra
