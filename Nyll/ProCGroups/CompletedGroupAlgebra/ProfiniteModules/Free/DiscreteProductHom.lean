/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Free.ConvergentHom
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.CompactOpenHomTopology
public import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# Maps from a product of coefficient rings to a discrete module

Convergence of a family to zero in a discrete target reduces to finite
support. Thus the Hom group from the product is an algebraic direct sum,
with the discrete compact-open topology when the coefficients are compact.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace FreeModule

variable {S N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [DiscreteTopology N]

omit [IsTopologicalAddGroup N] in
/-- Finitely supported families converge to zero in a discrete module. -/
theorem mapConvergesToZero_finsupp (f : S →₀ N) : MapConvergesToZero (f : S → N) :=
  (mapConvergesToZero_iff_finite_support f).mpr
    (f.support.finite_toSet.subset fun _ h ↦ Finsupp.mem_support_iff.mpr h)

/-- In a discrete target convergence to zero is finite support, additively. -/
def convergentFamiliesEquivFinsupp : convergentFamilies S N ≃+ (S →₀ N) where
  toFun f := Finsupp.ofSupportFinite f.val
    ((mapConvergesToZero_iff_finite_support _).mp f.property)
  invFun f := ⟨f, mapConvergesToZero_finsupp f⟩
  left_inv _ := rfl
  right_inv _ := Finsupp.ext fun _ ↦ rfl
  map_add' _ _ := Finsupp.ext fun _ ↦ rfl

variable (R : Type*) [Ring R] [TopologicalSpace R] [Module R N] [ContinuousSMul R N]

/-- Homomorphisms from the product to a discrete target correspond to the
direct sum of copies of that target. -/
def discreteProductHomEquiv : ((S → R) →L[R] N) ≃+ (S →₀ N) :=
  (AddEquiv.ofBijective (evaluateProductBasis R)
    ⟨evaluateProductBasis_injective R, by
      intro f
      obtain ⟨F, hF, _⟩ := hasConvergentLiftTo_product_discrete R f.val f.property
      exact ⟨F, Subtype.ext (funext hF)⟩⟩).trans convergentFamiliesEquivFinsupp

/-- The coordinates of the direct sum are the values on the product basis. -/
theorem discreteProductHomEquiv_apply (F : (S → R) →L[R] N) (s : S) :
    discreteProductHomEquiv R F s = F (productBasis R S s) := rfl

variable [CompactSpace R] [TopologicalSpace (S →₀ N)] [DiscreteTopology (S →₀ N)]

/-- The same identification with the compact-open topology on continuous
homomorphisms and the discrete topology on the direct sum. -/
def discreteProductHomTopologicalEquiv : CompactOpenHom R (S → R) N ≃ₜ+ (S →₀ N) where
  __ := CompactOpenHom.mapEquiv.trans (discreteProductHomEquiv R)
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

end FreeModule

end CompletedGroupAlgebra
