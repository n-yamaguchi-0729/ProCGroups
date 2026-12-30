/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Free.ProductLift

/-!
# The convergent free module is a product

The free profinite module on the pointed one-point compactification of a
discrete set is topologically linearly isomorphic to a product of copies of
the coefficient ring. The equivalence identifies the two generator maps.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace FreeModule

variable (R S : Type*) [Ring R] [TopologicalSpace R]
  [TopologicalSpace S] [DiscreteTopology S]

/-- The coordinate vectors, extended by zero at infinity. -/
def pointedProductBasis (x : OnePoint S) : S → R := x.elim 0 (productBasis R S)

/-- The extended coordinate family is continuous. -/
theorem continuous_pointedProductBasis : Continuous (pointedProductBasis R S) :=
  continuous_onePoint_zero_extension_iff_mapConvergesToZero.mpr (productBasis_converges R S)

omit [TopologicalSpace R] [TopologicalSpace S] [DiscreteTopology S] in
/-- The point at infinity goes to zero. -/
theorem pointedProductBasis_zero : pointedProductBasis R S OnePoint.infty = 0 := rfl

variable [IsTopologicalRing R] [CompactSpace R]
variable {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N]
variable [IsTopologicalAddGroup N] [ContinuousSMul R N] [CompactSpace N] [T2Space N]
  [TotallyDisconnectedSpace N]

/-- The product basis has the pointed extension property. -/
theorem hasLiftTo_pointedProductBasis :
    HasLiftTo R {OnePoint.infty} (pointedProductBasis R S) N :=
  (hasLiftTo_onePoint_iff (pointedProductBasis_zero R S)).mpr (hasConvergentLiftTo_product R)

variable [T2Space R] [TotallyDisconnectedSpace R]

/-- The free profinite module on a set converging to zero is a product of
copies of the coefficient ring. -/
def productEquiv : Convergent R S ≃L[R] (S → R) :=
  uniqueEquiv (continuous_generator R _) (continuous_pointedProductBasis R S)
    (fun _ hx ↦ generator_zero R _ hx)
    (fun _ hx ↦ (congrArg (pointedProductBasis R S) hx).trans (pointedProductBasis_zero R S))
    (hasLiftTo_generator R _) (hasLiftTo_pointedProductBasis R S)
    (hasLiftTo_generator R _) (hasLiftTo_pointedProductBasis R S)

/-- The comparison identifies the canonical convergent basis with the
coordinate vectors. -/
theorem productEquiv_basis (s : S) :
    productEquiv R S (convergentBasis R S s) = productBasis R S s :=
  (hasLiftTo_generator R _).lift_apply (pointedProductBasis R S)
    (continuous_pointedProductBasis R S)
    (fun _ hx ↦ (congrArg (pointedProductBasis R S) hx).trans (pointedProductBasis_zero R S)) s

/-- The inverse comparison sends a coordinate vector to the corresponding
canonical generator. -/
theorem productEquiv_symm_basis (s : S) :
    (productEquiv R S).symm (productBasis R S s) = convergentBasis R S s := by
  rw [← productEquiv_basis, ContinuousLinearEquiv.symm_apply_apply]

end FreeModule

end CompletedGroupAlgebra
