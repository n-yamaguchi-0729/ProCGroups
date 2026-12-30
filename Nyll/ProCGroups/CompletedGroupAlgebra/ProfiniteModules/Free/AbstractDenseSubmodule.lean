/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Free.ProductEquivalence
public import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# Dense abstract free submodules

The ordinary free module embeds linearly as a dense submodule of the
convergent free profinite module (Ribes–Zalesskii, Lemma 5.2.5(a)).
Under the product model its image consists of finitely supported vectors.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace FreeModule

variable (R S : Type*) [Ring R] [TopologicalSpace R]

/-- Finitely supported functions form a dense linear submodule of the product. -/
theorem denseRange_lcoeFun :
    DenseRange (Finsupp.lcoeFun : (S →₀ R) →ₗ[R] (S → R)) := by
  classical
  have h : Submodule.span R (Set.range (productBasis R S)) ≤
      LinearMap.range (Finsupp.lcoeFun : (S →₀ R) →ₗ[R] (S → R)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    exact ⟨Finsupp.single s 1, Finsupp.coe_single s (1 : R)⟩
  exact (dense_span_productBasis R S).mono h

variable [IsTopologicalRing R] [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R]
  [TopologicalSpace S] [DiscreteTopology S]

/-- The natural linear map from the ordinary free module into the convergent
free profinite module. -/
def abstractMap : (S →₀ R) →ₗ[R] Convergent R S :=
  (productEquiv R S).symm.toLinearEquiv.toLinearMap.comp Finsupp.lcoeFun

/-- In the product model the natural map is inclusion of the finitely
supported vectors. -/
theorem productEquiv_abstractMap (v : S →₀ R) :
    productEquiv R S (abstractMap R S v) = v :=
  (productEquiv R S).apply_symm_apply v

/-- The natural map takes an ordinary basis vector to its convergent generator. -/
theorem abstractMap_single (s : S) :
    abstractMap R S (Finsupp.single s 1) = convergentBasis R S s := by
  classical
  apply (productEquiv R S).injective
  rw [productEquiv_abstractMap, productEquiv_basis]
  exact Finsupp.coe_single s 1

/-- The ordinary free module embeds algebraically. -/
theorem abstractMap_injective : Function.Injective (abstractMap R S) := by
  intro v w he
  have h := congrArg (productEquiv R S) he
  rw [productEquiv_abstractMap, productEquiv_abstractMap] at h
  exact Finsupp.ext (congrFun h)

/-- The ordinary free module has dense image in the convergent free module. -/
theorem abstractMap_dense : DenseRange (abstractMap R S) :=
  (productEquiv R S).symm.surjective.denseRange.comp (denseRange_lcoeFun R S)
    (productEquiv R S).symm.continuous

/-- Identifying the ordinary free module with its dense image. -/
def abstractEquivRange :
    (S →₀ R) ≃ₗ[R] LinearMap.range (abstractMap R S) :=
  LinearEquiv.ofInjective (abstractMap R S) (abstractMap_injective R S)

end FreeModule

end CompletedGroupAlgebra
