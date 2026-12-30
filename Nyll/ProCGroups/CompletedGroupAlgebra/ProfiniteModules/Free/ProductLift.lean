/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Free.DiscreteProductLift

/-!
# The universal property of a product of copies of the ring

A continuous homomorphism on the product is determined by the coordinate
vectors. Every family converging to zero in a profinite target is obtained
in this way, by passing through its finite quotients.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace FreeModule

variable (R : Type*) [Ring R] [TopologicalSpace R] {S : Type*}
variable {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N]

/-- Continuous maps out of the product are determined by the coordinate vectors. -/
theorem product_ext [T2Space N] {F G : (S → R) →L[R] N}
    (h : ∀ s, F (productBasis R S s) = G (productBasis R S s)) : F = G :=
  ext_of_dense (dense_span_productBasis R S) h

/-- A continuous linear map takes the coordinate vectors to a family converging
to zero. -/
theorem mapConvergesToZero_productBasis (F : (S → R) →L[R] N) :
    MapConvergesToZero (fun s ↦ F (productBasis R S s)) := by
  have h := F.continuous.tendsto 0
  rw [map_zero] at h
  exact h.comp (productBasis_converges R S)

variable [IsTopologicalRing R] [CompactSpace R]
variable [IsTopologicalAddGroup N] [ContinuousSMul R N] [CompactSpace N] [T2Space N]
  [TotallyDisconnectedSpace N]

/-- The product has the convergent extension property for every profinite
target module. The index set is arbitrary. -/
theorem hasConvergentLiftTo_product :
    HasConvergentLiftTo R (productBasis R S) N := by
  let _ : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  let ι : OnePoint S → S → R := fun x ↦ x.elim 0 (productBasis R S)
  have hz : ι OnePoint.infty = 0 := rfl
  apply (hasLiftTo_onePoint_iff hz).mp
  apply hasLiftTo_of_finite
  intro D _ _ _ _ _ _ _
  exact (hasLiftTo_onePoint_iff hz).mpr (hasConvergentLiftTo_product_discrete R)

/-- Extend a convergent family to a continuous linear map on the product. -/
def productLift (f : S → N) (hf : MapConvergesToZero f) : (S → R) →L[R] N :=
  (hasConvergentLiftTo_product R f hf).exists.choose

/-- The extension agrees with the given family on the product basis. -/
theorem productLift_basis (f : S → N) (hf : MapConvergesToZero f) (s : S) :
    productLift R f hf (productBasis R S s) = f s :=
  (hasConvergentLiftTo_product R f hf).exists.choose_spec s

/-- Over every profinite module a family is induced by a continuous linear
map on the product exactly when it converges to zero. -/
theorem existsUnique_product_map_iff (f : S → N) :
    (∃! F : (S → R) →L[R] N, ∀ s, F (productBasis R S s) = f s) ↔
      MapConvergesToZero f := by
  constructor
  · rintro ⟨F, hF, _⟩
    rw [← funext hF]
    exact mapConvergesToZero_productBasis R F
  · exact hasConvergentLiftTo_product R f

end FreeModule

end CompletedGroupAlgebra
