/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Free.ProductLift

/-!
# Maps on convergent families

Evaluation on coordinate vectors gives the additive description of the
Hom group from a product of rings to a profinite module.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace FreeModule

variable {S N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]

variable (S N) in
/-- The subgroup of families converging to zero along the cofinite filter. -/
def convergentFamilies : AddSubgroup (S → N) where
  carrier := {f | MapConvergesToZero f}
  zero_mem' := tendsto_const_nhds
  add_mem' := by
    intro f g hf hg
    have h := Filter.Tendsto.add (show MapConvergesToZero f from hf)
      (show MapConvergesToZero g from hg)
    rw [zero_add] at h
    exact h
  neg_mem' := by
    intro f hf
    have h := Filter.Tendsto.neg (show MapConvergesToZero f from hf)
    rw [neg_zero] at h
    exact h

variable (R : Type*) [Ring R] [TopologicalSpace R] [Module R N]

/-- Evaluation at the convergent basis is additive. -/
def evaluateProductBasis : ((S → R) →L[R] N) →+ convergentFamilies S N where
  toFun F := ⟨fun s ↦ F (productBasis R S s), mapConvergesToZero_productBasis R F⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The evaluation map is injective for Hausdorff targets. -/
theorem evaluateProductBasis_injective [T2Space N] :
    Function.Injective (evaluateProductBasis R (S := S) (N := N)) :=
  fun _ _ h ↦ product_ext R (congrFun (congrArg Subtype.val h))

variable [IsTopologicalRing R] [CompactSpace R] [ContinuousSMul R N]
  [CompactSpace N] [T2Space N] [TotallyDisconnectedSpace N]

/-- Homomorphisms into a profinite target are exactly the families converging
to zero, as additive groups. -/
def productHomEquiv : ((S → R) →L[R] N) ≃+ convergentFamilies S N :=
  AddEquiv.ofBijective (evaluateProductBasis R)
    ⟨evaluateProductBasis_injective R, fun f ↦
      ⟨productLift R f.val f.property, Subtype.ext (funext (productLift_basis R f.val f.property))⟩⟩

/-- Evaluation in the Hom isomorphism is evaluation on the product basis. -/
theorem productHomEquiv_apply (F : (S → R) →L[R] N) (s : S) :
    (productHomEquiv R F).val s = F (productBasis R S s) := rfl

end FreeModule

end CompletedGroupAlgebra
