/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.Curry
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.DiscreteLift

/-!
# Completed tensor and Hom to a discrete module

The additive adjunction is obtained by lifting the uncurried
middle-linear pairing. All Hom groups have the compact-open topology
and are discrete (Ribes–Zalesskii, Proposition 5.5.4(c)).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompletedTensor

open CompactOpenHom

attribute [local instance] sourceModule

variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable [ContinuousConstSMul Λᵐᵒᵖ A]
variable [IsTopologicalAddGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
variable [CompactSpace B] [T2Space B]
variable {Δ : Type*} [Ring Δ] [Module Δ A] [SMulCommClass Δ Λᵐᵒᵖ A]
  [ContinuousConstSMul Δ A]
variable {M : Type*} [AddCommGroup M] [TopologicalSpace M] [Module Δ M]
variable [TopologicalSpace Δ] [CompactSpace Δ] [DiscreteTopology M] [ContinuousSMul Δ M]

/-- Extend an iterated Hom element to the completed tensor product. -/
def uncurry (f : CompactOpenHom Λ B (CompactOpenHom Δ A M)) :
    CompactOpenHom Δ (CompletedTensor Λ A B) M :=
  ofMap ((middleLinear_apply f).discreteLift (fun (d : Δ) a b ↦ map_smul (f b) d a))

/-- The extension agrees with evaluation on pure tensors. -/
theorem uncurry_tmul (f : CompactOpenHom Λ B (CompactOpenHom Δ A M)) (a : A) (b : B) :
    uncurry f (tmul Λ a b) = f b a :=
  (middleLinear_apply f).discreteLift_tmul (fun (d : Δ) x y ↦ map_smul (f y) d x) a b

/-- The evaluation formula after extension recovers the iterated Hom element. -/
theorem curry_uncurry (f : CompactOpenHom Λ B (CompactOpenHom Δ A M)) : curry (uncurry f) = f :=
  (curry_eq_iff _ _).mpr (uncurry_tmul f)

/-- Extension after evaluation recovers the map by density of generators. -/
theorem uncurry_curry (g : CompactOpenHom Δ (CompletedTensor Λ A B) M) : uncurry (curry g) = g :=
  show (uncurry (curry g)).toMap = g.toMap from
    linearMap_ext fun a b ↦ uncurry_tmul (curry g) a b

/-- The equivalence of the discrete additive groups. -/
def tensorHomEquiv : CompactOpenHom Λ B (CompactOpenHom Δ A M) ≃ₜ+
    CompactOpenHom Δ (CompletedTensor Λ A B) M where
  toFun := uncurry
  invFun := curry
  left_inv := curry_uncurry
  right_inv := uncurry_curry
  map_add' f g := by
    change (uncurry (f + g)).toMap = (uncurry f + uncurry g).toMap
    apply linearMap_ext
    intro a b
    change uncurry (f + g) (tmul Λ a b) = uncurry f (tmul Λ a b) + uncurry g (tmul Λ a b)
    rw [uncurry_tmul, uncurry_tmul, uncurry_tmul]
    rfl
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- The defining formula of the adjunction. -/
theorem tensorHomEquiv_tmul (f : CompactOpenHom Λ B (CompactOpenHom Δ A M)) (a : A) (b : B) :
    tensorHomEquiv f (tmul Λ a b) = f b a := uncurry_tmul f a b

end CompletedTensor

end CompletedGroupAlgebra
