/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.Map
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.CharacterExactness
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.TransposePairing

/-!
# Naturality of tensor characters in the two variables

The character group is a continuous Hom group with values in a dual
module. In either variable, the character map induced by a tensor map
corresponds to precomposition.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompletedTensor

open CompactOpenHom

variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable [ContinuousConstSMul Λᵐᵒᵖ A]
variable [IsTopologicalAddGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
variable [CompactSpace B] [T2Space B]

/-- Two characters are equal if they agree on all pure tensors. -/
theorem character_ext {χ ψ : ModuleDual (CompletedTensor Λ A B)}
    (h : ∀ a b, χ.eval (tmul Λ a b) = ψ.eval (tmul Λ a b)) : χ = ψ := by
  obtain ⟨f, rfl⟩ := dualEquiv.surjective χ
  obtain ⟨g, rfl⟩ := dualEquiv.surjective ψ
  exact congrArg dualEquiv (BalancedDual.ext h)

/-- Characters of the completed tensor as continuous left-linear maps
on the second factor. -/
def dualOnRight : CompactOpenHom Λ B (OppositeDual A) ≃+ ModuleDual (CompletedTensor Λ A B) :=
  dualEquiv.toAddEquiv

/-- Evaluation of a character obtained from the second factor. -/
theorem dualOnRight_tmul (f : CompactOpenHom Λ B (OppositeDual A)) (a : A) (b : B) :
    (dualOnRight f).eval (tmul Λ a b) = (f b).eval a := rfl

variable {D : Type*} [AddCommGroup D] [TopologicalSpace D] [Module Λ D]
variable [CompactSpace D] [T2Space D]

/-- Naturality in the second factor. -/
theorem pullHom_map_right (g : B →L[Λ] D) (f : CompactOpenHom Λ D (OppositeDual A)) :
    ModuleDual.pullHom (map (ContinuousLinearMap.id Λᵐᵒᵖ A) g) (dualOnRight f) =
      dualOnRight (precomp (OppositeDual A) g f) := by
  apply character_ext
  intro a b
  rw [ModuleDual.pullHom_eval, map_tmul, dualOnRight_tmul, dualOnRight_tmul]
  rfl

variable [ContinuousConstSMul Λ B]

/-- Characters of the completed tensor as continuous right-linear maps
on the first factor. -/
def dualOnLeft : CompactOpenHom Λᵐᵒᵖ A (ModuleDual B) ≃+ ModuleDual (CompletedTensor Λ A B) :=
  BalancedDual.transposeEquiv.trans dualEquiv.toAddEquiv

/-- Evaluation of a character obtained from the first factor. -/
theorem dualOnLeft_tmul (f : CompactOpenHom Λᵐᵒᵖ A (ModuleDual B)) (a : A) (b : B) :
    (dualOnLeft f).eval (tmul Λ a b) = (f a).eval b := rfl

variable {C : Type*} [AddCommGroup C] [TopologicalSpace C] [Module Λᵐᵒᵖ C]
variable [ContinuousConstSMul Λᵐᵒᵖ C] [IsTopologicalAddGroup C] [CompactSpace C]
variable [T2Space C] [TotallyDisconnectedSpace C]

/-- Naturality in the first factor. -/
theorem pullHom_map_left (g : A →L[Λᵐᵒᵖ] C) (f : CompactOpenHom Λᵐᵒᵖ C (ModuleDual B)) :
    ModuleDual.pullHom (map g (ContinuousLinearMap.id Λ B)) (dualOnLeft f) =
      dualOnLeft (precomp (ModuleDual B) g f) := by
  apply character_ext
  intro a b
  rw [ModuleDual.pullHom_eval, map_tmul, dualOnLeft_tmul, dualOnLeft_tmul]
  rfl

end CompletedTensor

end CompletedGroupAlgebra
