/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.LinearSum

/-!
# Naturality of binary direct sum splittings

Simultaneously varying each of the three modules gives a commutative
square for the splitting of a tensor product over a binary direct sum
(Ribes–Zalesskii, Proposition 5.5.3(b,f)).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompletedTensor

variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A]
variable [ContinuousConstSMul Λᵐᵒᵖ A] [IsTopologicalAddGroup A] [CompactSpace A]
variable [T2Space A] [TotallyDisconnectedSpace A]
variable {C : Type*} [AddCommGroup C] [TopologicalSpace C] [Module Λᵐᵒᵖ C]
variable [ContinuousConstSMul Λᵐᵒᵖ C] [IsTopologicalAddGroup C] [CompactSpace C]
variable [T2Space C] [TotallyDisconnectedSpace C]
variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module Λᵐᵒᵖ E]
variable [ContinuousConstSMul Λᵐᵒᵖ E] [IsTopologicalAddGroup E] [CompactSpace E]
variable [T2Space E] [TotallyDisconnectedSpace E]
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [Module Λᵐᵒᵖ G]
variable [ContinuousConstSMul Λᵐᵒᵖ G] [IsTopologicalAddGroup G] [CompactSpace G]
variable [T2Space G] [TotallyDisconnectedSpace G]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable [CompactSpace B] [T2Space B]
variable {D : Type*} [AddCommGroup D] [TopologicalSpace D] [Module Λ D]
variable [CompactSpace D] [T2Space D]
variable {F : Type*} [AddCommGroup F] [TopologicalSpace F] [Module Λ F]
variable [CompactSpace F] [T2Space F]
variable {H : Type*} [AddCommGroup H] [TopologicalSpace H] [Module Λ H]
variable [CompactSpace H] [T2Space H]

/-- The splitting in the second factor commutes with all three maps. -/
theorem sumRight_natural (f : A →L[Λᵐᵒᵖ] C) (g : B →L[Λ] D) (h : F →L[Λ] H)
    (t : CompletedTensor Λ A (B × F)) :
    sumRight (map f (g.prodMap h) t) =
      ((map f g).prodMap (map f h)) (sumRight t) := by
  let u : CompletedTensor Λ A (B × F) →ₜ+ CompletedTensor Λ A B × CompletedTensor Λ A F :=
    ⟨sumRight.toAddEquiv.toAddMonoidHom, sumRight.continuous⟩
  let v : CompletedTensor Λ C (D × H) →ₜ+ CompletedTensor Λ C D × CompletedTensor Λ C H :=
    ⟨sumRight.toAddEquiv.toAddMonoidHom, sumRight.continuous⟩
  suffices v.comp (map f (g.prodMap h)) = ((map f g).prodMap (map f h)).comp u from
    DFunLike.congr_fun this t
  apply addHom_ext
  rintro a ⟨b, x⟩
  change sumRight (map f (g.prodMap h) (tmul Λ a (b, x))) =
    ((map f g).prodMap (map f h)) (sumRight (tmul Λ a (b, x)))
  rw [sumRight_tmul, map_tmul]
  change sumRight (tmul Λ (f a) (g b, h x)) =
    (map f g (tmul Λ a b), map f h (tmul Λ a x))
  rw [sumRight_tmul, map_tmul, map_tmul]

/-- The splitting in the first factor commutes with all three maps. -/
theorem sumLeft_natural (f : A →L[Λᵐᵒᵖ] C) (g : E →L[Λᵐᵒᵖ] G) (h : B →L[Λ] D)
    (t : CompletedTensor Λ (A × E) B) :
    sumLeft (map (f.prodMap g) h t) =
      ((map f h).prodMap (map g h)) (sumLeft t) := by
  let u : CompletedTensor Λ (A × E) B →ₜ+ CompletedTensor Λ A B × CompletedTensor Λ E B :=
    ⟨sumLeft.toAddEquiv.toAddMonoidHom, sumLeft.continuous⟩
  let v : CompletedTensor Λ (C × G) D →ₜ+ CompletedTensor Λ C D × CompletedTensor Λ G D :=
    ⟨sumLeft.toAddEquiv.toAddMonoidHom, sumLeft.continuous⟩
  suffices v.comp (map (f.prodMap g) h) = ((map f h).prodMap (map g h)).comp u from
    DFunLike.congr_fun this t
  apply addHom_ext
  rintro ⟨a, x⟩ b
  change sumLeft (map (f.prodMap g) h (tmul Λ (a, x) b)) =
    ((map f h).prodMap (map g h)) (sumLeft (tmul Λ (a, x) b))
  rw [sumLeft_tmul, map_tmul]
  change sumLeft (tmul Λ (f a, g x) (h b)) =
    (map f h (tmul Λ a b), map g h (tmul Λ x b))
  rw [sumLeft_tmul, map_tmul, map_tmul]

end CompletedTensor

end CompletedGroupAlgebra
