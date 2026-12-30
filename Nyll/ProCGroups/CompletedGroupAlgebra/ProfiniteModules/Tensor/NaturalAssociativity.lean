/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.SecondLinearMap
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.Associativity
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.LinearMap

/-!
# Naturality of completed tensor associativity

The associator is natural in the right module, the connecting
bimodule, and the left module (Ribes–Zalesskii, Proposition 5.5.4(d)).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompletedTensor

open CompactOpenHom

attribute [local instance] sourceModule SecondAction.module SecondAction.continuousConstSMul
  SMulCommClass.symm

variable {Λ Δ : Type*} [Ring Λ] [Ring Δ] [TopologicalSpace Δ] [CompactSpace Δ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A]
variable [ContinuousConstSMul Λᵐᵒᵖ A] [CompactSpace A] [T2Space A]
variable {D : Type*} [AddCommGroup D] [TopologicalSpace D] [Module Δᵐᵒᵖ D]
variable [ContinuousSMul Δᵐᵒᵖ D] [IsTopologicalAddGroup D] [CompactSpace D]
variable [T2Space D] [TotallyDisconnectedSpace D]
variable [Module Δ A] [SMulCommClass Δ Λᵐᵒᵖ A]
variable [IsTopologicalAddGroup A] [TotallyDisconnectedSpace A] [ContinuousConstSMul Δ A]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable [CompactSpace B] [T2Space B]

variable {C : Type*} [AddCommGroup C] [TopologicalSpace C] [Module Λᵐᵒᵖ C]
variable [ContinuousConstSMul Λᵐᵒᵖ C] [IsTopologicalAddGroup C] [CompactSpace C]
variable [T2Space C] [TotallyDisconnectedSpace C]
variable [Module Δ C] [SMulCommClass Δ Λᵐᵒᵖ C] [ContinuousConstSMul Δ C]
variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module Λ E]
variable [CompactSpace E] [T2Space E]
variable {F : Type*} [AddCommGroup F] [TopologicalSpace F] [Module Δᵐᵒᵖ F]
variable [ContinuousSMul Δᵐᵒᵖ F] [IsTopologicalAddGroup F] [CompactSpace F]
variable [T2Space F] [TotallyDisconnectedSpace F]

/-- Commutation with changes of all three modules. The map of bimodules
is bundled with right linearity, with left linearity given separately. -/
theorem assoc_natural (f : D →L[Δᵐᵒᵖ] F) (g : A →L[Λᵐᵒᵖ] C) (h : B →L[Λ] E)
    (hg : ∀ (r : Δ) a, g (r • a) = r • g a) (t : CompletedTensor Δ D (CompletedTensor Λ A B)) :
    let v : A →L[Δ] C :=
      { toFun := g, map_add' := map_add g, map_smul' := hg, cont := g.continuous }
    assoc (map f (mapLinear g h hg) t) =
      map (mapSecondLinear f v (fun (r : Λᵐᵒᵖ) a ↦ map_smul g r a)) h (assoc t) := by
  intro v
  let u : CompletedTensor Δ D (CompletedTensor Λ A B) →ₜ+
      CompletedTensor Λ (CompletedTensor Δ D A) B :=
    ⟨assoc.toAddEquiv.toAddMonoidHom, assoc.continuous⟩
  let w : CompletedTensor Δ F (CompletedTensor Λ C E) →ₜ+
      CompletedTensor Λ (CompletedTensor Δ F C) E :=
    ⟨assoc.toAddEquiv.toAddMonoidHom, assoc.continuous⟩
  let k := mapSecondLinear f v (fun (r : Λᵐᵒᵖ) a ↦ map_smul g r a)
  suffices w.comp (map f (mapLinear g h hg)) = (map k h).comp u from
    DFunLike.congr_fun this t
  apply nested_ext
  intro d a b
  change assoc (map f (mapLinear g h hg) (tmul Δ d (tmul Λ a b))) =
    map k h (assoc (tmul Δ d (tmul Λ a b)))
  rw [map_tmul, mapLinear_tmul, assoc_tmul, assoc_tmul, map_tmul]
  unfold k
  rw [mapSecondLinear_tmul]
  rfl

end CompletedTensor

end CompletedGroupAlgebra
