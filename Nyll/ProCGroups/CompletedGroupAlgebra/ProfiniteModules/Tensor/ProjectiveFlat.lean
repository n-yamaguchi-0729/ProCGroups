/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.RightExact
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.ProfiniteExtension

/-!
# Projective profinite modules are flat

The dual of the projective module is injective. Thus precomposition by
a monomorphism on the appropriate character model is onto. This gives
the missing injection at the start of a tensored short exact sequence
(Ribes–Zalesskii, Proposition 5.5.3(e,f)).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompletedTensor

open CompactOpenHom

universe w

variable {Λ : Type*} [Ring Λ] [TopologicalSpace Λ] [CompactSpace Λ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A]
variable [ContinuousSMul Λᵐᵒᵖ A] [IsTopologicalAddGroup A] [CompactSpace A]
variable [T2Space A] [TotallyDisconnectedSpace A]
variable {C : Type*} [AddCommGroup C] [TopologicalSpace C] [Module Λᵐᵒᵖ C]
variable [ContinuousSMul Λᵐᵒᵖ C] [IsTopologicalAddGroup C] [CompactSpace C]
variable [T2Space C] [TotallyDisconnectedSpace C]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable [CompactSpace B] [T2Space B]
variable [ContinuousSMul Λ B] [IsTopologicalAddGroup B] [TotallyDisconnectedSpace B]
variable {D : Type*} [AddCommGroup D] [TopologicalSpace D] [Module Λ D]
variable [CompactSpace D] [T2Space D]
variable [ContinuousSMul Λ D] [IsTopologicalAddGroup D] [TotallyDisconnectedSpace D]

/-- Tensoring with a projective left module preserves every injective
homomorphism of profinite right modules. -/
theorem map_injective_left (h : ProfiniteProjective.{w} Λ B)
    {i : A →L[Λᵐᵒᵖ] C} (hi : Function.Injective i) :
    Function.Injective (map i (ContinuousLinearMap.id Λ B)) := by
  have h' : DiscreteInjective.{w} Λᵐᵒᵖ (ModuleDual B) :=
    profiniteProjective_iff_dual_injective.mp h
  apply ModuleDual.injective_of_surjective_model dualOnLeft dualOnLeft _
    (precomp (ModuleDual B) i).toAddMonoidHom (pullHom_map_left i)
  intro f
  obtain ⟨g, hg⟩ := h'.profinite_extension i hi f.toMap
  exact ⟨ofMap g, CompactOpenHom.ext fun x ↦ DFunLike.congr_fun hg x⟩

/-- Tensoring with a projective right module preserves every injective
homomorphism of profinite left modules. -/
theorem map_injective_right (h : ProfiniteProjective.{w} Λᵐᵒᵖ A)
    {i : B →L[Λ] D} (hi : Function.Injective i) :
    Function.Injective (map (ContinuousLinearMap.id Λᵐᵒᵖ A) i) := by
  have h' : DiscreteInjective.{w} Λ (OppositeDual A) := h.oppositeDual_injective
  apply ModuleDual.injective_of_surjective_model dualOnRight dualOnRight _
    (precomp (OppositeDual A) i).toAddMonoidHom (pullHom_map_right i)
  intro f
  obtain ⟨g, hg⟩ := h'.profinite_extension i hi f.toMap
  exact ⟨ofMap g, CompactOpenHom.ext fun x ↦ DFunLike.congr_fun hg x⟩

end CompletedTensor

end CompletedGroupAlgebra
