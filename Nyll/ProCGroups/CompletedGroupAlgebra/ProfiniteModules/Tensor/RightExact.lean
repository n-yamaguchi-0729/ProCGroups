/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.NaturalDuality
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.MapAdditivity
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.HomLeftExact

/-!
# Right exactness of the completed tensor product

Dualizing in either variable reduces right exactness to left exactness
of continuous Hom, without a choice of inverse limit presentation
(Ribes–Zalesskii, Proposition 5.5.3(a,f)).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompletedTensor

open CompactOpenHom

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
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable [CompactSpace B] [T2Space B]
variable {D : Type*} [AddCommGroup D] [TopologicalSpace D] [Module Λ D]
variable [CompactSpace D] [T2Space D]
variable {F : Type*} [AddCommGroup F] [TopologicalSpace F] [Module Λ F]
variable [CompactSpace F] [T2Space F]

variable (A) in
/-- Tensoring an exact sequence ending in a surjection with a fixed
right module preserves both exactness and surjectivity. -/
theorem rightExact_right {i : B →L[Λ] D} {p : D →L[Λ] F}
    (he : Function.Exact i p) (hp : Function.Surjective p) :
    Function.Exact (map (ContinuousLinearMap.id Λᵐᵒᵖ A) i)
      (map (ContinuousLinearMap.id Λᵐᵒᵖ A) p) ∧
      Function.Surjective (map (ContinuousLinearMap.id Λᵐᵒᵖ A) p) := by
  refine ⟨?_, map_surjective (fun a ↦ ⟨a, rfl⟩) hp⟩
  apply (ModuleDual.exact_iff_model dualOnRight dualOnRight dualOnRight _ _
    (precomp (OppositeDual A) i).toAddMonoidHom (precomp (OppositeDual A) p).toAddMonoidHom
    (pullHom_map_right i) (pullHom_map_right p)).mp
  exact precomp_exact (OppositeDual A)
    (p.continuous.isClosedMap.isQuotientMap p.continuous hp) he

variable (B) [ContinuousConstSMul Λ B] in
/-- Tensoring an exact sequence ending in a surjection with a fixed
left module preserves both exactness and surjectivity. -/
theorem rightExact_left {i : A →L[Λᵐᵒᵖ] C} {p : C →L[Λᵐᵒᵖ] E}
    (he : Function.Exact i p) (hp : Function.Surjective p) :
    Function.Exact (map i (ContinuousLinearMap.id Λ B))
      (map p (ContinuousLinearMap.id Λ B)) ∧
      Function.Surjective (map p (ContinuousLinearMap.id Λ B)) := by
  refine ⟨?_, map_surjective hp (fun b ↦ ⟨b, rfl⟩)⟩
  apply (ModuleDual.exact_iff_model dualOnLeft dualOnLeft dualOnLeft _ _
    (precomp (ModuleDual B) i).toAddMonoidHom (precomp (ModuleDual B) p).toAddMonoidHom
    (pullHom_map_left i) (pullHom_map_left p)).mp
  exact precomp_exact (ModuleDual B)
    (p.continuous.isClosedMap.isQuotientMap p.continuous hp) he

end CompletedTensor

end CompletedGroupAlgebra
