/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.LinearLift
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.DiscreteSubmodules

/-!
# Middle-linear maps to discrete modules

When the target is discrete, compactness of the source places the
image in a finite submodule. The profinite universal property therefore
applies to these targets as well (Ribes–Zalesskii, §5.5).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace MiddleLinear

open CompletedTensor

variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable [ContinuousConstSMul Λᵐᵒᵖ A]
variable {M : Type*} [AddCommGroup M] [TopologicalSpace M]
variable {Δ : Type*} [Ring Δ] [Module Δ M]
variable {f : A → B → M}

omit [ContinuousConstSMul Λᵐᵒᵖ A] in
/-- Restrict the codomain of a middle-linear map to any submodule
containing its values. -/
theorem codRestrict (h : MiddleLinear Λ f) (S : Submodule Δ M)
    (hs : ∀ a b, f a b ∈ S) :
    MiddleLinear Λ (fun a b ↦ (⟨f a b, hs a b⟩ : S)) where
  continuous := h.continuous.subtype_mk _
  add_left x y z := Subtype.ext (h.add_left x y z)
  add_right x y z := Subtype.ext (h.add_right x y z)
  balance r x y := Subtype.ext (h.balance r x y)

variable [IsTopologicalAddGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
variable [CompactSpace B] [T2Space B]
variable [Module Δ A] [SMulCommClass Δ Λᵐᵒᵖ A] [ContinuousConstSMul Δ A]
variable [TopologicalSpace Δ] [CompactSpace Δ]
variable [DiscreteTopology M] [ContinuousSMul Δ M]

/-- A continuous pairing into a discrete module over a compact ring has
a unique linear lift whenever it respects that ring's action. -/
theorem existsUnique_discreteLift (h : MiddleLinear Λ f)
    (hs : ∀ (d : Δ) a b, f (d • a) b = d • f a b) :
    ∃! g : CompletedTensor Λ A B →L[Δ] M, ∀ a b, g (tmul Λ a b) = f a b := by
  obtain ⟨S, hS, hr⟩ := exists_finite_submodule_containing Δ
    (isCompact_range h.continuous).finite_of_discrete
  have he : ∀ a b, f a b ∈ S := fun a b ↦ hr ⟨(a, b), rfl⟩
  let k := (h.codRestrict S he).linearLift (fun (d : Δ) a b ↦ Subtype.ext (hs d a b))
  let g : CompletedTensor Λ A B →L[Δ] M := S.subtypeL.comp k
  have hg : ∀ a b, g (tmul Λ a b) = f a b := fun a b ↦
    congrArg Subtype.val ((h.codRestrict S he).lift_tmul a b)
  exact ⟨g, hg, fun _ hv ↦ linearMap_ext fun a b ↦ (hv a b).trans (hg a b).symm⟩

/-- The canonical lift to a discrete module. -/
def discreteLift (h : MiddleLinear Λ f) (hs : ∀ (d : Δ) a b, f (d • a) b = d • f a b) :
    CompletedTensor Λ A B →L[Δ] M :=
  (h.existsUnique_discreteLift hs).exists.choose

/-- The discrete lift agrees with the pairing on pure tensors. -/
theorem discreteLift_tmul (h : MiddleLinear Λ f) (hs : ∀ (d : Δ) a b, f (d • a) b = d • f a b)
    (a : A) (b : B) : h.discreteLift hs (tmul Λ a b) = f a b :=
  (h.existsUnique_discreteLift hs).exists.choose_spec a b

end MiddleLinear

end CompletedGroupAlgebra
