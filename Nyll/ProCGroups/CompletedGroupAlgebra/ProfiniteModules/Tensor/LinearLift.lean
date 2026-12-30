/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.AdditiveLift

/-!
# Lifting middle-linear maps over a second scalar ring

If a second ring acts on the right module by endomorphisms, a pairing
has a linear lift precisely when it respects this action. In particular
this applies to the central coefficients of an algebra.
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
variable [IsTopologicalAddGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
variable [CompactSpace B] [T2Space B]
variable {M : Type*} [AddCommGroup M] [TopologicalSpace M]
variable [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M] [TotallyDisconnectedSpace M]
variable {f : A → B → M}
variable {Δ : Type*} [Ring Δ] [Module Δ A] [SMulCommClass Δ Λᵐᵒᵖ A]
  [ContinuousConstSMul Δ A]
variable [Module Δ M] [ContinuousConstSMul Δ M]

/-- A scalar identity on pure tensors extends by continuity. -/
theorem lift_smul (h : MiddleLinear Λ f) (hs : ∀ (d : Δ) a b, f (d • a) b = d • f a b)
    (d : Δ) (t : CompletedTensor Λ A B) : h.lift (d • t) = d • h.lift t := by
  let u : CompletedTensor Λ A B →ₜ+ M :=
    { toFun x := h.lift (d • x)
      map_zero' := by rw [smul_zero, map_zero]
      map_add' x y := by rw [smul_add, map_add]
      continuous_toFun := h.lift.continuous.comp (continuous_const_smul d) }
  let v : CompletedTensor Λ A B →ₜ+ M :=
    { toFun x := d • h.lift x
      map_zero' := by rw [map_zero, smul_zero]
      map_add' x y := by rw [map_add, smul_add]
      continuous_toFun := (continuous_const_smul d).comp h.lift.continuous }
  suffices u = v from DFunLike.congr_fun this t
  apply addHom_ext
  intro a b
  change h.lift (d • tmul Λ a b) = d • h.lift (tmul Λ a b)
  rw [← smul_tmul, h.lift_tmul, h.lift_tmul, hs]

/-- Lift a pairing respecting a second scalar action on the first factor. -/
def linearLift (h : MiddleLinear Λ f) (hs : ∀ (d : Δ) a b, f (d • a) b = d • f a b) :
    CompletedTensor Λ A B →L[Δ] M where
  toFun := h.lift
  map_add' := map_add h.lift
  map_smul' := h.lift_smul hs
  cont := h.lift.continuous

/-- The linear lift agrees with the pairing on pure tensors. -/
theorem linearLift_tmul (h : MiddleLinear Λ f) (hs : ∀ (d : Δ) a b, f (d • a) b = d • f a b)
    (a : A) (b : B) : h.linearLift hs (tmul Λ a b) = f a b := h.lift_tmul a b

/-- The linear universal property of the completed tensor product
(Ribes–Zalesskii, §5.5). -/
theorem existsUnique_linearLift (h : MiddleLinear Λ f)
    (hs : ∀ (d : Δ) a b, f (d • a) b = d • f a b) :
    ∃! g : CompletedTensor Λ A B →L[Δ] M, ∀ a b, g (tmul Λ a b) = f a b :=
  ⟨h.linearLift hs, h.linearLift_tmul hs,
    fun _ hg ↦ linearMap_ext fun a b ↦ (hg a b).trans (h.linearLift_tmul hs a b).symm⟩

/-- Linearity for the additional scalars is also necessary. -/
theorem existsUnique_linearLift_iff (h : MiddleLinear Λ f) :
    (∃! g : CompletedTensor Λ A B →L[Δ] M, ∀ a b, g (tmul Λ a b) = f a b) ↔
      ∀ (d : Δ) a b, f (d • a) b = d • f a b := by
  refine ⟨?_, h.existsUnique_linearLift⟩
  rintro ⟨g, hg, -⟩ d a b
  rw [← hg, smul_tmul, map_smul, hg]

end MiddleLinear

end CompletedGroupAlgebra
