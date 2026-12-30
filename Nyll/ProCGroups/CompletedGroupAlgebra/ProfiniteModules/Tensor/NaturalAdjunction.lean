/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.LinearAdjunction
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.LinearMap

/-!
# Naturality of the tensor-Hom adjunction

Simultaneous changes of the bimodule, the left module, and the
discrete target give a commutative square (Ribes–Zalesskii,
Proposition 5.5.4(c)).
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
variable {C : Type*} [AddCommGroup C] [TopologicalSpace C] [Module Λᵐᵒᵖ C]
variable [ContinuousConstSMul Λᵐᵒᵖ C] [IsTopologicalAddGroup C] [CompactSpace C]
variable [T2Space C] [TotallyDisconnectedSpace C]
variable [Module Δ C] [SMulCommClass Δ Λᵐᵒᵖ C] [ContinuousConstSMul Δ C]
variable {D : Type*} [AddCommGroup D] [TopologicalSpace D] [Module Λ D]
variable [CompactSpace D] [T2Space D]
variable {N : Type*} [AddCommGroup N] [TopologicalSpace N] [Module Δ N]
variable [DiscreteTopology N] [ContinuousSMul Δ N]

variable (u : C →L[Λᵐᵒᵖ] A) (v : D →L[Λ] B) (w : M →L[Δ] N)
variable (hu : ∀ (d : Δ) c, u (d • c) = d • u c)

/-- Precompose in the bimodule and postcompose in the target of Hom. -/
def changeHom :
    CompactOpenHom Δ A M →L[Λ] CompactOpenHom Δ C N :=
  let i : C →L[Δ] A :=
    { toFun := u
      map_add' := map_add u
      map_smul' := hu
      cont := u.continuous }
  let k := (postcomp C w).comp (precomp M i)
  { toFun := k
    map_add' := map_add k
    map_smul' r f := CompactOpenHom.ext fun c ↦
      (congrArg (fun a ↦ w (f a)) (map_smul u (MulOpposite.op r) c)).symm
    cont := k.continuous }

/-- Change the three variables in the iterated Hom. -/
def changeCurried (f : CompactOpenHom Λ B (CompactOpenHom Δ A M)) :
    CompactOpenHom Λ D (CompactOpenHom Δ C N) :=
  ofMap ((changeHom u w hu).comp (f.toMap.comp v))

/-- The tensor-Hom equivalence commutes with precomposition in both
source variables and postcomposition in the target variable. -/
theorem tensorHomEquiv_natural (f : CompactOpenHom Λ B (CompactOpenHom Δ A M)) :
    (tensorHomEquiv (changeCurried u v w hu f)).toMap =
      w.comp ((tensorHomEquiv f).toMap.comp (mapLinear u v hu)) := by
  apply linearMap_ext
  intro c d
  change tensorHomEquiv (changeCurried u v w hu f) (tmul Λ c d) =
    w (tensorHomEquiv f (mapLinear u v hu (tmul Λ c d)))
  rw [tensorHomEquiv_tmul, mapLinear_tmul, tensorHomEquiv_tmul]
  rfl

end CompletedTensor

end CompletedGroupAlgebra
