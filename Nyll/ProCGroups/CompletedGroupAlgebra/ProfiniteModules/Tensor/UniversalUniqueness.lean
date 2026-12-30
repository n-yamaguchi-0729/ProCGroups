/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.UniversalProperty
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.DiscreteLift

/-!
# Uniqueness and generators for universal pairings

The arguments here apply to any object representing the middle-linear
maps, without choosing a construction (Ribes–Zalesskii, §5.5).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace MiddleLinear
namespace IsUniversal

universe u v

variable {R : Type*} [Ring R] [TopologicalSpace R]
variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable {T : Type u} [AddCommGroup T] [TopologicalSpace T] [Module R T]
variable {p : A → B → T}
variable {M : Type v} [AddCommGroup M] [TopologicalSpace M] [Module R M]
variable [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M] [TotallyDisconnectedSpace M]
variable [ContinuousSMul R M]

/-- Comparing homomorphisms on the universal pairing suffices. -/
theorem ext (hp : IsUniversal.{v} R Λ p) {g h : T →L[R] M}
    (he : ∀ a b, g (p a b) = h (p a b)) : g = h := by
  let k : T →ₜ+ M := ⟨h.toLinearMap.toAddMonoidHom, h.continuous⟩
  exact (hp.2 (hp.1.comp k)).unique he (fun _ _ ↦ rfl)

variable [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T] [TotallyDisconnectedSpace T]
variable [ContinuousSMul R T]

/-- Two universal pairings are related by a unique topological module
isomorphism carrying one to the other. -/
theorem existsUnique_equiv {q : A → B → M}
    (hp : IsUniversal.{v} R Λ p) (hp' : IsUniversal.{u} R Λ p)
    (hq : IsUniversal.{u} R Λ q) (hq' : IsUniversal.{v} R Λ q) :
    ∃! e : T ≃L[R] M, ∀ a b, e (p a b) = q a b := by
  obtain ⟨g, hg, -⟩ := hp.2 hq.1
  obtain ⟨f, hf, -⟩ := hq.2 hp.1
  have hl : f.comp g = ContinuousLinearMap.id R T := hp'.ext fun a b ↦
    (congrArg f (hg a b)).trans (hf a b)
  have hr : g.comp f = ContinuousLinearMap.id R M := hq'.ext fun a b ↦
    (congrArg g (hf a b)).trans (hg a b)
  let e : T ≃L[R] M :=
    { g.toLinearMap with
      invFun := f
      left_inv := fun x ↦ DFunLike.congr_fun hl x
      right_inv := fun x ↦ DFunLike.congr_fun hr x
      continuous_toFun := g.continuous
      continuous_invFun := f.continuous }
  refine ⟨e, hg, ?_⟩
  intro k hk
  have he : k.toContinuousLinearMap = g :=
    hp.ext fun a b ↦ (hk a b).trans (hg a b).symm
  exact ContinuousLinearEquiv.ext <| funext fun x ↦ DFunLike.congr_fun he x

/-- The pure elements of any universal pairing topologically generate
its target module. -/
theorem dense_span (hp : IsUniversal.{u} R Λ p) :
    Dense (Submodule.span R (Set.range (Function.uncurry p)) : Set T) := by
  let S := Submodule.span R (Set.range (Function.uncurry p))
  let H := S.topologicalClosure
  have : IsClosed (H : Set T) := S.isClosed_topologicalClosure
  have : CompactSpace H := isCompact_iff_compactSpace.mp this.isCompact
  have he : ∀ a b, p a b ∈ H :=
    fun a b ↦ S.le_topologicalClosure (Submodule.subset_span ⟨(a, b), rfl⟩)
  obtain ⟨g, hg, -⟩ := hp.2 (hp.1.codRestrict H he)
  have hk : H.subtypeL.comp g = ContinuousLinearMap.id R T :=
    hp.ext fun a b ↦ congrArg Subtype.val (hg a b)
  intro x
  change x ∈ H
  have hx : (g x : T) = x := DFunLike.congr_fun hk x
  exact hx ▸ (g x).property

end IsUniversal
end MiddleLinear

end CompletedGroupAlgebra
