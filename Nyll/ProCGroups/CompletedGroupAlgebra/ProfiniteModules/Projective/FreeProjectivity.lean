/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.FreeLifting
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Free.Quotient

/-!
# Free profinite modules and projectivity

Freeness means having a pointed or unpointed profinite generating space
with the universal extension property. In particular, every power of the
coefficient ring is free and projective.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

open FreeModule

universe v w z

/-- A module free on a pointed or unpointed profinite space. The universe
of the test targets is independent of the universe of the basis. -/
def ProfiniteFree (R M : Type*) [Ring R] [TopologicalSpace R] [AddCommGroup M]
    [Module R M] [TopologicalSpace M] : Prop :=
  ∃ X : Type v, ∃ _ : TopologicalSpace X, ∃ _ : CompactSpace X, ∃ _ : T2Space X,
    ∃ _ : TotallyDisconnectedSpace X, ∃ Z : Set X, Z.Subsingleton ∧
      ∃ ι : X → M, IsFreeOn.{w} R Z ι

variable {R M : Type*} [Ring R] [TopologicalSpace R]
  [AddCommGroup M] [Module R M] [TopologicalSpace M]
variable {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N]

/-- Transport the extension property of a given basis along a topological
linear isomorphism. -/
theorem FreeModule.IsFreeOn.congr {X : Type*} [TopologicalSpace X] {Z : Set X} {ι : X → M}
    (h : IsFreeOn.{w} R Z ι) (e : M ≃L[R] N) : IsFreeOn.{w} R Z (e ∘ ι) := by
  refine ⟨e.continuous.comp h.1, fun x hx ↦ (congrArg e (h.2.1 x hx)).trans (map_zero e), ?_⟩
  intro A _ _ _ _ _ _ _ _ f hf hz
  obtain ⟨g, hg, huniq⟩ := h.2.2 A f hf hz
  refine ⟨g.comp e.symm.toContinuousLinearMap, fun x ↦ ?_, fun u hu ↦ ?_⟩
  · exact (congrArg g (e.symm_apply_apply (ι x))).trans (hg x)
  · rw [← huniq (u.comp e.toContinuousLinearMap) hu]
    exact ContinuousLinearMap.ext fun x ↦ congrArg u (e.apply_symm_apply x).symm

/-- An isomorphism preserves freeness. -/
theorem ProfiniteFree.congr (h : ProfiniteFree.{v, w} R M) (e : M ≃L[R] N) :
    ProfiniteFree.{v, w} R N := by
  obtain ⟨X, _, _, _, _, Z, hs, ι, hi⟩ := h
  exact ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, Z, hs, _, hi.congr e⟩

variable [CompactSpace R]

/-- All free profinite modules are projective (Ribes–Zalesskii,
Proposition 5.4.2(a)). -/
theorem ProfiniteFree.projective [CompactSpace M] [IsTopologicalAddGroup M]
    [TotallyDisconnectedSpace M] [ContinuousSMul R M]
    (h : ProfiniteFree.{v, w} R M) : ProfiniteProjective.{z} R M := by
  obtain ⟨X, _, _, _, _, Z, _, ι, hi⟩ := h
  exact hi.projective

variable (R) [IsTopologicalRing R]

/-- The canonical module on a pointed or unpointed space is free. -/
theorem profiniteFree_on {X : Type v} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] {Z : Set X} (hz : Z.Subsingleton) :
    ProfiniteFree.{v, w} R (On R Z) :=
  ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, Z, hz,
    generator R Z, continuous_generator R Z, fun _ hx ↦ generator_zero R Z hx,
      fun _ ↦ hasLiftTo_generator R Z⟩

/-- A power of the coefficient ring is free. -/
theorem profiniteFree_product (S : Type v) : ProfiniteFree.{v, w} R (S → R) := by
  let _ : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  exact ⟨OnePoint S, inferInstance, inferInstance, inferInstance, inferInstance,
    {OnePoint.infty}, Set.subsingleton_singleton, pointedProductBasis R S,
    continuous_pointedProductBasis R S, fun _ hx ↦
      (congrArg (pointedProductBasis R S) hx).trans (pointedProductBasis_zero R S),
    fun _ ↦ hasLiftTo_pointedProductBasis R S⟩

/-- A power of a profinite ring is a projective profinite module. -/
theorem profiniteProjective_product [TotallyDisconnectedSpace R] (S : Type v) :
    ProfiniteProjective.{w} R (S → R) :=
  (profiniteFree_product.{v, w} R S).projective

end CompletedGroupAlgebra
