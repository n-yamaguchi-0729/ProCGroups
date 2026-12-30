/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.InverseSystems.LimitComparison

/-!
# The universal property for inverse limits of topological groups

This is the topological group case of Ribes–Zalesskii, Proposition 1.1.1.
The source of a lifted morphism need not be compact or Hausdorff.
-/

@[expose] public section

namespace ProCGroups.InverseSystems.InverseSystem

universe u v w

variable {I : Type u} [Preorder I] (S : InverseSystem.{u, v} (I := I))
  [∀ i, Group (S.X i)] {G : Type w} [Group G] [TopologicalSpace G]

/-- The universal property in topological groups. The choice of source
universe allows testing both the proposed cone and the compatible-family
model, after lifting their carriers if necessary. -/
structure IsGroupLimit (π : ∀ i, G →ₜ* S.X i) : Prop where
  /-- The projections commute with the transition maps. -/
  compatible : S.CompatibleMaps (fun i ↦ π i)
  /-- Existence and uniqueness of a continuous homomorphism over the stages. -/
  universal : ∀ {L : Type max u v w} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    (ρ : ∀ i, L →ₜ* S.X i), S.CompatibleMaps (fun i ↦ ρ i) →
    ∃! f : L →ₜ* G, ∀ i x, π i (f x) = ρ i x

variable {S} {π : ∀ i, G →ₜ* S.X i}

/-- The universal property for spaces gives the corresponding lift of a
compatible family of homomorphisms, in every source universe. -/
theorem IsInverseLimit.existsUnique_continuousHom
    (hπ : S.IsInverseLimit (fun i ↦ π i)) {L : Type*} [Group L] [TopologicalSpace L]
    (ρ : ∀ i, L →ₜ* S.X i) (hc : S.CompatibleMaps (fun i ↦ ρ i)) :
    ∃! f : L →ₜ* G, ∀ i x, π i (f x) = ρ i x := by
  obtain ⟨f, ⟨hfc, hf⟩, _⟩ := hπ.existsUnique_continuous
    (fun i ↦ (ρ i).continuous_toFun) hc
  have h (i : I) (x : L) : π i (f x) = ρ i x := congrFun (hf i) x
  have hm (x y : L) : f (x * y) = f x * f y := by
    apply hπ.eq_of_proj_eq
    intro i
    rw [h, map_mul, map_mul, h, h]
  refine ⟨⟨MonoidHom.mk' f hm, hfc⟩, h, ?_⟩
  exact fun _ hg ↦ ContinuousMonoidHom.ext fun x ↦ hπ.eq_of_proj_eq fun i ↦
    (hg i x).trans (h i x).symm

/-- A limiting cone of spaces with homomorphic legs is limiting in
topological groups. -/
theorem IsInverseLimit.isGroupLimit (hπ : S.IsInverseLimit (fun i ↦ π i)) :
    S.IsGroupLimit π :=
  ⟨hπ.compatible, hπ.existsUnique_continuousHom⟩

variable (S) [IsGroupSystem S]

/-- Projection to a stage as a continuous group homomorphism. -/
def groupProjection (i : I) : S.inverseLimit →ₜ* S.X i :=
  ⟨projectionHom S i, S.continuous_projection i⟩

/-- **Ribes–Zalesskii, Proposition 1.1.1(a), groups.** The compatible-family
cone satisfies the group universal property. -/
theorem isGroupLimit_groupProjection : S.IsGroupLimit S.groupProjection :=
  IsInverseLimit.isGroupLimit S.isInverseLimit_projection

/-- The canonical homomorphism defined by a compatible cone. -/
def groupLift (π : ∀ i, G →ₜ* S.X i) (hπ : S.CompatibleMaps (fun i ↦ π i)) :
    G →ₜ* S.inverseLimit where
  toFun := S.inverseLimitLift _ hπ
  map_one' := S.ext fun i ↦ map_one (π i)
  map_mul' x y := S.ext fun i ↦ map_mul (π i) x y
  continuous_toFun := S.continuous_inverseLimitLift _ (fun i ↦ (π i).continuous_toFun) hπ

end ProCGroups.InverseSystems.InverseSystem
