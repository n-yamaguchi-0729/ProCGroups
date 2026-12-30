/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.InverseSystems.GroupUniversalProperty
public import Nyll.ProCGroups.InverseSystems.CompatibilityAndSurjectivity
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-!
# Compact groups as limits of separating quotient families

A compatible cone of surjective continuous homomorphisms from a compact
group onto a directed family of Hausdorff groups presents the source
as their inverse limit exactly when the kernels separate points.
-/

@[expose] public section

namespace ProCGroups.InverseSystems.InverseSystem

universe u v w

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirectedOrder I]
  (S : InverseSystem.{u, v} (I := I)) [∀ i, Group (S.X i)]
  [IsGroupSystem S] [∀ i, T2Space (S.X i)]
  {G : Type w} [Group G] [TopologicalSpace G] [CompactSpace G]
  (q : ∀ i, G →ₜ* S.X i) (hc : S.CompatibleMaps fun i ↦ q i)
  (hs : ∀ i, Function.Surjective (q i))

include hs in
/-- A family of epimorphisms from a compact group induces a bijective
map to the limit if and only if their kernels intersect trivially. -/
theorem bijective_groupLift_iff :
    Function.Bijective (S.groupLift q hc) ↔
      ∀ g : G, (∀ i, q i g = 1) → g = 1 := by
  constructor
  · intro h g hg
    apply h.1
    apply S.ext
    exact fun i ↦ (hg i).trans (map_one (q i)).symm
  · intro h
    exact ⟨(injective_iff_map_eq_one _).mpr fun g hg ↦
      h g fun i ↦ congrArg (S.projection i) hg,
      S.surjective_inverseLimitLift _ (fun i ↦ (q i).continuous) hc hs directed_id⟩

/-- The continuous group isomorphism from a separating family of quotients. -/
noncomputable def equivOfSeparating (h : ∀ g : G, (∀ i, q i g = 1) → g = 1) :
    G ≃ₜ* S.inverseLimit :=
  ContinuousMulEquiv.ofBijectiveCompactToT2 (S.groupLift q hc).toMonoidHom
    (S.groupLift q hc).continuous ((S.bijective_groupLift_iff q hc hs).mpr h)

/-- The isomorphism induces the original given quotient maps. -/
theorem projection_equivOfSeparating (h : ∀ g : G, (∀ i, q i g = 1) → g = 1)
    (i : I) (x : G) :
    S.projection i (S.equivOfSeparating q hc hs h x) = q i x :=
  rfl

end ProCGroups.InverseSystems.InverseSystem
