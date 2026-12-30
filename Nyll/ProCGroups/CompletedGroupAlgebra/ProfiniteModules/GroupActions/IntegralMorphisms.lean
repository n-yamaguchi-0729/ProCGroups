/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.ModuleMorphisms
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.RestrictionEquivalence
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.EquivariantMaps

/-!
# Full faithfulness of restriction to the profinite group

For continuous additive maps, linearity over the completed integral group
ring is precisely equivariance. Thus restriction induces additive
equivalences on the morphism groups of both the profinite and the
discrete categories (Ribes–Zalesskii, Proposition 5.3.6(c,e)).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

open ProCGroups.Completion GroupAction

namespace IntegerGroupRing

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [TopologicalSpace M]
  [TopologicalSpace N] [T2Space N] [Module (CompletedGroupAlgebraCarrier ProfiniteInteger G) M]
  [Module (CompletedGroupAlgebraCarrier ProfiniteInteger G) N]
  [ContinuousSMul (CompletedGroupAlgebraCarrier ProfiniteInteger G) M]
  [ContinuousSMul (CompletedGroupAlgebraCarrier ProfiniteInteger G) N]

/-- Continuous additive maps are linear if and only if they respect
the group action. -/
theorem linear_iff_equivariant (f : M →ₜ+ N) :
    (∀ a : CompletedGroupAlgebraCarrier ProfiniteInteger G, ∀ x : M, f (a • x) = a • f x) ↔
      ∀ g : G, ∀ x : M, f (completedGroupAlgebraOf ProfiniteInteger G g • x) =
        completedGroupAlgebraOf ProfiniteInteger G g • f x := by
  rw [linear_iff]
  let _ := restrictCoeff ProfiniteInteger G M
  let _ := restrictCoeff ProfiniteInteger G N
  have := continuous_restrictCoeff ProfiniteInteger G M
  have := continuous_restrictCoeff ProfiniteInteger G N
  exact and_iff_right (IntegerAction.map_smul f)

variable [IsTopologicalAddGroup N]

/-- The additive equivalence on morphisms induced by restriction of
scalars to the group. -/
def homEquiv :
    letI := restrict ProfiniteInteger G M
    letI := restrict ProfiniteInteger G N
    (M →L[CompletedGroupAlgebraCarrier ProfiniteInteger G] N) ≃+ GroupModule.Hom G M N := by
  let _ := restrict ProfiniteInteger G M
  let _ := restrict ProfiniteInteger G N
  exact {
    toFun f := ⟨⟨f.toLinearMap.toAddMonoidHom, f.continuous⟩, fun _ x ↦ map_smul f _ x⟩
    invFun f := {
      toFun := f.val
      map_add' := map_add f.val
      map_smul' := (linear_iff_equivariant f.val).mpr f.property
      cont := f.val.continuous }
    left_inv _ := ContinuousLinearMap.ext fun _ ↦ rfl
    right_inv _ := GroupModule.Hom.ext fun _ ↦ rfl
    map_add' _ _ := GroupModule.Hom.ext fun _ ↦ rfl }

/-- A closed additive subgroup is a completed integral submodule precisely
when it is invariant under the group. -/
theorem stable_iff_group_stable [T2Space M] {H : AddSubgroup M} (hc : IsClosed (H : Set M)) :
    (∀ a : CompletedGroupAlgebraCarrier ProfiniteInteger G, ∀ x ∈ H, a • x ∈ H) ↔
      ∀ g : G, ∀ x ∈ H, completedGroupAlgebraOf ProfiniteInteger G g • x ∈ H := by
  rw [stable_iff hc]
  let _ := restrictCoeff ProfiniteInteger G M
  have := continuous_restrictCoeff ProfiniteInteger G M
  exact and_iff_right (fun r x hx ↦ (IntegerAction.submoduleOfClosed H hc).smul_mem r hx)

end IntegerGroupRing

end CompletedGroupAlgebra
