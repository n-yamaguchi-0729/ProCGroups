/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.Map
public import Nyll.ProCGroups.FreeProC.ResidualQuotients.IteratedQuotients

/-!
# Comparing completions for nested formations
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Completion

open FiniteGroupClass ProC

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation)
variable {D : FiniteGroupClass.{u}} (hD : D.Formation)
    (hDC : ∀ {Q : Type u} [Group Q], D Q → C Q)
    (G : Type u) [Group G]

/-- The canonical map of completions for an inclusion of formations. -/
def changeFormation : proCCompletion C hC G →ₜ* proCCompletion D hD G :=
  residualQuotientMapOfClassInclusion
    (G := ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) hDC

/-- This comparison map preserves the images of the abstract group. -/
@[simp]
theorem changeFormation_apply (x : G) :
    changeFormation hC hD hDC G (canonicalHom hC G x) = canonicalHom hD G x := rfl

/-- Comparison maps between completions are continuous epimorphisms. -/
theorem changeFormation_surjective : Function.Surjective (changeFormation hC hD hDC G) :=
  residualQuotientMapOfClassInclusion_surjective
    (G := ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) hDC

/-- The kernel is exactly the smaller formation's residual core. -/
theorem ker_changeFormation :
    (changeFormation hC hD hDC G).toMonoidHom.ker =
      proCResidualCore D (proCCompletion C hC G) :=
  ker_residualQuotientMapOfClassInclusion
    (G := ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) hD hDC

/-- The completion for the smaller formation as a maximal quotient of
the completion for the larger formation. -/
def residualQuotientEquiv :
    proCCompletion C hC G ⧸ proCResidualCore D (proCCompletion C hC G) ≃ₜ*
      proCCompletion D hD G :=
  ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective _
    (changeFormation_surjective hC hD hDC G) (ker_changeFormation hC hD hDC G)

/-- The comparison isomorphism acts as expected on representatives. -/
@[simp]
theorem residualQuotientEquiv_mk (x : proCCompletion C hC G) :
    residualQuotientEquiv hC hD hDC G (QuotientGroup.mk' _ x) =
      changeFormation hC hD hDC G x :=
  ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective_mk _
    (changeFormation_surjective hC hD hDC G) (ker_changeFormation hC hD hDC G) x

/-- The canonical comparison is transitive along nested formations. -/
theorem changeFormation_comp {E : FiniteGroupClass.{u}} (hE : E.Formation)
    (hED : ∀ {Q : Type u} [Group Q], E Q → D Q) :
    (changeFormation hD hE hED G).comp (changeFormation hC hD hDC G) =
      changeFormation hC hE (fun h ↦ hDC (hED h)) G :=
  hom_ext hC fun _ ↦ rfl

variable {G} {H : Type u} [Group H]

/-- Every map continuous in both topologies gives a commuting square
of comparison maps. -/
theorem changeFormation_natural (f : G →* H)
    (hf : @Continuous G H (proCTopology hC G) (proCTopology hC H) f)
    (hf' : @Continuous G H (proCTopology hD G) (proCTopology hD H) f) :
    (changeFormation hC hD hDC H).comp (completionMap hC f hf) =
      (completionMap hD f hf').comp (changeFormation hC hD hDC G) := by
  apply hom_ext hC
  intro x
  rw [ContinuousMonoidHom.comp_toFun, ContinuousMonoidHom.comp_toFun,
    completionMap_apply, changeFormation_apply, changeFormation_apply, completionMap_apply]

end ProCGroups.Completion
