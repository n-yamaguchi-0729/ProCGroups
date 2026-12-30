/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.CommutingActions
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.IntegerLinearity

/-!
# Modules over the completed integral group algebra

The coefficient action is forced by continuity, so only the original
group action has to be specified. This gives uniqueness and the torsion
obstruction in Ribes–Zalesskii, Proposition 5.3.6(c,e).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

open ProCGroups.Completion GroupAction

namespace IntegerGroupRing

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {M : Type*} [AddCommGroup M] [TopologicalSpace M] [DistribMulAction G M]

variable (G M) in
/-- A continuous module structure over the completed integral group
algebra inducing the prescribed action of the group. -/
def Extends (a : Module (CompletedGroupAlgebraCarrier ProfiniteInteger G) M) : Prop :=
  (letI := a; ContinuousSMul (CompletedGroupAlgebraCarrier ProfiniteInteger G) M) ∧
    ∀ g : G, ∀ x : M, a.smul (completedGroupAlgebraOf ProfiniteInteger G g) x = g • x

variable {a b : Module (CompletedGroupAlgebraCarrier ProfiniteInteger G) M}

/-- The underlying action on a discrete module has torsion additive group. -/
theorem Extends.torsion [DiscreteTopology M] (h : Extends G M a) : IsAddTorsion M := by
  let _ := a
  have := h.1
  apply IntegerAction.exists_discrete_iff_isAddTorsion.mp
  exact ⟨restrictCoeff ProfiniteInteger G M, continuous_restrictCoeff ProfiniteInteger G M⟩

/-- A group action extension automatically extends every continuous
profinite integer action on the underlying abelian group. -/
theorem Extends.coefficients [T2Space M] [Module ProfiniteInteger M]
    [ContinuousSMul ProfiniteInteger M] (h : Extends G M a) :
    IsContinuousExtension ProfiniteInteger G M a := by
  let _ := a
  have := h.1
  have he := IntegerAction.module_unique (restrictCoeff ProfiniteInteger G M)
    ‹Module ProfiniteInteger M› (continuous_restrictCoeff ProfiniteInteger G M) inferInstance
  exact ⟨h.1, fun r x ↦ congrArg (fun c : Module ProfiniteInteger M ↦ c.smul r x) he, h.2⟩

/-- Any continuous action of the completed integral algebra extending the
given group action is unique. -/
theorem Extends.unique [T2Space M] (ha : Extends G M a) (hb : Extends G M b) : a = b := by
  let _ := a
  have := ha.1
  let _ := restrictCoeff ProfiniteInteger G M
  have := continuous_restrictCoeff ProfiniteInteger G M
  exact ha.coefficients.unique hb.coefficients

/-- A group module with a continuous profinite integer action has a
unique extension whenever the scalar orbit extension is continuous. -/
theorem existsUnique_of_continuousExtension [T2Space M] [Module ProfiniteInteger M]
    (h : ∃ a, IsContinuousExtension ProfiniteInteger G M a) :
    ∃! a : Module (CompletedGroupAlgebraCarrier ProfiniteInteger G) M, Extends G M a := by
  obtain ⟨a, ha⟩ := h
  have he : Extends G M a := ⟨ha.1, ha.2.2⟩
  exact ⟨a, he, fun b hb ↦ hb.unique he⟩

end IntegerGroupRing

end CompletedGroupAlgebra
