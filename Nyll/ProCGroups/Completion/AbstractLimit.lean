/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.CanonicalHom
public import Nyll.ProCGroups.Completion.QuotientLimit

/-!
# The limit over all quotients in a formation

For a discrete source, the index type of open normal subgroups with
quotient in the formation includes every normal subgroup with quotient
in the formation. No subgroup-closure assumption is used.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Completion

open FiniteGroupClass ProC

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation)
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Projection from the abstract completion to an admissible quotient. -/
def quotientProjection (U : OpenNormalSubgroupInClass C G) :
    proCCompletion C hC G →ₜ* G ⧸ (U.val : Subgroup G) :=
  (existsUnique_lift_of_surjective hC U.property U.quotientProj.toMonoidHom
    U.quotientProj_surjective).exists.choose

/-- The extended projection agrees with the quotient on the abstract group. -/
@[simp]
theorem quotientProjection_apply (U : OpenNormalSubgroupInClass C G) (x : G) :
    quotientProjection hC U (canonicalHom hC G x) = U.quotientProj x :=
  (existsUnique_lift_of_surjective hC U.property U.quotientProj.toMonoidHom
    U.quotientProj_surjective).exists.choose_spec.2 x

/-- Each admissible quotient is an actual quotient of the completion. -/
theorem quotientProjection_surjective (U : OpenNormalSubgroupInClass C G) :
    Function.Surjective (quotientProjection hC U) :=
  (existsUnique_lift_of_surjective hC U.property U.quotientProj.toMonoidHom
    U.quotientProj_surjective).exists.choose_spec.1

variable (G) [DiscreteTopology G]

/-- **Ribes–Zalesskii, Example 2.1.6(1).** The pro-`C` completion
of an abstract group is the inverse limit of all quotients in `C`. -/
def completionEquivInverseLimit :
    proCCompletion C hC G ≃ₜ* (openNormalSubgroupInClassSystem C G).inverseLimit :=
  quotientConeEquiv hC (proCCompletion C hC G).property
    (ι := proCCompletionMap C hC G) (denseRange_canonicalHom hC G)
    (quotientProjection hC) (quotientProjection_apply hC)

variable {G}

/-- The canonical map into the inverse limit sends each group element
to its coherent family of residue classes. -/
theorem completionEquivInverseLimit_projection (U : OpenNormalSubgroupInClass C G) (x : G) :
    (openNormalSubgroupInClassSystem C G).projection (OrderDual.toDual U)
      (completionEquivInverseLimit hC G (canonicalHom hC G x)) = U.quotientProj x :=
  quotientProjection_apply hC U x

include hC in
/-- The completion and its actual finite quotient projections are a
limiting cone in topological groups. -/
theorem completion_isGroupLimit :
    (openNormalSubgroupInClassSystem C G).IsGroupLimit
      (fun i ↦ quotientProjection hC (OrderDual.ofDual i)) :=
  quotientCone_isGroupLimit hC (proCCompletion C hC G).property
    (ι := proCCompletionMap C hC G) (denseRange_canonicalHom hC G)
    (quotientProjection hC) (quotientProjection_apply hC)

end ProCGroups.Completion
