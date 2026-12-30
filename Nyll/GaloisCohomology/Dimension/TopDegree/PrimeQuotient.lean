/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.TopDegree.PrimeDual
public import Nyll.GaloisCohomology.Dimension.ProPCriterion
public import Nyll.ProCGroups.ProC.InverseLimits.Predicates

/-!
# Trivial quotient of a nonzero finite primary module

Use the actual integral topological representation of the prime
field with trivial action. Continuity of the action on the given
finite module ensures its action image is a p-group.
-/

@[expose] public section

namespace ContinuousCohomology

open CategoryTheory TopRep ContRepresentation AddCommGroup
open ProCGroups ProCGroups.ProC ClassFieldTower.Cohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {p : ℕ} [Fact p.Prime]

omit [IsTopologicalGroup G] in
/-- A nonzero finite p-primary coefficient module for a pro-p group has
a continuous equivariant quotient of order p with trivial action. -/
theorem exists_surjective_trivial_prime_quotient (hG : HasPGroupOpenNormalBasis p G)
    (A : TopRep.{u} ℤ G) [Finite A] [Nontrivial A] [DiscreteTopology A]
    (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2)) (ht : primaryComponent A p = ⊤) :
    ∃ f : A ⟶ trivialIntegralZModPLifted p G, Function.Surjective f := by
  let : Module ℤ A := A.hV2
  obtain ⟨φ, hφ, hfix⟩ :=
    exists_invariant_primeFunctional A.ρ.toRepresentation (isPGroup_action_range hG A hA) ht
  let e : ULift.{u} (ZMod p) ≃ₗ[ℤ] ZMod p := ULift.moduleEquiv
  let L := e.symm.toLinearMap.comp φ
  let f : A.ρ →ⁱL (trivialIntegralZModPLifted p G).ρ :=
    { toLinearMap := L
      cont := continuous_of_discreteTopology
      isIntertwining' := fun g ↦ by
        apply ContinuousLinearMap.ext
        intro x
        exact congrArg e.symm (hfix g x) }
  exact ⟨ConcreteCategory.ofHom (C := TopRep ℤ G) f, e.symm.surjective.comp hφ⟩

end ContinuousCohomology
