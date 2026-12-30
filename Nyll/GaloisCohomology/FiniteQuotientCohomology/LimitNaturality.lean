/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.FiniteQuotientCohomology.CohomologyLimit
public import Nyll.GaloisCohomology.FiniteQuotientCohomology.InflationNaturality

/-!
# Naturality of the finite-quotient comparison

The comparison with continuous cohomology respects the direct
limit of the coefficient maps on every quotient's fixed submodule.
-/

@[expose] public section

noncomputable section

namespace ContinuousCohomology.FiniteQuotient

open ProCGroups.ContinuousMonoidHom (quotientMk)

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

open CategoryTheory ContRepresentation TopRep
open ProCGroups.Categorical (quotientMapOfLECont)

attribute [local instance] TopRep.integralModuleOfRepresentation

variable {A B : TopRep.{u} ℤ G}

variable (f : A ⟶ B) (n : ℕ)

/-- The commuting squares of coefficient changes form a morphism of direct systems. -/
theorem changeCoefficients_comp (i j : (OpenNormalSubgroup G)ᵒᵈ) (h : i ≤ j) :
    (changeCoefficients f n (OrderDual.ofDual j)).comp (refineMap A n i j h) =
      (refineMap B n i j h).comp (changeCoefficients f n (OrderDual.ofDual i)) :=
  AddMonoidHom.ext fun x ↦
    (transition_natural f n (U := OrderDual.ofDual i) (V := OrderDual.ofDual j) h x).symm

open Classical in
/-- The induced coefficient map between the abelian-group direct limits. -/
def directLimitMap :
    AddCommGroup.DirectLimit (family A n) (refineMap A n) →+
      AddCommGroup.DirectLimit (family B n) (refineMap B n) :=
  AddCommGroup.DirectLimit.map (fun i ↦ changeCoefficients f n (OrderDual.ofDual i))
    (changeCoefficients_comp f n)

open Classical in
/-- Naturality of the direct-limit equivalence in discrete coefficients. -/
theorem directLimitEquiv_natural [CompactSpace G] [TotallyDisconnectedSpace G]
    [DiscreteTopology A] [DiscreteTopology B]
    (x : AddCommGroup.DirectLimit (family A n) (refineMap A n)) :
    directLimitEquiv B n (directLimitMap f n x) =
      map.{0, u, u} (X := A) (ContinuousMonoidHom.id G) f n (directLimitEquiv A n x) := by
  induction x using AddCommGroup.DirectLimit.induction_on with
  | _ i x =>
    let U := OrderDual.ofDual i
    let y := changeCoefficients f n U x
    have he : directLimitMap f n
        (AddCommGroup.DirectLimit.of (family A n) (refineMap A n) i x) =
        AddCommGroup.DirectLimit.of (family B n) (refineMap B n) i y :=
      AddCommGroup.DirectLimit.map_apply_of (G := family A n) (G' := family B n)
        (f := refineMap A n) (f' := refineMap B n)
        (fun i ↦ changeCoefficients f n (OrderDual.ofDual i)) (changeCoefficients_comp f n) x
    exact (congrArg (directLimitEquiv B n) he).trans ((directLimitEquiv_of B n U y).trans
      ((inflation_natural f n U x).trans
        (congrArg (map.{0, u, u} (X := A) (ContinuousMonoidHom.id G) f n)
          (directLimitEquiv_of A n U x).symm)))

end ContinuousCohomology.FiniteQuotient
