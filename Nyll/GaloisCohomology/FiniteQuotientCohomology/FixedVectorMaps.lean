/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.FiniteQuotientCohomology.QuotientInvariants
public import Nyll.ProCGroups.Categorical.QuotientPullbackEquivalences

/-!
# Fixed vectors under refinement and coefficient maps

Refining a quotient includes its fixed vectors into the larger space
of fixed vectors. This construction is natural for equivariant
continuous maps of the original representations.
-/

@[expose] public section

open CategoryTheory ContRepresentation
open ProCGroups.ContinuousMonoidHom (quotientMk)

noncomputable section

namespace TopRep

universe u

attribute [local instance] TopRep.integralModuleOfRepresentation

variable {G : Type u} [Group G] [TopologicalSpace G]
variable (A : TopRep.{u} ℤ G)

open ProCGroups.Categorical (quotientMapOfLECont)

variable {M N : Subgroup G} [M.Normal] [N.Normal]

omit [TopologicalSpace G] [M.Normal] [N.Normal] in
/-- Invariance under a subgroup implies invariance under a smaller subgroup. -/
theorem subgroupFixed_antitone (h : M ≤ N) : subgroupFixed A N ≤ subgroupFixed A M :=
  fun _ ha m ↦ ha ⟨m.val, h m.property⟩

/-- The inclusion of fixed vectors is compatible with the quotient projection. -/
def quotientInvariantsTransition (h : M ≤ N) :
    res (quotientMapOfLECont M N h).toMonoidHom (quotientInvariants A N) ⟶
      quotientInvariants A M := by
  let X := res (quotientMapOfLECont M N h).toMonoidHom (quotientInvariants A N)
  let t : ContIntertwiningMap X.ρ (quotientInvariants A M).ρ :=
    { toContinuousLinearMap := Submodule.inclusionL (subgroupFixed_antitone A h)
      isIntertwining' := fun g ↦ by
        induction g using QuotientGroup.induction_on with
        | _ g =>
          apply ContinuousLinearMap.ext
          intro a
          exact Subtype.ext rfl }
  exact ConcreteCategory.ofHom (C := TopRep ℤ (G ⧸ M)) t

/-- Refinement preserves the underlying vector. -/
theorem quotientInvariantsTransition_val (h : M ≤ N) (a : quotientInvariants A N) :
    (quotientInvariantsTransition A h a).val = a.val := rfl

variable {A} {B : TopRep.{u} ℤ G}

/-- An equivariant coefficient map descends to the quotient representations. -/
def quotientInvariantsMap (N : Subgroup G) [N.Normal] (f : A ⟶ B) :
    quotientInvariants A N ⟶ quotientInvariants B N := by
  have h : ∀ a ∈ subgroupFixed A N, f.hom a ∈ subgroupFixed B N := by
    intro a ha n
    change B.ρ n.val (f.hom a) = f.hom a
    rw [← f.hom.isIntertwining]
    exact congrArg f.hom (ha n)
  let t : ContIntertwiningMap (quotientInvariants A N).ρ (quotientInvariants B N).ρ :=
    { toContinuousLinearMap := f.hom.toContinuousLinearMap.restrict h
      isIntertwining' := fun g ↦ by
        induction g using QuotientGroup.induction_on with
        | _ g =>
          apply ContinuousLinearMap.ext
          intro a
          exact Subtype.ext (f.hom.isIntertwining g a.val) }
  exact ConcreteCategory.ofHom (C := TopRep ℤ (G ⧸ N)) t

/-- Naturality of the inclusion used for inflation. -/
theorem quotientInvariantsInclusion_natural (f : A ⟶ B) :
    (resFunctor (quotientMk N).toMonoidHom).map (quotientInvariantsMap N f) ≫
      quotientInvariantsInclusion B N = quotientInvariantsInclusion A N ≫ f := by
  apply ConcreteCategory.hom_ext
  intro x
  rfl

end TopRep
