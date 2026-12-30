/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.FiniteQuotientCohomology.FixedVectorMaps

/-!
# Iterated fixed vectors for a normal subgroup

The quotient action on subgroup invariants is jointly continuous.
A vector fixed at both stages is exactly a vector fixed by the full group.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory ContRepresentation

namespace TopRep

attribute [local instance] TopRep.integralModuleOfRepresentation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (K : Subgroup G) [K.Normal] {A B : TopRep.{u} ℤ G}

/-- Joint continuity descends through the quotient projection. -/
theorem quotientInvariants_action_continuous
    (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2)) :
    Continuous (fun t : (G ⧸ K) × quotientInvariants A K ↦
      (quotientInvariants A K).ρ t.1 t.2) := by
  have hq := (QuotientGroup.isOpenQuotientMap_mk (N := K)).prodMap
    (IsOpenQuotientMap.id (X := quotientInvariants A K))
  apply hq.continuous_comp_iff.mp
  exact (hA.comp (continuous_id.prodMap continuous_subtypeVal)).subtype_mk _

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Surjectivity on full invariants may be tested by first taking K-invariants
and then invariants under the quotient. -/
theorem surjective_invariants_quotientInvariants_iff (f : A ⟶ B) :
    Function.Surjective ((invariantsFunctor ℤ (G ⧸ K)).map (quotientInvariantsMap K f)) ↔
      Function.Surjective ((invariantsFunctor ℤ G).map f) := by
  have lift {V : TopRep.{u} ℤ G} (v : V.invariants) :
      ∃ w : (quotientInvariants V K).invariants, w.val.val = v.val := by
    refine ⟨⟨⟨v.val, fun k ↦ v.property k.val⟩, ?_⟩, rfl⟩
    intro g
    induction g using QuotientGroup.induction_on with
    | _ g => exact Subtype.ext (v.property g)
  have lower {V : TopRep.{u} ℤ G} (w : (quotientInvariants V K).invariants) :
      ∃ v : V.invariants, v.val = w.val.val :=
    ⟨⟨w.val.val, fun g ↦ congrArg Subtype.val (w.property (QuotientGroup.mk g))⟩, rfl⟩
  constructor
  · intro hs b
    obtain ⟨b', hb⟩ := lift b
    obtain ⟨a', rfl⟩ := hs b'
    obtain ⟨a, ha⟩ := lower a'
    exact ⟨a, Subtype.ext ((congrArg f.hom ha).trans hb)⟩
  · intro hs b
    obtain ⟨b', hb⟩ := lower b
    obtain ⟨a', rfl⟩ := hs b'
    obtain ⟨a, ha⟩ := lift a'
    exact ⟨a, Subtype.ext (Subtype.ext ((congrArg f.hom ha).trans hb))⟩

end TopRep
