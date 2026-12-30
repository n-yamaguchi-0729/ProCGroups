/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Extension.CentralAction
public import Nyll.GaloisCohomology.Dimension.Extension.CoinducedAcyclic
public import Nyll.GaloisCohomology.Dimension.Extension.ConnectingBijection

/-!
# Shifting top cohomology down in degree

The coinduced quotient preserves the two alternatives in the
additivity argument of Ribes–Zalesskii, Theorem 7.4.2(b).
Surjectivity of the connecting map gives nonvanishing. Its
injectivity transfers finiteness and detects a trivial action.
-/

@[expose] public section

noncomputable section
universe u
open TopRep

namespace ContinuousCohomology

attribute [local instance] TopRep.integralModuleOfRepresentation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

omit [T2Space G] [TotallyDisconnectedSpace G] in
private theorem shift_central_action (K : Subgroup G) (hc : K ≤ Subgroup.center G)
    [LocallyCompactSpace K] (A : TopRep.{u} ℤ G) [DiscreteTopology A]
    (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2)) (j : ℕ)
    (hi : ∀ x y : continuousCohomology j (res K.subtype (coinducedQuotient ℤ G A)),
      discreteCoefficientConnecting (restrictedCoinducedSequence K A)
        (restrictedCoinducedSequence_shortExact K A hA) j x =
      discreteCoefficientConnecting (restrictedCoinducedSequence K A)
        (restrictedCoinducedSequence_shortExact K A hA) j y → x = y)
    (h : CentralActionTrivial K hc A (j + 1)) :
    CentralActionTrivial K hc (coinducedQuotient ℤ G A) j := by
  intro g x
  apply hi
  have hn := centralAction_connecting K hc A hA g j x
  exact hn.symm.trans (h g _)

/-- A nonzero cohomology group, either finite or with trivial ambient
action on a central subgroup, gives a group with the same properties
one degree lower after passing to the coinduced quotient. -/
theorem shift_top_conditions (K : Subgroup G) (hK : IsClosed (K : Set G))
    (A : TopRep.{u} ℤ G) [DiscreteTopology A]
    (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2)) (i : ℕ)
    (ht : Nontrivial (continuousCohomology (i + 2) (res K.subtype A)))
    (hf : Finite (continuousCohomology (i + 2) (res K.subtype A)) ∨
      ∃ hc : K ≤ Subgroup.center G, CentralActionTrivial K hc A (i + 2)) :
    Nontrivial (continuousCohomology (i + 1) (res K.subtype (coinducedQuotient ℤ G A))) ∧
      (Finite (continuousCohomology (i + 1) (res K.subtype (coinducedQuotient ℤ G A))) ∨
        ∃ hc : K ≤ Subgroup.center G,
          CentralActionTrivial K hc (coinducedQuotient ℤ G A) (i + 1)) := by
  have : CompactSpace K := hK.isClosedEmbedding_subtypeVal.compactSpace
  have hi := injective_connecting_of_vanishing (restrictedCoinducedSequence K A)
    (restrictedCoinducedSequence_shortExact K A hA) (i + 1) (res_coinduced_eq_zero K hK A i)
  have hs := surjective_connecting_of_vanishing (restrictedCoinducedSequence K A)
    (restrictedCoinducedSequence_shortExact K A hA) (i + 1)
    (res_coinduced_eq_zero K hK A (i + 1))
  refine ⟨@Function.Surjective.nontrivial _ _ ht _ hs, ?_⟩
  rcases hf with h | ⟨hc, h⟩
  · exact Or.inl (@Finite.of_injective _ _ h _ hi)
  · refine Or.inr ⟨hc, shift_central_action K hc A hA (i + 1) ?_ h⟩
    intro x y he
    exact @hi x y he

end ContinuousCohomology
