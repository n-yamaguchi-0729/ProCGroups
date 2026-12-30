/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.ProcyclicQuotients
public import Nyll.ProCGroups.Completion.ProfinitePowers

/-!
# The universal procyclic group

The completed integers project continuously onto every procyclic group
by sending the distinguished generator to any prescribed topological
generator. In particular all positive integers occur as quotient orders.
-/

@[expose] public section

namespace ProCGroups

open Completion Generation ProC Supernatural

/-- A finite discrete cyclic group is procyclic. -/
theorem ProC.HasCyclicOpenNormalBasis.of_isCyclic (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Finite G] [IsCyclic G] : HasCyclicOpenNormalBasis G := by
  let U : OpenNormalSubgroup G := ⟨⟨⊥, isOpen_discrete _⟩, inferInstanceAs
    (⊥ : Subgroup G).Normal⟩
  intro W _ hw
  refine ⟨U, Set.singleton_subset_iff.mpr hw, inferInstance, ?_⟩
  exact isCyclic_of_surjective (QuotientGroup.mk' (U : Subgroup G))
    (QuotientGroup.mk'_surjective _)

/-- The supernatural order of a finite cyclic residue group. -/
theorem supernaturalOrder_zmod (m : ℕ) [NeZero m] :
    supernaturalOrder (Multiplicative (ZMod m)) = ofNat m := by
  rw [supernaturalOrder_of_discrete]
  exact congrArg ofNat (Nat.card_zmod m)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- A topological generator gives a continuous epimorphism from the full
profinite integers, with the prescribed image of one. -/
theorem profinitePowerHom_surjective_of_generator {g : G}
    (hg : TopologicallyGenerates ({g} : Set G)) :
    Function.Surjective (profinitePowerHom g) :=
  continuousMonoidHom_surjective_of_topologicallyGenerates_subset_range (profinitePowerHom g) hg
    (Set.singleton_subset_iff.mpr ⟨Multiplicative.ofAdd 1, profinitePowerHom_one g⟩)

/-- Every procyclic profinite group is a continuous image of the full
profinite integers. -/
theorem ProC.HasCyclicOpenNormalBasis.exists_profiniteInteger_surjection
    (hG : HasCyclicOpenNormalBasis G) :
    ∃ f : Multiplicative ProfiniteInteger →ₜ* G, Function.Surjective f := by
  obtain ⟨g, hg⟩ := hG.exists_generator
  exact ⟨profinitePowerHom g, profinitePowerHom_surjective_of_generator hg⟩

/-- The order of the completed integers has infinite exponent at every prime. -/
theorem supernaturalOrder_profiniteInteger :
    supernaturalOrder (Multiplicative ProfiniteInteger) = ⊤ := by
  apply top_unique
  refine (iSup_ofNat_finiteDivisors ⊤).ge.trans (iSup_le fun m ↦ ?_)
  have : NeZero m.val := ⟨m.property.1⟩
  have hc := HasCyclicOpenNormalBasis.of_isCyclic (Multiplicative (ZMod m.val))
  obtain ⟨f, hf⟩ := hc.exists_profiniteInteger_surjection
  rw [← supernaturalOrder_zmod]
  exact supernaturalOrder_le_of_surjective f hf

end ProCGroups
