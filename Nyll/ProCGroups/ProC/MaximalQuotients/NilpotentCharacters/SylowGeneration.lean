/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.MaximalQuotients.NilpotentCharacters.SylowDetection
public import Nyll.ProCGroups.FiniteGeneration.Basic

/-!
# Simultaneous generation of the Sylow factors

A subset of a pronilpotent group generates topologically exactly when
its projection onto each Sylow subgroup does. Tuples of a fixed length
can be chosen on the factors and assembled into a single tuple of that
length in the group.
-/

@[expose] public section

namespace ProCGroups.ProC

open Generation FiniteGeneration FiniteGroupClass

attribute [local instance] ProCGroups.primeFact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  (hG : HasOpenNormalBasisInClass nilpotent G)
  (P : Nat.Primes → Subgroup G) (hP : ∀ p, IsProfiniteSylow p.val (P p))

/-- Topological generation in a pronilpotent group is detected by
the canonical retractions onto its Sylow subgroups. -/
theorem topologicallyGenerates_iff_sylow_retractions (X : Set G) :
    TopologicallyGenerates X ↔ ∀ p, TopologicallyGenerates ((hP p).retraction hG '' X) := by
  constructor
  · intro h p
    exact topologicallyGenerates_image_of_continuousMonoidHom_surjective
      ((hP p).retraction hG) (fun y ↦ ⟨y.val, (hP p).retraction_self hG y⟩) h
  intro h
  let H := (Subgroup.closure X).topologicalClosure
  have hc : IsClosed (H : Set G) := Subgroup.isClosed_topologicalClosure _
  have : CompactSpace H := hc.isClosedEmbedding_subtypeVal.compactSpace
  apply eq_top_of_contains_sylows hc
  intro p hp
  let q : Nat.Primes := ⟨p, hp⟩
  have : Fact q.val.Prime := ⟨hp⟩
  refine ⟨P q, hP q, sylow_le_of_retraction_surjective hG (hP q) hc ?_⟩
  let f := ((hP q).retraction hG).comp (ContinuousMonoidHom.subtype H)
  apply continuousMonoidHom_surjective_of_topologicallyGenerates_subset_range f (h q)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨⟨x, (Subgroup.closure X).le_topologicalClosure (Subgroup.subset_closure hx)⟩, rfl⟩

include hG hP

/-- A pronilpotent group can be generated topologically by at most
`d` elements exactly when every Sylow factor can. -/
theorem topologicallyGeneratedByAtMost_iff_sylows (d : ℕ) :
    TopologicallyGeneratedByAtMost d G ↔ ∀ p, TopologicallyGeneratedByAtMost d (P p) := by
  classical
  constructor
  · intro h p
    exact h.of_surjective ((hP p).retraction hG)
      (fun y ↦ ⟨y.val, (hP p).retraction_self hG y⟩)
  intro h
  have tuples (p : Nat.Primes) : ∃ x : Fin d → P p, TopologicallyGenerates (Set.range x) :=
    exists_generatingTuple_of_topologicalRank_le_of_finite
      (topologicallyFinitelyGenerated_iff_exists_topologicallyGeneratedByAtMost.mpr ⟨d, h p⟩)
      (topologicalRank_le_of_topologicallyGeneratedByAtMost (h p))
  choose x hx using tuples
  choose y hy using fun i : Fin d ↦ exists_sylow_components hG P hP (fun p ↦ x p i)
  refine ⟨Finset.univ.image y, Finset.card_image_le.trans ?_, ?_⟩
  · rw [Finset.card_univ, Fintype.card_fin]
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  apply (topologicallyGenerates_iff_sylow_retractions hG P hP _).mpr
  intro p
  rw [← Set.range_comp, show (hP p).retraction hG ∘ y = x p from funext fun i ↦ hy i p]
  exact hx p

end ProCGroups.ProC
