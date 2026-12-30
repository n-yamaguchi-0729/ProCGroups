/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Projectivity.Absolute
public import Nyll.ProCGroups.FreeProC.WeakLifting.ProperSolutions

/-!
# Frattini covers of groups of cohomological dimension at most one

A section is a weak solution of a Frattini embedding problem, hence
surjective. This makes the covering homomorphism injective as well.
-/

@[expose] public section

namespace ContinuousCohomology

open ProCGroups ProCGroups.ProC ProCGroups.Categorical
open FreeProC.Characterization FreeProC.Characterization.EpimorphismClass FiniteGroupClass

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

open ClassFieldTower.ProP

/-- A profinite Frattini cover of a group of cohomological dimension
at most one is an isomorphism. This is the rigidity argument of
Ribes–Zalesskii, Proposition 7.6.9. -/
theorem bijective_of_frattini_cover (hd : dimension G ≤ 1)
    {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (α : E →ₜ* G) (hα : Function.Surjective α)
    (hk : α.toMonoidHom.ker ≤ profiniteFrattini E) : Function.Bijective α := by
  obtain ⟨s, hs⟩ := exists_lift_of_dimension_le_one hd α hα (ContinuousMonoidHom.id G)
  have hl : Function.LeftInverse α s := fun g ↦ DFunLike.congr_fun hs g
  have hsurj : Function.Surjective s :=
    surjective_of_frattini_lift hα hk s (by rw [hs]; exact Function.surjective_id)
  refine ⟨?_, hα⟩
  intro x y he
  obtain ⟨a, rfl⟩ := hsurj x
  obtain ⟨b, rfl⟩ := hsurj y
  exact congrArg s ((hl a).symm.trans (he.trans (hl b)))

end ContinuousCohomology
