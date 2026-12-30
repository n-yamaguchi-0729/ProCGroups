/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Multiplicity.DisjointLetters
public import Nyll.ProCGroups.FreeProC.RankCriteria.InfiniteBasis
public import Nyll.ProCGroups.FreeProC.Lifting.ProblemCriteria

/-!
# Distinct proper solutions by varying free letters

The finite embedding problem is a special case. The argument gives
the lower bound for any nontrivial cover with small-enough kernel
and base.
-/

@[expose] public section

namespace ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X F ι)

open Characterization LocalWeight
open scoped Cardinal

include hι

/-- If the base is small and the kernel has a convergent generating
family indexed by the basis, a nontrivial problem has at least as
many distinct proper solutions as the rank. -/
theorem many_proper_solutions_of_kernel_rank [Infinite X]
    (P : TopologicalEmbeddingProblem F) (hp : P.InClass (.proC C)) (hn : P.IsNontrivial)
    (hb : localWeight P.B < #X)
    (hk : convergentGeneratorRank P.α.toMonoidHom.ker ≤ some (#X)) :
    P.HasAtLeastProperSolutions (#X) := by
  obtain ⟨_, _, _, _, he⟩ := hp
  have : CompactSpace P.α.toMonoidHom.ker :=
    (ContinuousMonoidHom.isClosed_ker P.α).isClosedEmbedding_subtypeVal.compactSpace
  have : Nontrivial P.α.toMonoidHom.ker :=
    P.α.toMonoidHom.ker.nontrivial_iff_ne_bot.mpr fun h ↦
      hn ((MonoidHom.ker_eq_bot_iff P.α.toMonoidHom).mp h)
  obtain ⟨a⟩ := (convergentGeneratorRank_le_iff_family X).mp hk
  obtain ⟨y, hy⟩ := a.exists_ne_one
  obtain ⟨e, ho, hd⟩ :=
    (hι.convergesToOneAlongOpenSubgroups.comp P.φ).exists_disjoint_embeddings hb
  have lift (i) : ∃ ψ : P.ProperSolution, ψ.val (ι (e i y)) = (a y).val ∧
      ∀ x, P.φ (ι x) = 1 → x ∉ Set.range (e i) → ψ.val (ι x) = 1 := by
    obtain ⟨ψ, hs, hp, hx, hz⟩ := hι.exists_proper_lift_on_letters he.1 P.α P.surjective_α
      P.φ P.surjective_φ a (e i) (ho i)
    exact ⟨⟨ψ, hs, hp⟩, hx y, hz⟩
  choose ψ hψ hz using lift
  refine ⟨X, rfl, ψ, ?_⟩
  intro i j hij
  by_contra hne
  have hu := hz j (e i y) (ho i y) (fun h ↦ hne (hd i j y h))
  rw [← hij, hψ] at hu
  exact hy (Subtype.ext hu)

/-- The usual local weight bounds imply the kernel rank bound. -/
theorem many_proper_solutions [Infinite X] (P : TopologicalEmbeddingProblem F)
    (hp : P.InClass (.proC C)) (hn : P.IsNontrivial)
    (hb : localWeight P.B < #X) (ha : localWeight P.A ≤ #X) :
    P.HasAtLeastProperSolutions (#X) := by
  apply hι.many_proper_solutions_of_kernel_rank P hp hn hb
  obtain ⟨_, _, _, _, _⟩ := hp
  have : CompactSpace P.α.toMonoidHom.ker :=
    (ContinuousMonoidHom.isClosed_ker P.α).isClosedEmbedding_subtypeVal.compactSpace
  exact convergentGeneratorRank_le_of_localWeight_le (Cardinal.aleph0_le_mk X)
    ((localWeight_subgroup_le _).trans ha)

end ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet
