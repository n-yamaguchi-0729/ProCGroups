/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Multiplicity.FiniteSolutionCount

/-!
# A finite cover with a unique proper solution
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

open Generation FiniteGeneration
open scoped Cardinal

variable {C : FiniteGroupClass.{u}} {κ : Cardinal.{u}}
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- The condition in Ribes–Zalesskii, Proposition 3.5.11 must
exclude covers with trivial kernel. Every nontrivial pro-`C`
group admits a finite problem whose covering group is nontrivial
but whose covering map is the identity, forcing a unique lift. -/
theorem exists_nontrivial_finite_cover_unique [Nontrivial G] (hC : C.Formation)
    (hG : HasOpenNormalBasisInClass C G) :
    ∃ P : TopologicalEmbeddingProblem G,
      IsFiniteCEmbeddingProblem C P ∧ Nontrivial P.A ∧ #P.ProperSolution = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  obtain ⟨U, hu⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isClosed_singleton (x := x)).isOpen_compl (Ne.symm hx)
  let Q := G ⧸ (U : Subgroup G)
  let q : G →ₜ* Q := ContinuousMonoidHom.quotientMk (U : Subgroup G)
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hn : Nontrivial Q := ⟨q x, 1, fun he ↦ hu ((QuotientGroup.eq_one_iff x).mp he) rfl⟩
  have hc := hG.quotient_mem hC U
  let P : TopologicalEmbeddingProblem G :=
    ⟨TopGrp.of Q, TopGrp.of Q, ContinuousMonoidHom.id Q, Function.surjective_id, q, hq⟩
  refine ⟨P, ⟨inferInstanceAs (Finite Q), inferInstanceAs (DiscreteTopology Q), hc,
    inferInstanceAs (Finite Q), inferInstanceAs (DiscreteTopology Q), hc⟩, hn, ?_⟩
  have : Subsingleton P.ProperSolution :=
    P.properSolution_subsingleton_of_injective Function.injective_id
  have : Nonempty P.ProperSolution := ⟨⟨q, hq, rfl⟩⟩
  exact Cardinal.mk_eq_one _

end ProCGroups.FreeProC.Characterization
