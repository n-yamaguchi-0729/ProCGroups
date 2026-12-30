/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.MaximalSubgroups
public import Nyll.ProCGroups.Profinite.FrattiniGeneration
public import Nyll.ProCGroups.FiniteGeneration.CharacteristicChainsAndIndices

/-!
# Finite generation and openness of the Frattini subgroup

The implication from openness to finite generation holds without any
prime restriction. For the converse, a uniform bound on the indices of
maximal open subgroups is enough.
-/

@[expose] public section

open ClassFieldTower.ProP

namespace ProCGroups.Frattini

open FiniteGeneration ProC

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- A finitely generated profinite group with bounded maximal indices
has open Frattini subgroup. -/
theorem isOpen_of_bounded_maximal_index (hg : TopologicallyFinitelyGenerated G) (n : ℕ)
    (h : ∀ M : Subgroup G, IsOpen (M : Set G) → IsCoatom M → M.index ≤ n) :
    IsOpen (profiniteFrattini G : Set G) := by
  apply Subgroup.isOpen_mono (H₁ := CharacteristicIndexIntersection G n)
  · intro x hx
    apply mem_iff_forall_maximal_open.mpr
    intro M ho hm
    exact Subgroup.mem_sInf.mp hx M ⟨ho, M.quotient_finite_of_isOpen ho, h M ho hm⟩
  · exact characteristicIndexIntersection_isOpen_of_hasFiniteOpenSubgroupsOfIndex
      (hasFiniteOpenSubgroupsOfIndex_of_topologicallyFinitelyGenerated hg) n

variable [TotallyDisconnectedSpace G]

/-- The Frattini quotient detects finite topological generation. -/
theorem finitelyGenerated_iff_quotient :
    TopologicallyFinitelyGenerated G ↔
      TopologicallyFinitelyGenerated (G ⧸ profiniteFrattini G) := by
  rw [topologicallyFinitelyGenerated_iff_exists_topologicallyGeneratedByAtMost,
    topologicallyFinitelyGenerated_iff_exists_topologicallyGeneratedByAtMost]
  exact exists_congr generatedByAtMost_iff_frattini_quotient

/-- A profinite group whose Frattini subgroup is open is finitely generated. -/
theorem finitelyGenerated_of_isOpen (ho : IsOpen (profiniteFrattini G : Set G)) :
    TopologicallyFinitelyGenerated G := by
  have := (profiniteFrattini G).quotient_finite_of_isOpen ho
  have := QuotientGroup.discreteTopology ho
  exact finitelyGenerated_iff_quotient.mpr topologicallyFinitelyGenerated_of_finite

/-- **Ribes–Zalesskii, Proposition 2.8.10.** A pro-`p` group is finitely
generated precisely when its Frattini subgroup is open. -/
theorem finitelyGenerated_iff_isOpen_of_pro_p {p : ℕ} [Fact p.Prime]
    (hG : HasPGroupOpenNormalBasis p G) :
    TopologicallyFinitelyGenerated G ↔ IsOpen (profiniteFrattini G : Set G) := by
  refine ⟨fun hg ↦ isOpen_of_bounded_maximal_index hg p ?_, finitelyGenerated_of_isOpen⟩
  exact fun _ ho hm ↦ (normal_index_of_open_isCoatom hG ho hm).2.le

end ProCGroups.Frattini
