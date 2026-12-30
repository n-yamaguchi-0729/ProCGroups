/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Basic
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.Commutators.DerivedSeriesAndQuotients
public import Nyll.ProCGroups.Topologies.ContinuousOuterProfinite

/-! # Profinite topology on the outer group of a finite-rank metabelian quotient -/

public section

open ProCGroups.ContinuousAut ProCGroups.FiniteStepSolvableQuotients

namespace ProCGroups.FreeProC

/-- A finite free basis makes the continuous outer group of the metabelian quotient profinite. -/
theorem outer_profinite_freeProPMetabelian
    {P I : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    [Finite I] {p : ℕ} [Fact p.Prime] {μ : I → P}
    (hμ : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := FiniteGroupClass.pGroup p) I P μ) :
    CompactSpace (Outer (MaxSolvQuot P 2)) ∧ T2Space (Outer (MaxSolvQuot P 2)) ∧
      TotallyDisconnectedSpace (Outer (MaxSolvQuot P 2)) := by
  classical
  let : IsClosed (topDerivedTop P 2 : Set P) := inferInstance
  let : TotallyDisconnectedSpace (MaxSolvQuot P 2) :=
    totallyDisconnectedSpace_quotient_closedNormal (topDerivedTop P 2) inferInstance
  have hP : FiniteGeneration.TopologicallyFinitelyGenerated P :=
    ⟨(Set.finite_range μ).toFinset, by
      rw [Set.Finite.coe_toFinset]
      exact hμ.generates_range⟩
  exact outer_profinite_of_topologicallyFinitelyGenerated
    (FiniteGeneration.topologicallyFinitelyGenerated_of_continuousSurjective
      (continuousToMaxSolvQuot P 2) (continuousToMaxSolvQuot_surjective P 2) hP)

end ProCGroups.FreeProC
