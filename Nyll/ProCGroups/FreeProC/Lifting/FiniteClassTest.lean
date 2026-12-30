/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Lifting.FiniteTest
public import Nyll.ProCGroups.FreeProC.PerfectKernel.DiscreteQuotients

/-!
# The finite pro-class test at countable local weight
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

open scoped Cardinal

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {C : FiniteGroupClass.{u}}

/-- A finite `C`-embedding problem is a profinite problem between
pro-`C` groups, with finite covering group. -/
theorem IsFiniteCEmbeddingProblem.inClass {P : TopologicalEmbeddingProblem G}
    (h : IsFiniteCEmbeddingProblem C P) : P.InClass (.proC C) := by
  obtain ⟨_, _, ha, _, _, hb⟩ := h
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    HasOpenNormalBasisInClass.of_finite_discrete_mem ha,
    HasOpenNormalBasisInClass.of_finite_discrete_mem hb⟩

/-- For a formation, finiteness of the covering group is the only
extra requirement on an embedding problem of pro-`C` groups. -/
theorem isFiniteCEmbeddingProblem_iff (hC : C.Formation) (P : TopologicalEmbeddingProblem G) :
    IsFiniteCEmbeddingProblem C P ↔ P.InClass (.proC C) ∧ Finite P.A := by
  refine ⟨fun h ↦ ⟨h.inClass, h.1⟩, ?_⟩
  rintro ⟨⟨_, _, _, _, hm⟩, hf⟩
  have hb := Finite.of_surjective P.α P.surjective_α
  have hda : DiscreteTopology P.A := Finite.instDiscreteTopology
  have hdb : DiscreteTopology P.B := Finite.instDiscreteTopology
  exact ⟨hf, hda, (hasOpenNormalBasisInClass_iff_mem_of_discrete hC).mp hm.1,
    hb, hdb, (hasOpenNormalBasisInClass_iff_mem_of_discrete hC).mp hm.2⟩

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- Strong lifting over pro-`C` groups tested on finite `C`-embedding
problems in the countable local weight case. -/
theorem hasStrongLiftingProperty_proC_iff_finite (hC : C.Formation) (hw : localWeight G = ℵ₀) :
    HasStrongLiftingProperty G (.proC C) ↔
      ∀ P : TopologicalEmbeddingProblem G, IsFiniteCEmbeddingProblem C P →
        Nonempty P.ProperSolution := by
  rw [hasStrongLiftingProperty_iff_finite (EpimorphismClass.admissible_proC hC) hw]
  exact ⟨fun h P hp ↦ h P hp.inClass hp.1,
    fun h P he hf ↦ h P ((isFiniteCEmbeddingProblem_iff hC P).mpr ⟨he, hf⟩)⟩

end ProCGroups.FreeProC.Characterization
