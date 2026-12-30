/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Lifting.ProblemCriteria
public import Nyll.ProCGroups.FreeProC.Lifting.StrongReduction

/-!
# Finite embedding problems and countable local weight
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {E : EpimorphismClass.{u}}

open scoped Cardinal

/-- Strong lifting for an infinite profinite group gives proper
solutions of every finite embedding problem in the class. -/
theorem HasStrongLiftingProperty.finite_problem [Infinite G]
    (h : HasStrongLiftingProperty G E) (P : TopologicalEmbeddingProblem G)
    (he : P.InClass E) (hf : Finite P.A) : Nonempty P.ProperSolution := by
  have hb : Finite P.B := Finite.of_surjective P.α P.surjective_α
  apply hasStrongLiftingProperty_iff.mp h P he
  obtain ⟨_, _, _, _, _⟩ := he
  have h₁ := Cardinal.one_lt_aleph0.trans_le (aleph0_le_localWeight_of_infinite_profiniteGroup G)
  unfold TopologicalEmbeddingProblem.WeightBounds
  rw [localWeight_of_finite (G := P.A), localWeight_of_finite (G := P.B)]
  exact ⟨h₁, h₁.le⟩

/-- For an admissible class, at countably infinite local weight the
strong lifting property is equivalent to the finite test. -/
theorem hasStrongLiftingProperty_iff_finite (hE : E.Admissible) (hw : localWeight G = ℵ₀) :
    HasStrongLiftingProperty G E ↔
      ∀ P : TopologicalEmbeddingProblem G, P.InClass E → Finite P.A →
        Nonempty P.ProperSolution := by
  have : Infinite G := by
    refine ⟨fun hf ↦ ?_⟩
    rw [localWeight_of_finite (G := G)] at hw
    exact Cardinal.one_lt_aleph0.ne hw
  refine ⟨fun h ↦ h.finite_problem, fun h ↦ HasStrongLiftingProperty.of_chief hE ?_⟩
  intro A _ _ _ _ _ _ B _ _ _ _ _ _ α hα he hb _ φ hφ
  have hf : Finite B := by
    by_contra hinf
    have : Infinite B := ⟨hinf⟩
    rw [hw] at hb
    exact (aleph0_le_localWeight_of_infinite_profiniteGroup B).not_gt hb
  have ha := α.toMonoidHom.finite_iff_finite_ker_range.mpr ⟨he.1.2, inferInstance⟩
  let P : TopologicalEmbeddingProblem G := ⟨TopGrp.of A, TopGrp.of B, α, hα, φ, hφ⟩
  obtain ⟨ψ⟩ := h P ⟨inferInstance, inferInstance, inferInstance, inferInstance, he.1.1⟩ ha
  exact ⟨ψ.val, ψ.property⟩

end ProCGroups.FreeProC.Characterization
