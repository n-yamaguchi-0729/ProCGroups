/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Characterization.EmbeddingProblems
public import Nyll.ProCGroups.FreeProC.Lifting.Properties

/-!
# Lifting properties on bundled embedding problems
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : EpimorphismClass.{u}}

namespace TopologicalEmbeddingProblem

/-- Weak solutions of a topological embedding problem. -/
def WeakSolution (P : TopologicalEmbeddingProblem G) : Type u :=
  { ψ : G →ₜ* P.A // P.α.comp ψ = P.φ }

/-- The two target groups are profinite and the covering map belongs
to the specified class. -/
structure InClass (P : TopologicalEmbeddingProblem G) (E : EpimorphismClass.{u}) : Prop where
  /-- Compactness of the covering group. -/
  compactA : CompactSpace P.A
  /-- Total disconnectedness of the covering group. -/
  disconnectedA : TotallyDisconnectedSpace P.A
  /-- Compactness of the base group. -/
  compactB : CompactSpace P.B
  /-- Total disconnectedness of the base group. -/
  disconnectedB : TotallyDisconnectedSpace P.B
  /-- The covering epimorphism belongs to the class. -/
  mem : E.Mem P.α

/-- The two local weight bounds in the strong lifting test. -/
def WeightBounds (P : TopologicalEmbeddingProblem G) : Prop :=
  localWeight P.B < localWeight G ∧ localWeight P.A ≤ localWeight G

/-- Forgetting surjectivity gives a weak solution. -/
def ProperSolution.toWeakSolution {P : TopologicalEmbeddingProblem G}
    (ψ : P.ProperSolution) : P.WeakSolution :=
  ⟨ψ.val, ψ.property.2⟩

end TopologicalEmbeddingProblem

/-- The weak lifting property in terms of bundled problems. -/
theorem hasWeakLiftingProperty_iff :
    HasWeakLiftingProperty G E ↔
      ∀ P : TopologicalEmbeddingProblem G, P.InClass E → Nonempty P.WeakSolution := by
  constructor
  · rintro h P ⟨_, _, _, _, hm⟩
    obtain ⟨ψ, hp⟩ := h P.α P.surjective_α hm P.φ P.surjective_φ
    exact ⟨⟨ψ, hp⟩⟩
  · intro h A _ _ _ _ _ _ B _ _ _ _ _ _ α hα he φ hφ
    let P : TopologicalEmbeddingProblem G := ⟨TopGrp.of A, TopGrp.of B, α, hα, φ, hφ⟩
    obtain ⟨ψ⟩ := h P ⟨inferInstance, inferInstance, inferInstance, inferInstance, he⟩
    exact ⟨ψ.val, ψ.property⟩

/-- The strong lifting property in terms of bundled problems. -/
theorem hasStrongLiftingProperty_iff :
    HasStrongLiftingProperty G E ↔
      ∀ P : TopologicalEmbeddingProblem G, P.InClass E → P.WeightBounds →
        Nonempty P.ProperSolution := by
  constructor
  · rintro h P ⟨_, _, _, _, hm⟩ hw
    obtain ⟨ψ, hs, hp⟩ := h P.α P.surjective_α hm hw.1 hw.2 P.φ P.surjective_φ
    exact ⟨⟨ψ, hs, hp⟩⟩
  · intro h A _ _ _ _ _ _ B _ _ _ _ _ _ α hα he hb ha φ hφ
    let P : TopologicalEmbeddingProblem G := ⟨TopGrp.of A, TopGrp.of B, α, hα, φ, hφ⟩
    obtain ⟨ψ⟩ := h P ⟨inferInstance, inferInstance, inferInstance, inferInstance, he⟩ ⟨hb, ha⟩
    exact ⟨ψ.val, ψ.property⟩

end ProCGroups.FreeProC.Characterization
