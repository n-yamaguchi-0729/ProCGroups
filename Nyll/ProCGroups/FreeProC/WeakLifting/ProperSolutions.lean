/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Lifting.ProblemCriteria
public import Nyll.ProCGroups.Profinite.FrattiniCover

/-!
# Weak and proper solutions of Frattini embedding problems
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

open ClassFieldTower.ProP

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]

section

variable {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    {B : Type u} [Group B] [TopologicalSpace B] {α : A →ₜ* B}

/-- A weak solution with Frattini kernel is automatically surjective. -/
theorem surjective_of_frattini_lift (hα : Function.Surjective α)
    (hk : α.toMonoidHom.ker ≤ profiniteFrattini A)
    (ψ : G →ₜ* A) (hs : Function.Surjective (α.comp ψ)) : Function.Surjective ψ := by
  apply (MonoidHom.range_eq_top (f := ψ.toMonoidHom)).mp
  apply (Frattini.ker_le_iff_minimal α.toMonoidHom hα).mp hk _
    (ContinuousMonoidHom.isClosed_range ψ)
  rw [← MonoidHom.range_comp]
  exact MonoidHom.range_eq_top.mpr hs

/-- Weak lifting along a Frattini cover suffices for proper lifting. -/
theorem HasWeakLifts.to_proper_of_frattini (h : HasWeakLifts G α)
    (hα : Function.Surjective α) (hk : α.toMonoidHom.ker ≤ profiniteFrattini A) :
    HasProperLifts G α := by
  intro φ hφ
  obtain ⟨ψ, he⟩ := h φ hφ
  exact ⟨ψ, surjective_of_frattini_lift hα hk ψ (he.symm ▸ hφ), he⟩

end

variable [IsTopologicalGroup G]

/-- For a Frattini cover, forgetting surjectivity gives an equivalence
between the two solution types. -/
def TopologicalEmbeddingProblem.properEquivWeak (P : TopologicalEmbeddingProblem G)
    [CompactSpace P.A] [TotallyDisconnectedSpace P.A]
    (hk : P.α.toMonoidHom.ker ≤ profiniteFrattini P.A) :
    P.ProperSolution ≃ P.WeakSolution where
  toFun := ProperSolution.toWeakSolution
  invFun ψ := ⟨ψ.val, surjective_of_frattini_lift P.surjective_α hk ψ.val
    (ψ.property.symm ▸ P.surjective_φ), ψ.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end ProCGroups.FreeProC.Characterization
