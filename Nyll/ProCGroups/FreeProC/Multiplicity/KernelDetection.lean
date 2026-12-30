/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FiniteQuotientDescent
public import Nyll.ProCGroups.FreeProC.Multiplicity.UpperBound

/-!
# Finding a solution which detects an element of a prescribed kernel
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

open Generation FiniteGeneration
open scoped Cardinal

namespace TopologicalEmbeddingProblem

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (P : TopologicalEmbeddingProblem G) [Finite P.A] [DiscreteTopology P.A]
    {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]

omit [IsTopologicalGroup B] [CompactSpace B] [TotallyDisconnectedSpace B]
    [Finite P.A] [DiscreteTopology P.A] in
/-- If all solutions factor through a fixed epimorphism then the
number of solutions is bounded by the number of continuous
homomorphisms from the base. -/
theorem mk_properSolution_le_of_ker_le (φ : G →ₜ* B) (hφ : Function.Surjective φ)
    (h : ∀ ψ : P.ProperSolution, φ.toMonoidHom.ker ≤ ψ.val.toMonoidHom.ker) :
    #P.ProperSolution ≤ #(B →ₜ* P.A) := by
  have hf (ψ : P.ProperSolution) : ∃ f : B →ₜ* P.A, f.comp φ = ψ.val :=
    (Abelian.existsUnique_continuous_factor_of_ker_le φ hφ ψ.val (h ψ)).exists
  choose f he using hf
  refine Cardinal.mk_le_of_injective (f := f) fun ψ ψ' hψ ↦ Subtype.ext ?_
  rw [← he ψ, ← he ψ', hψ]

/-- For a finite target and a sufficiently large family of proper
solutions, some solution is nontrivial on the kernel of any given
epimorphism to a group of smaller weight. -/
theorem exists_solution_not_factoring {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hc : κ ≤ #P.ProperSolution) (φ : G →ₜ* B) (hφ : Function.Surjective φ)
    (hw : localWeight B < κ) :
    ∃ ψ : P.ProperSolution, ¬φ.toMonoidHom.ker ≤ ψ.val.toMonoidHom.ker := by
  by_contra he
  have h : ∀ ψ : P.ProperSolution, φ.toMonoidHom.ker ≤ ψ.val.toMonoidHom.ker :=
    fun ψ ↦ not_not.mp (fun hn ↦ he ⟨ψ, hn⟩)
  exact (mk_continuousMonoidHom_lt P.A hκ hw).not_ge
    (hc.trans (P.mk_properSolution_le_of_ker_le φ hφ h))

end TopologicalEmbeddingProblem

end ProCGroups.FreeProC.Characterization
