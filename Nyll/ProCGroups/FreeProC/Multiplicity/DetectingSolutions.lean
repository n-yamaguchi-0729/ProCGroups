/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Multiplicity.FiniteSolutionCount
public import Nyll.ProCGroups.FreeProC.Multiplicity.KernelDetection

/-!
# Applying the solution count to a finite projected problem
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

open Generation FiniteGeneration
open scoped Cardinal

variable {C : FiniteGroupClass.{u}} {κ : Cardinal.{u}}
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]

/-- A sufficient number of finite proper solutions produces a solution
nontrivial on the kernel of the given map to the smaller-weight base. -/
theorem HasExactFiniteSolutionCount.exists_detecting_solution
    (h : HasExactFiniteSolutionCount C G κ) (hC : C.Formation) (hκ : ℵ₀ ≤ κ)
    (φ : G →ₜ* B) (hφ : Function.Surjective φ) (hb : localWeight B < κ)
    {D : Type u} [Group D] [TopologicalSpace D] [DiscreteTopology D] (hD : C D)
    {L : Subgroup D} [L.Normal] (hl : L ≠ ⊥) (γ : B →ₜ* D ⧸ L)
    (hγ : Function.Surjective γ) :
    ∃ β : G →ₜ* D, Function.Surjective β ∧
      (ContinuousMonoidHom.quotientMk L).comp β = γ.comp φ ∧
      ¬φ.toMonoidHom.ker ≤ β.toMonoidHom.ker := by
  have hf := C.finite hD
  let P : TopologicalEmbeddingProblem G :=
    ⟨TopGrp.of D, TopGrp.of (D ⧸ L), ContinuousMonoidHom.quotientMk L,
      QuotientGroup.mk'_surjective L, γ.comp φ, hγ.comp hφ⟩
  have hp : IsFiniteCEmbeddingProblem C P :=
    ⟨hf, inferInstance, hD, inferInstance, inferInstance, hC.quotientClosed L hD⟩
  have hn : P.IsNontrivial := by
    intro hi
    exact hl ((QuotientGroup.ker_mk' L).symm.trans
      ((MonoidHom.ker_eq_bot_iff (QuotientGroup.mk' L)).mpr hi))
  obtain ⟨ψ, hd⟩ := P.exists_solution_not_factoring hκ (h P hp hn).ge φ hφ hb
  exact ⟨ψ.val, ψ.property.1, ψ.property.2, hd⟩

end ProCGroups.FreeProC.Characterization
