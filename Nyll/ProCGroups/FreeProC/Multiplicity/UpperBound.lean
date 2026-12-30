/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Characterization.Quasifree
public import Nyll.ProCGroups.FreeProC.Lifting.FiniteClassTest

/-!
# Counting continuous homomorphisms and finite embedding solutions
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

section

variable (B : Type u) [TopologicalSpace B] [Finite B] [DiscreteTopology B]

/-- On an infinite profinite group the number of continuous maps to
a fixed finite discrete space is bounded by local weight. -/
theorem mk_continuousMap_le_localWeight [Infinite G] :
    Cardinal.mk (ContinuousMap G B) ≤ localWeight G := by
  have h := cardinal_continuousMap_to_finite_le_rho G B
  obtain ⟨he, hr⟩ := localWeight_eq_weight_and_weight_eq_rho_of_infinite_profiniteGroup G
  rwa [Cardinal.lift_id, ← hr, ← he] at h

variable [Group B]

/-- The same upper bound applies to continuous homomorphisms. -/
theorem mk_continuousMonoidHom_le_localWeight [Infinite G] :
    #(G →ₜ* B) ≤ localWeight G := by
  refine le_trans ?_ (mk_continuousMap_le_localWeight B)
  exact Cardinal.mk_le_of_injective (f := fun f : G →ₜ* B ↦ f.toContinuousMap)
    (fun _ _ h ↦ ContinuousMonoidHom.ext fun g ↦ DFunLike.congr_fun h g)

/-- A strictly smaller local weight than an infinite cardinal gives
strictly fewer continuous homomorphisms to a fixed finite group. -/
theorem mk_continuousMonoidHom_lt (hκ : ℵ₀ ≤ κ) (hw : localWeight G < κ) :
    #(G →ₜ* B) < κ := by
  rcases finite_or_infinite G with h | h
  · have : Finite (G →ₜ* B) := Finite.of_injective (fun f : G →ₜ* B ↦ (f : G → B))
      DFunLike.coe_injective
    exact (Cardinal.mk_lt_aleph0_iff.mpr inferInstance).trans_le hκ
  · exact (mk_continuousMonoidHom_le_localWeight B).trans_lt hw

end

namespace TopologicalEmbeddingProblem

/-- Every finite embedding problem for an infinite profinite group
has at most as many proper solutions as the local weight of the group. -/
theorem mk_properSolution_le [Infinite G] (P : TopologicalEmbeddingProblem G)
    [Finite P.A] [DiscreteTopology P.A] : #P.ProperSolution ≤ localWeight G :=
  (Cardinal.mk_le_of_injective (f := fun ψ : P.ProperSolution ↦ ψ.val)
    Subtype.val_injective).trans (mk_continuousMonoidHom_le_localWeight P.A)

end TopologicalEmbeddingProblem

end ProCGroups.FreeProC.Characterization
