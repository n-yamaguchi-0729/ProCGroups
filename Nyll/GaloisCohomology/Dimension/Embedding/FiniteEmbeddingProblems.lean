/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Embedding.FiniteKernelDescent
public import Nyll.GaloisCohomology.Dimension.Embedding.ElementaryLifting
public import Nyll.ProCGroups.FreeProC.Lifting.Properties

/-!
# Cohomological dimension one via finite embedding problems

It suffices to test finite covering groups. An open normal subgroup
avoiding the finite elementary abelian kernel gives a quotient problem
whose weak solutions lift to sections of the original extension.
-/

@[expose] public section

open ProCGroups ProCGroups.ProC
open scoped IsMulCommutative

namespace ContinuousCohomology

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] {p : ℕ}

open EmbeddingProblem FreeProC.Characterization

/-- Weak solvability of finite embedding problems with elementary
abelian p-kernel. The prescribed map is surjective, its lift need not be. -/
def SolvesFiniteElementaryProblems (G : Type u) [Group G] [TopologicalSpace G] (p : ℕ) : Prop :=
  ∀ {E B : Type u} [Group E] [Group B] [TopologicalSpace E] [TopologicalSpace B]
    [Finite E] [Finite B] [DiscreteTopology E] [DiscreteTopology B]
    (α : E →ₜ* B), Function.Surjective α → IsFiniteElementaryAbelian p α.toMonoidHom.ker →
      HasWeakLifts G α

variable [T2Space G]

/-- A weak solution for every finite problem with finite elementary
abelian p-kernel suffices for splitting arbitrary profinite extensions
with such a kernel. -/
theorem SolvesFiniteElementaryProblems.splits (h : SolvesFiniteElementaryProblems G p) :
    SplitsElementaryExtensions G p := by
  intro E _ _ _ _ _ _ α hα hk
  have := hk.finite
  refine hasWeakLifts_of_finite_covers α hα ?_ (ContinuousMonoidHom.id G)
    Function.surjective_id
  intro D _ _ _ _ Q _ _ _ _ β hβ e
  exact h β hβ (hk.of_mulEquiv e)

variable [TotallyDisconnectedSpace G]

/-- **Ribes–Zalesskii, Theorem 7.5.1(a) ⇔ (b).** The bound cdₚ(G) ≤ 1
is equivalent to weak solvability of finite embedding problems with
elementary abelian p-kernel. -/
theorem pDimension_le_one_iff_finite_elementary_lifts (hp : p.Prime) :
    pDimension G p ≤ 1 ↔ SolvesFiniteElementaryProblems G p := by
  constructor
  · intro hd E B _ _ _ _ _ _ _ _ α hα hk φ _
    exact exists_lift_of_elementary_kernel hp hd α hα hk φ
  exact fun h ↦ (pDimension_le_one_iff_splits_elementary_extensions hp).mpr h.splits

end ContinuousCohomology
