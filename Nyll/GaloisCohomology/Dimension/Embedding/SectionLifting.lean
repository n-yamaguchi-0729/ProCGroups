/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Embedding.PullbackKernels
public import Nyll.ProCGroups.FreeProC.Lifting.Properties
public import Nyll.ProCGroups.ProC.InverseLimits.FiniteQuotients

/-!
# Splitting and weak lifting for a prescribed kernel class

Pullback reduces weak lifting to splitting extensions of the source.
This argument works for an arbitrary class of finite groups used to
test the kernel. It also removes the surjectivity requirement on the
map to be lifted.
-/

@[expose] public section

namespace ContinuousCohomology

open ProCGroups ProCGroups.ProC ProCGroups.Categorical
open FreeProC.Characterization FreeProC.Characterization.EpimorphismClass FiniteGroupClass

universe u

/-- Every profinite extension of G by a pro-C group splits continuously. -/
def SplitsProKernelExtensions (G : Type u) [Group G] [TopologicalSpace G]
    (C : FiniteGroupClass.{u}) : Prop :=
  ∀ {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (α : E →ₜ* G), Function.Surjective α → HasOpenNormalBasisInClass C α.toMonoidHom.ker →
    ∃ ψ : G →ₜ* E, α.comp ψ = ContinuousMonoidHom.id G

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {C : FiniteGroupClass.{u}}

/-- A section of the pullback supplies a weak lift through the original
map. Only Hausdorffness of the target is needed. -/
theorem SplitsProKernelExtensions.exists_lift (hs : SplitsProKernelExtensions G C)
    {E B : Type u} [Group E] [Group B] [TopologicalSpace E] [TopologicalSpace B]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] [T2Space B]
    (α : E →ₜ* B) (hα : Function.Surjective α)
    (hk : HasOpenNormalBasisInClass C α.toMonoidHom.ker) (φ : G →ₜ* B) :
    ∃ ψ : G →ₜ* E, α.comp ψ = φ := by
  apply (EmbeddingProblem.exists_lift_iff_pullback_splits α φ).mpr
  exact hs (TopologicalFiberProduct.fst φ α)
    (pullbackFstCont_surjective_of_right_surjective φ α hα)
    (hk.ofContinuousMulEquiv (EmbeddingProblem.pullbackKernelEquiv α φ))

/-- Weak solvability with pro-C kernel is equivalent to continuous
splitting of every extension by such a kernel. -/
theorem weakLifting_iff_splits_proKernel :
    HasWeakLiftingProperty G ((proC allFinite).withProKernel C) ↔
      SplitsProKernelExtensions G C := by
  constructor
  · intro h E _ _ _ _ _ _ α hα hk
    exact h α hα ⟨⟨hasOpenNormalBasisInClass_allFinite, hasOpenNormalBasisInClass_allFinite⟩, hk⟩
      (ContinuousMonoidHom.id G) Function.surjective_id
  intro h E _ _ _ _ _ _ B _ _ _ _ _ _ α hα he φ _
  exact h.exists_lift α hα he.2 φ

end ContinuousCohomology
