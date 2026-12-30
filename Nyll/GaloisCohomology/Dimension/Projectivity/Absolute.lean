/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Projectivity.SigmaCovers
public import Nyll.GaloisCohomology.Dimension.ClosedSubgroup
public import Nyll.ProCGroups.Order.PrimeSupport

/-!
# Absolute projectivity of profinite groups

Taking every prime in the kernel criterion characterizes projectivity.
A closed subgroup inherits the resulting cohomological bound.
-/

@[expose] public section

namespace ContinuousCohomology

open ProCGroups ProCGroups.ProC ProCGroups.Categorical
open FreeProC.Characterization FreeProC.Characterization.EpimorphismClass FiniteGroupClass

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- **Ribes–Zalesskii, Proposition 7.5.4 for all primes.**
A profinite group has cohomological dimension at most one precisely
when all its embedding problems have weak solutions. -/
theorem dimension_le_one_iff_projective :
    dimension G ≤ 1 ↔ HasWeakLiftingProperty G (proC allFinite) := by
  constructor
  · intro hd E _ _ _ _ _ _ B _ _ _ _ _ _ α hα he
    have hs : ∀ p ∈ (Set.univ : Set ℕ), p.Prime → pDimension G p ≤ 1 :=
      fun p _ hp ↦ (le_iSup (fun q : Nat.Primes ↦ pDimension G q.val) ⟨p, hp⟩).trans hd
    have : CompactSpace α.toMonoidHom.ker :=
      (ContinuousMonoidHom.isClosed_ker α).isClosedEmbedding_subtypeVal.compactSpace
    exact proSigma_lifting_of_pDimension_le_one hs α hα
      ⟨he, hasSigmaBasis_iff_primeSupport_subset.mpr (Set.subset_univ _)⟩
  intro h
  refine iSup_le fun p : Nat.Primes ↦ ?_
  have : Fact p.val.Prime := ⟨p.property⟩
  apply pDimension_le_one_iff_pro_p_lifting.mpr
  intro E _ _ _ _ _ _ B _ _ _ _ _ _ α hα he
  exact h α hα he.1

/-- In dimension at most one even a continuous homomorphism with
proper image lifts along every profinite epimorphism. -/
theorem exists_lift_of_dimension_le_one (hd : dimension G ≤ 1)
    {E B : Type u} [Group E] [Group B] [TopologicalSpace E] [TopologicalSpace B]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] [T2Space B]
    (α : E →ₜ* B) (hα : Function.Surjective α) (φ : G →ₜ* B) :
    ∃ ψ : G →ₜ* E, α.comp ψ = φ := by
  have hs : SplitsProKernelExtensions G allFinite := by
    apply weakLifting_iff_splits_proKernel.mp
    intro D _ _ _ _ _ _ Q _ _ _ _ _ _ β hβ he
    exact dimension_le_one_iff_projective.mp hd β hβ he.1
  have : CompactSpace α.toMonoidHom.ker :=
    (ContinuousMonoidHom.isClosed_ker α).isClosedEmbedding_subtypeVal.compactSpace
  exact hs.exists_lift α hα hasOpenNormalBasisInClass_allFinite φ

/-- Every closed subgroup of an absolutely projective profinite group
is absolutely projective. -/
theorem projective_closedSubgroup (h : HasWeakLiftingProperty G (proC allFinite))
    (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    HasWeakLiftingProperty H (proC allFinite) := by
  have : CompactSpace H := hH.isClosedEmbedding_subtypeVal.compactSpace
  rw [← dimension_le_one_iff_projective] at h ⊢
  exact (dimension_closedSubgroup_le H hH).trans h

end ContinuousCohomology
