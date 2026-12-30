/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Embedding.DimensionOne
public import Nyll.GaloisCohomology.Dimension.Projectivity.SigmaChief

/-!
# Cohomological dimension one at a set of primes

Weak lifting for arbitrary pro-σ kernels reduces to abelian chief
kernels. Each such kernel is elementary abelian for one prime of σ.
-/

@[expose] public section

namespace ContinuousCohomology

open ProCGroups ProCGroups.ProC ProCGroups.Categorical
open FreeProC.Characterization FreeProC.Characterization.EpimorphismClass FiniteGroupClass

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

variable {σ : Set ℕ}

/-- Weak solutions for finite embedding problems whose kernel is a σ-group. -/
def SolvesFiniteSigmaProblems (G : Type u) [Group G] [TopologicalSpace G] (σ : Set ℕ) : Prop :=
  ∀ {E B : Type u} [Group E] [Group B] [TopologicalSpace E] [TopologicalSpace B]
    [Finite E] [Finite B] [DiscreteTopology E] [DiscreteTopology B]
    (α : E →ₜ* B), Function.Surjective α → sigmaGroup σ α.toMonoidHom.ker → HasWeakLifts G α

/-- Epimorphisms of profinite groups whose kernel is pro-σ. -/
abbrev proSigmaKernelCovers (σ : Set ℕ) : EpimorphismClass.{u} :=
  (proC allFinite).withProKernel (sigmaGroup σ)

omit [TotallyDisconnectedSpace G] in
/-- From the cohomological bounds to weak solutions with pro-σ kernel. -/
theorem proSigma_lifting_of_pDimension_le_one
    (hd : ∀ p ∈ σ, p.Prime → pDimension G p ≤ 1) :
    HasWeakLiftingProperty G (proSigmaKernelCovers σ) := by
  have hv := sigmaGroup_variety.{u} σ
  apply HasWeakLiftingProperty.of_abelianChief
    (admissible_proC_withProKernel allFinite_formation hv)
    (StableUnderRestriction.withProKernel hv.subgroupClosed
      (stableUnderRestriction_proC allFinite_subgroupClosed))
  intro E _ _ _ _ _ _ B _ _ _ _ _ _ α hα he φ _
  have : Finite α.toMonoidHom.ker := he.1.1.2
  have : IsMulCommutative α.toMonoidHom.ker := he.2
  have hk := (hasOpenNormalBasisInClass_iff_mem_of_discrete
    (sigmaGroup_formation σ)).mp he.1.1.1.2
  obtain ⟨p, hpσ, hp, helem⟩ :=
    IsFiniteElementaryAbelian.exists_of_sigmaGroup_chief hk he.1.2
  exact exists_lift_of_elementary_kernel hp (hd p hpσ hp) α hα helem φ

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- Restrict solvability with arbitrary pro-σ kernels to finite covering groups. -/
theorem solvesFiniteSigmaProblems_of_proSigma_lifting
    (h : HasWeakLiftingProperty G (proSigmaKernelCovers σ)) : SolvesFiniteSigmaProblems G σ := by
  intro E B _ _ _ _ _ _ _ _ α hα hk
  exact h α hα ⟨⟨hasOpenNormalBasisInClass_allFinite, hasOpenNormalBasisInClass_allFinite⟩,
    .of_finite_discrete_mem hk⟩

/-- A finite elementary abelian p-kernel is a σ-group for p in σ. -/
theorem SolvesFiniteSigmaProblems.pDimension_le_one (h : SolvesFiniteSigmaProblems G σ)
    (p : ℕ) (hpσ : p ∈ σ) (hp : p.Prime) : pDimension G p ≤ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  apply (pDimension_le_one_iff_finite_elementary_lifts hp).mpr
  intro E B _ _ _ _ _ _ _ _ α hα hk
  refine h α hα ⟨hk.finite, ?_⟩
  obtain ⟨n, hn⟩ := hk.isPGroup.exists_card_eq
  rw [hn]
  exact IsSigmaNumber.prime_pow_of_mem hpσ hp

/-- **Ribes–Zalesskii, Proposition 7.5.4.** The primewise dimension bound,
finite σ-kernel problems and profinite pro-σ-kernel problems give equivalent tests. -/
theorem pDimension_le_one_sigma_tfae (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (σ : Set ℕ) :
    List.TFAE [∀ p ∈ σ, p.Prime → pDimension G p ≤ 1, SolvesFiniteSigmaProblems G σ,
      HasWeakLiftingProperty G (proSigmaKernelCovers σ)] := by
  have hab : (∀ p ∈ σ, p.Prime → pDimension G p ≤ 1) → SolvesFiniteSigmaProblems G σ :=
    fun h ↦ solvesFiniteSigmaProblems_of_proSigma_lifting (proSigma_lifting_of_pDimension_le_one h)
  have hba := SolvesFiniteSigmaProblems.pDimension_le_one (G := G) (σ := σ)
  rw [List.tfae_cons_cons, List.tfae_cons_cons]
  exact ⟨⟨hab, hba⟩, ⟨fun h ↦ proSigma_lifting_of_pDimension_le_one (hba h),
    solvesFiniteSigmaProblems_of_proSigma_lifting⟩, List.tfae_singleton _⟩

end ContinuousCohomology
