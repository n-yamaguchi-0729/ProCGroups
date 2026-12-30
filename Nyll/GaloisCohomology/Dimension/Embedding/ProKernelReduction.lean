/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Embedding.AbelianChiefKernel
public import Nyll.GaloisCohomology.Dimension.Embedding.FiniteEmbeddingProblems
public import Nyll.ProCGroups.FreeProC.WeakLifting.AbelianKernelTest
public import Nyll.ProCGroups.FreeProC.PerfectKernel.DiscreteQuotients
public import Nyll.ProCGroups.ProC.InverseLimits.FiniteQuotients

/-!
# Weak solutions with arbitrary pro-p kernels

The abelian chief factor reduction for profinite embedding problems
reduces an arbitrary pro-p kernel to a finite elementary abelian one.
Finite-kernel descent then reduces the covering and base groups to
finite groups without altering that kernel.
-/

@[expose] public section

open ProCGroups ProCGroups.ProC
open scoped IsMulCommutative

namespace ContinuousCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]
  [CompactSpace G] [T2Space G] {p : ℕ} [Fact p.Prime]

open FreeProC.Characterization FreeProC.Characterization.EpimorphismClass FiniteGroupClass

/-- The class of profinite epimorphisms with pro-p kernel, expressed
using the existing lifting framework. -/
abbrev proPKernelCovers (p : ℕ) [Fact p.Prime] : EpimorphismClass.{u} :=
  (proC allFinite).withProKernel (pGroup p)

/-- **Ribes–Zalesskii, Theorem 7.5.1(b) ⇒ (d).** Solving the finite
elementary problems gives weak solutions for all pro-p kernels. -/
theorem SolvesFiniteElementaryProblems.proPKernel (h : SolvesFiniteElementaryProblems G p) :
    HasWeakLiftingProperty G (proPKernelCovers p) := by
  have hv : (pGroup.{u} p).Variety :=
    ⟨pGroup_subgroupClosed p, (pGroup_formation p).quotientClosed,
      (pGroup_formation p).finiteProductClosed⟩
  apply HasWeakLiftingProperty.of_abelianChief (admissible_proC_withProKernel
    allFinite_formation hv) (StableUnderRestriction.withProKernel hv.subgroupClosed
      (stableUnderRestriction_proC allFinite_subgroupClosed))
  intro E _ _ _ _ _ _ B _ _ _ _ _ _ α hα he φ hφ
  have : Finite α.toMonoidHom.ker := he.1.1.2
  have : IsMulCommutative α.toMonoidHom.ker := he.2
  have hpK : IsPGroup p α.toMonoidHom.ker :=
    ((hasOpenNormalBasisInClass_iff_mem_of_discrete (pGroup_formation p)).mp he.1.1.1.2).2
  have hk := IsFiniteElementaryAbelian.of_chief hpK he.1.2
  refine EmbeddingProblem.hasWeakLifts_of_finite_covers α hα ?_ φ hφ
  intro D _ _ _ _ Q _ _ _ _ β hβ e
  exact h β hβ (hk.of_mulEquiv e)

end ContinuousCohomology
