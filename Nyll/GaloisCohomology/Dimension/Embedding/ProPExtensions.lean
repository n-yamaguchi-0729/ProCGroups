/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Embedding.ProKernelReduction
public import Nyll.GaloisCohomology.Dimension.Embedding.SectionLifting

/-!
# Splitting extensions by arbitrary pro-p groups

Passing from finite elementary problems to profinite problems uses
the abelian chief kernel test. In the other direction every elementary
abelian p-group gives a pro-p kernel.
-/

@[expose] public section

namespace ContinuousCohomology

open ProCGroups ProCGroups.ProC ProCGroups.Categorical
open FreeProC.Characterization FreeProC.Characterization.EpimorphismClass FiniteGroupClass

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {p : ℕ} [Fact p.Prime]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- Every finite elementary abelian p-kernel is a pro-p kernel. -/
theorem SplitsProKernelExtensions.splits_elementary (h : SplitsProKernelExtensions G (pGroup p)) :
    SplitsElementaryExtensions G p := by
  intro E _ _ _ _ _ _ α hα hk
  have := hk.finite
  have hm : pGroup p α.toMonoidHom.ker := ⟨hk.finite, hk.isPGroup⟩
  exact h α hα (.of_finite_discrete_mem hm)

/-- **Ribes–Zalesskii, Theorem 7.5.1(a) ⇔ (e).** Cohomological
p-dimension at most one is equivalent to continuous splitting of all
profinite extensions of G by arbitrary pro-p groups. -/
theorem pDimension_le_one_iff_splits_pro_p :
    pDimension G p ≤ 1 ↔ SplitsProKernelExtensions G (pGroup p) :=
  ⟨fun hd ↦ weakLifting_iff_splits_proKernel.mp
    (SolvesFiniteElementaryProblems.proPKernel
      ((pDimension_le_one_iff_finite_elementary_lifts Fact.out).mp hd)),
    fun hs ↦ (pDimension_le_one_iff_splits_elementary_extensions Fact.out).mpr
      hs.splits_elementary⟩

/-- **Ribes–Zalesskii, Theorem 7.5.1(a) ⇔ (d).** Weak solvability of
all embedding problems with pro-p kernel characterizes the bound. -/
theorem pDimension_le_one_iff_pro_p_lifting :
    pDimension G p ≤ 1 ↔ HasWeakLiftingProperty G (proPKernelCovers p) :=
  pDimension_le_one_iff_splits_pro_p.trans weakLifting_iff_splits_proKernel.symm

/-- Any prescribed continuous homomorphism lifts along an epimorphism
with pro-p kernel under the cohomological dimension bound. -/
theorem exists_lift_of_pro_p_kernel (hd : pDimension G p ≤ 1)
    {E B : Type u} [Group E] [Group B] [TopologicalSpace E] [TopologicalSpace B]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] [T2Space B]
    (α : E →ₜ* B) (hα : Function.Surjective α)
    (hk : HasPGroupOpenNormalBasis p α.toMonoidHom.ker) (φ : G →ₜ* B) :
    ∃ ψ : G →ₜ* E, α.comp ψ = φ :=
  SplitsProKernelExtensions.exists_lift (pDimension_le_one_iff_splits_pro_p.mp hd) α hα hk φ

end ContinuousCohomology
