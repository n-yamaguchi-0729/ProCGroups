/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.WeakLifting.WeakReduction

/-!
# The finite abelian kernel test for weak lifting
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

open EpimorphismClass

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {C D : FiniteGroupClass.{u}}

/-- **Ribes–Zalesskii, Lemma 3.5.5.** For epimorphisms of pro-`C`
groups with pro-`D` kernel the weak lifting test is unchanged on
passing first to finite kernels, then to finite abelian minimal
normal kernels. The groups in the problem may be infinite. -/
theorem weakLiftingProperty_withProKernel_tfae (G : Type u)
    [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    (hC : C.Variety) (hD : D.Variety) :
    List.TFAE [HasWeakLiftingProperty G ((proC C).withProKernel D),
      HasWeakLiftingProperty G ((proC C).withProKernel D).finiteKernel,
      HasWeakLiftingProperty G ((proC C).withProKernel D).abelianChief] := by
  have he := admissible_proC_withProKernel (FiniteGroupClass.variety_formation hC C.isomClosed) hD
  have hr : ((proC C).withProKernel D).StableUnderRestriction :=
    StableUnderRestriction.withProKernel hD.subgroupClosed
      (stableUnderRestriction_proC hC.subgroupClosed)
  rw [List.tfae_cons_cons, List.tfae_cons_cons]
  exact ⟨hasWeakLiftingProperty_iff_finiteKernel he hr,
    hasWeakLiftingProperty_iff_abelianChief he hr, List.tfae_singleton _⟩

/-- All pro-`C` embedding problems have weak solutions if and only if
the ones with finite abelian minimal normal kernel do. -/
theorem hasWeakLiftingProperty_proC_iff_abelianChief (hC : C.Variety) :
    HasWeakLiftingProperty G (proC C) ↔ HasWeakLiftingProperty G (proC C).abelianChief := by
  have he := admissible_proC (FiniteGroupClass.variety_formation hC C.isomClosed)
  have hr : (proC C).StableUnderRestriction := stableUnderRestriction_proC hC.subgroupClosed
  exact (hasWeakLiftingProperty_iff_finiteKernel he hr).trans
    (hasWeakLiftingProperty_iff_abelianChief he hr)

end ProCGroups.FreeProC.Characterization
