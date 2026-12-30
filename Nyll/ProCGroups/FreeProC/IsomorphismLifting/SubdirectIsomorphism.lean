/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.IsomorphismLifting.FiniteRefinements
public import Nyll.ProCGroups.FreeProC.IsomorphismLifting.RefinementCriterion

/-!
# Lifting isomorphisms by alternating the two strong lifting tests
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

open Order
open scoped Cardinal

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    {E : EpimorphismClass.{u}} {R : Subgroup (G × H)}

namespace IsClosedSubdirect

/-- Two groups with strong lifting and the same infinite local weight
are isomorphic compatibly with a given closed subdirect product if
its two kernels are allowed and its common quotient has smaller weight. -/
theorem exists_equiv_of_strong_lifting [Infinite G] (hR : IsClosedSubdirect R)
    (hE : E.Admissible) (hg : HasStrongLiftingProperty G E)
    (hh : HasStrongLiftingProperty H E) (hw : localWeight G = localWeight H)
    (hl : E.AllowsKernel R.goursatFst) (hr : E.AllowsKernel R.goursatSnd)
    (hs : quotientLocalWeight H R.goursatSnd < localWeight G) :
    ∃ e : G ≃ₜ* H, ∀ g, (g, e g) ∈ R := by
  apply hR.exists_equiv_of_kernelTests (aleph0_le_localWeight_of_infinite_profiniteGroup G)
    le_rfl hw.ge hs
  intro T hle ht hm W
  cases W with
  | inl U =>
    have hm' : quotientLocalWeight G T.goursatFst < localWeight H := by
      rw [ht.quotientWeight_eq, ← hw]
      exact hm
    exact ht.refine_left hE hh (hl.mono (goursatFst_mono hle)) hw.le hm' U
  | inr V =>
    exact ht.refine_right hE hg (hr.mono (goursatSnd_mono hle)) hw.ge hm V

end IsClosedSubdirect

end ProCGroups.FreeProC.Characterization
