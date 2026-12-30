/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.IsomorphismLifting.AllowedKernels
public import Nyll.ProCGroups.FreeProC.Lifting.StrongReduction
public import Nyll.ProCGroups.FreeProC.Subdirect.RelativeKernels
public import Nyll.ProCGroups.FreeProC.Subdirect.Symmetry

/-!
# Finite refinements from strong lifting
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

variable (hE : E.Admissible) (hR : IsClosedSubdirect R)

include hE hR

omit [IsTopologicalGroup G] [TotallyDisconnectedSpace G] in
/-- Use strong lifting in the first group to force the second kernel
into a prescribed open normal subgroup, changing it by finite index. -/
theorem refine_right (hg : HasStrongLiftingProperty G E)
    (hk : E.AllowsKernel R.goursatSnd) (hw : localWeight H ≤ localWeight G)
    (hs : quotientLocalWeight H R.goursatSnd < localWeight G) (V : OpenNormalSubgroup H) :
    ∃ T ≤ R, IsClosedSubdirect T ∧
      Finite (R.goursatSnd ⧸ T.goursatSnd.subgroupOf R.goursatSnd) ∧
      T.goursatSnd ≤ (V : Subgroup H) := by
  have := hR.normal_snd
  let M := R.goursatSnd ⊓ (V : Subgroup H)
  have hc : IsClosed (M : Set H) := hR.closed_snd.inter (openNormalSubgroup_isClosed V)
  have hle : M ≤ R.goursatSnd := inf_le_left
  have hl := hg.quotientStep_lifts hle hc hR.closed_snd
    (hk.quotientStep_mem hE hR.closed_snd hc hle) hw hs
  obtain ⟨T, ht, hd, he⟩ := hR.refine_snd rfl hle hc hl
  refine ⟨T, ht, hd, ?_, he.le.trans inf_le_right⟩
  have : (V : Subgroup H).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  rw [he]
  unfold M
  rw [Subgroup.inf_subgroupOf_left]
  infer_instance

omit [IsTopologicalGroup H] [TotallyDisconnectedSpace H] in
/-- Strong lifting in the second group similarly controls the first
kernel. The finite-index assertion is still about the second kernel. -/
theorem refine_left (hh : HasStrongLiftingProperty H E)
    (hk : E.AllowsKernel R.goursatFst) (hw : localWeight G ≤ localWeight H)
    (hs : quotientLocalWeight G R.goursatFst < localWeight H) (U : OpenNormalSubgroup G) :
    ∃ T ≤ R, IsClosedSubdirect T ∧
      Finite (R.goursatSnd ⧸ T.goursatSnd.subgroupOf R.goursatSnd) ∧
      T.goursatFst ≤ (U : Subgroup G) := by
  rw [← goursatSnd_swapRelation] at hk hs
  obtain ⟨S, hle, hd, hf, hu⟩ := hR.swap.refine_right hE hh hk hw hs U
  have ht := swapRelation_mono hle
  rw [swapRelation_swapRelation] at ht
  refine ⟨swapRelation S, ht, hd.swap, (hd.swap.finite_relative_iff ht).mp ?_, ?_⟩
  · rw [goursatFst_swapRelation]
    rwa [goursatSnd_swapRelation] at hf
  · rwa [goursatFst_swapRelation]

end IsClosedSubdirect

end ProCGroups.FreeProC.Characterization
