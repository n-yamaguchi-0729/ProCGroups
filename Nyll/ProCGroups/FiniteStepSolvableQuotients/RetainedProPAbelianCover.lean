/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.MaximalProPAbelianization
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.RetainedAbelianCoverAction
public import Nyll.ProCGroups.ProC.MaximalQuotients.SubgroupComparison

/-!
# Original cover coefficients retained by the pro-p metabelian quotient

For an abelian cover of the original maximal pro-p quotient, the full geometric cover's
actual maximal abelian pro-p quotient is canonically the abelianization of the subgroup
retained in the metabelian quotient. Both comparisons use the original projections.
Naturality therefore transfers arithmetic conjugation without a hypothetical lift of a
metabelian isomorphism to the full group.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FiniteStepSolvableQuotients

open ProCGroups.Abelian ProCGroups.ProC

universe u v

variable (p : ℕ) [Fact p.Prime]
variable {G Q : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
variable [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]

/-- The actual open cover preimage in the full group. -/
def proPMetabelianCoverPreimage (π : G →ₜ* Q)
    (H : OpenSubgroup (MaxSolvQuot Q 2)) : OpenSubgroup G :=
  preimageOpenSubgroup ((continuousToMaxSolvQuot Q 2).comp π) H

local instance compactProPMetabelianCoverPreimage
    (π : G →ₜ* Q) (H : OpenSubgroup (MaxSolvQuot Q 2)) :
    CompactSpace (proPMetabelianCoverPreimage π H : Subgroup G) :=
  (proPMetabelianCoverPreimage π H).isClosed.isClosedEmbedding_subtypeVal.compactSpace

/-- The restriction of the original pro-p metabelian projection to the cover. -/
def proPMetabelianCoverProjection (π : G →ₜ* Q)
    (H : OpenSubgroup (MaxSolvQuot Q 2)) :
    (proPMetabelianCoverPreimage π H : Subgroup G) →ₜ*
      (H : Subgroup (MaxSolvQuot Q 2)) :=
  ContinuousMonoidHom.restrictPreimage ((continuousToMaxSolvQuot Q 2).comp π)
    (H : Subgroup (MaxSolvQuot Q 2))

/-- The full cover's original abelian pro-p quotient is retained by the base
pro-p metabelian group, provided the cover is abelian over the base. -/
noncomputable def retainedProPAbelianCoverEquiv
    (π : G →ₜ* Q) (hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom)
    (H : OpenSubgroup (MaxSolvQuot Q 2))
    (hfirst : topDerivedTop Q 1 ≤
      (H : Subgroup (MaxSolvQuot Q 2)).comap (toMaxSolvQuot Q 2)) :
    AbelianProPQuotient p (proPMetabelianCoverPreimage π H : Subgroup G) ≃ₜ*
      TopologicalAbelianization (H : Subgroup (MaxSolvQuot Q 2)) := by
  let U := preimageOpenSubgroup (continuousToMaxSolvQuot Q 2) H
  let : CompactSpace (U : Subgroup Q) := U.isClosed.isClosedEmbedding_subtypeVal.compactSpace
  let : CompactSpace ((U : Subgroup Q).comap π.toMonoidHom) :=
    (U.isClosed.preimage π.continuous).isClosedEmbedding_subtypeVal.compactSpace
  let e := maximalProPAbelianizationEquiv p
    (ContinuousMonoidHom.restrictPreimage π (U : Subgroup Q))
    (hπ.restrictPreimage (FiniteGroupClass.pGroup_fullFormation p) π (U : Subgroup Q))
  exact e.trans (retainedAbelianCoverEquiv H hfirst)

/-- The retained coefficient comparison is the original projection on representatives. -/
theorem retainedProPAbelianCoverEquiv_apply_mk
    (π : G →ₜ* Q) (hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom)
    (H : OpenSubgroup (MaxSolvQuot Q 2))
    (hfirst : topDerivedTop Q 1 ≤
      (H : Subgroup (MaxSolvQuot Q 2)).comap (toMaxSolvQuot Q 2))
    (x : (proPMetabelianCoverPreimage π H : Subgroup G)) :
    retainedProPAbelianCoverEquiv p π hπ H hfirst (AbelianProPQuotient.mk p _ x) =
      TopologicalAbelianization.mk _ (proPMetabelianCoverProjection π H x) := rfl

/-- The retained comparison intertwines the original cover action with its
metabelian image action, checked on the original group projection. -/
theorem retainedProPAbelianCoverEquiv_natural
    (π : G →ₜ* Q) (hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom)
    (H : OpenSubgroup (MaxSolvQuot Q 2))
    (hfirst : topDerivedTop Q 1 ≤
      (H : Subgroup (MaxSolvQuot Q 2)).comap (toMaxSolvQuot Q 2))
    (a : (proPMetabelianCoverPreimage π H : Subgroup G) →ₜ*
      (proPMetabelianCoverPreimage π H : Subgroup G))
    (b : (H : Subgroup (MaxSolvQuot Q 2)) →ₜ*
      (H : Subgroup (MaxSolvQuot Q 2)))
    (hcomm : ∀ x, proPMetabelianCoverProjection π H (a x) =
      b (proPMetabelianCoverProjection π H x))
    (z : AbelianProPQuotient p (proPMetabelianCoverPreimage π H : Subgroup G)) :
    retainedProPAbelianCoverEquiv p π hπ H hfirst (AbelianProPQuotient.map p a z) =
      TopologicalAbelianization.map b (retainedProPAbelianCoverEquiv p π hπ H hfirst z) := by
  obtain ⟨x, rfl⟩ := AbelianProPQuotient.surjective_mk p _ z
  rw [AbelianProPQuotient.map_apply_mk, retainedProPAbelianCoverEquiv_apply_mk,
    retainedProPAbelianCoverEquiv_apply_mk, TopologicalAbelianization.map_apply_mk, hcomm]

end ProCGroups.FiniteStepSolvableQuotients
