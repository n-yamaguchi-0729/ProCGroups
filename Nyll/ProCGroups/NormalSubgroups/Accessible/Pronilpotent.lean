/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.Accessible.Characterization
public import Nyll.ProCGroups.ProC.InverseLimits.Predicates

/-!
# Accessibility in pronilpotent groups

In a finite nilpotent group the normalizer condition gives a subnormal
chain from any subgroup. The finite image characterization transfers
this to closed subgroups of pronilpotent groups.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open _root_.Subgroup ProC FiniteGroupClass

variable {G : Type*} [Group G] {H : Subgroup G}

/-- In a finite group satisfying the normalizer condition, successive
normalizers give subnormality for every subgroup. -/
theorem isSubnormal_of_normalizerCondition [Finite G] (h : NormalizerCondition G)
    (H : Subgroup G) : H.IsSubnormal := by
  induction H using WellFoundedGT.induction with
  | ind K ih =>
    by_cases hk : K = ⊤
    · exact hk.symm ▸ IsSubnormal.top
    exact IsSubnormal.step K _ le_normalizer (ih _ (h K (lt_top_iff_ne_top.mpr hk)))
      normal_in_normalizer

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-- **Ribes–Zalesskii, Corollary 8.3.4.** Every closed subgroup of a
pronilpotent group is accessible. -/
theorem isAccessible_of_pronilpotent (hG : HasOpenNormalBasisInClass nilpotent G)
    (hc : IsClosed (H : Set G)) : IsAccessible H := by
  apply isAccessible_iff_subnormal_images.mpr
  refine ⟨hc, fun U ↦ ?_⟩
  have : Group.IsNilpotent (G ⧸ (U : Subgroup G)) :=
    (hG.hasAllOpenNormalQuotientsInClass_of_basis_of_quotientClosed
      nilpotent_isomClosed nilpotent_quotientClosed U).2
  exact isSubnormal_of_normalizerCondition Group.normalizerCondition_of_isNilpotent _

/-- In particular, accessibility holds for every closed subgroup of a
pro-p group. -/
theorem isAccessible_of_pro_p {p : ℕ} [Fact p.Prime] (hG : HasPGroupOpenNormalBasis p G)
    (hc : IsClosed (H : Set G)) : IsAccessible H :=
  isAccessible_of_pronilpotent
    (HasOpenNormalBasisInClass.mono hG (fun h ↦ pGroup_to_nilpotent h)) hc

end ProCGroups.NormalSubgroups
