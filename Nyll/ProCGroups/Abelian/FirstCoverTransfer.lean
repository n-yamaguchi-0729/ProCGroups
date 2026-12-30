/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ArithmeticFirstAbelianization
public import Nyll.ProCGroups.Abelian.FirstQuotientAbelianization
public import Nyll.ProCGroups.Abelian.TopologicalTransferNaturality
public import Nyll.ProCGroups.Abelian.TopologicalAbelianizationKernel
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups

/-!
# Original finite constant covers inside the first geometric quotient

An open normal subgroup containing the whole original geometric
subgroup defines a finite constant cover. The geometric commutator
killed by the first quotient already belongs to the closed commutator
of this actual cover subgroup.

Consequently the first quotient retains the full abelianization of
every such original subgroup. These canonical comparisons preserve
original representatives and commute with original topological transfer.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

open ProCGroups.FiniteStepSolvableQuotients

universe u

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]

/-- Inside a subgroup containing the original geometric group, the
embedded geometric commutator is in that subgroup's actual closed commutator. -/
theorem arithmeticFirstKernel_subgroupOf_le_closedCommutator
    (D N : Subgroup P) (hDN : D ≤ N) :
    (arithmeticFirstKernel D).subgroupOf N ≤ Subgroup.closedCommutator N := by
  let i : D →ₜ* N :=
    { toMonoidHom := Subgroup.inclusion hDN
      continuous_toFun := continuous_subtypeVal.subtype_mk _ }
  have hcomm := Subgroup.closedCommutator_map_le i
  rintro x ⟨d, hd, hdx⟩
  have hi : i d ∈ Subgroup.closedCommutator N :=
    hcomm ⟨d, hd, rfl⟩
  exact (Subtype.ext hdx : i d = x) ▸ hi

variable (D : Subgroup P) [D.Normal]
    (N : OpenNormalSubgroup P) (hDN : D ≤ N.toSubgroup)

include hDN in
/-- The actual first quotient kernel is contained in every original
constant-cover subgroup. -/
theorem arithmeticFirstMk_ker_le_cover :
    (arithmeticFirstMk D).toMonoidHom.ker ≤ N.toSubgroup := by
  change (QuotientGroup.mk' (arithmeticFirstKernel D)).ker ≤ N.toSubgroup
  rw [QuotientGroup.ker_mk']
  rintro x ⟨d, _, rfl⟩
  exact hDN d.property

/-- The actual image of the original constant-cover subgroup in the
original first geometric quotient. -/
def arithmeticFirstCoverImage : OpenNormalSubgroup (ArithmeticFirstQuotient D) :=
  openNormalQuotientImage (arithmeticFirstMk D)
    (QuotientGroup.isQuotientMap_mk (arithmeticFirstKernel D)) N
    (arithmeticFirstMk_ker_le_cover D N hDN)

/-- The original first projection restricted to the actual constant cover. -/
def arithmeticFirstCoverMap : N.toSubgroup →ₜ*
    (arithmeticFirstCoverImage D N hDN).toSubgroup :=
  openNormalQuotientSubgroupMap (arithmeticFirstMk D)
    (QuotientGroup.isQuotientMap_mk (arithmeticFirstKernel D)) N
    (arithmeticFirstMk_ker_le_cover D N hDN)

/-- The cover projection keeps the literal first-quotient representative. -/
theorem arithmeticFirstCoverMap_val (x : N.toSubgroup) :
    (arithmeticFirstCoverMap D N hDN x).val = arithmeticFirstMk D x.val := rfl

/-- Every element of the actual image cover comes from the original cover. -/
theorem arithmeticFirstCoverMap_surjective :
    Function.Surjective (arithmeticFirstCoverMap D N hDN) :=
  openNormalQuotientSubgroupMap_surjective (arithmeticFirstMk D)
    (QuotientGroup.isQuotientMap_mk (arithmeticFirstKernel D)) N
    (arithmeticFirstMk_ker_le_cover D N hDN)

/-- The original restricted first projection kills only elements already
in the actual closed commutator of the original cover subgroup. -/
theorem arithmeticFirstCoverMap_ker_le_closedCommutator :
    (arithmeticFirstCoverMap D N hDN).toMonoidHom.ker ≤
      Subgroup.closedCommutator N.toSubgroup := by
  rw [show (arithmeticFirstCoverMap D N hDN).toMonoidHom.ker =
      (arithmeticFirstMk D).toMonoidHom.ker.subgroupOf N.toSubgroup from
    openNormalQuotientSubgroupMap_ker (arithmeticFirstMk D)
      (QuotientGroup.isQuotientMap_mk (arithmeticFirstKernel D)) N
      (arithmeticFirstMk_ker_le_cover D N hDN)]
  change (QuotientGroup.mk' (arithmeticFirstKernel D)).ker.subgroupOf N.toSubgroup ≤ _
  rw [QuotientGroup.ker_mk']
  exact arithmeticFirstKernel_subgroupOf_le_closedCommutator D N.toSubgroup hDN

variable [CompactSpace P] [T2Space P] [CompactSpace D]

/-- The original first geometric quotient retains the entire arithmetic
abelianization of each actual finite constant-cover subgroup. -/
def arithmeticFirstCoverAbelianizationEquiv :
    TopologicalAbelianization N.toSubgroup ≃ₜ*
      TopologicalAbelianization (arithmeticFirstCoverImage D N hDN).toSubgroup := by
  have hcompact : CompactSpace N.toSubgroup :=
    isCompact_iff_compactSpace.mp
      (Subgroup.isClosed_of_isOpen N.toSubgroup N.isOpen').isCompact
  let f := arithmeticFirstCoverMap D N hDN
  let fab := TopologicalAbelianization.map f
  refine ContinuousMulEquiv.ofBijectiveCompactToT2 fab.toMonoidHom
    fab.continuous_toFun ⟨?_, ?_⟩
  · exact (TopologicalAbelianization.injective_map_iff_ker_le_closedCommutator
      f (arithmeticFirstCoverMap_surjective D N hDN)).mpr
        (arithmeticFirstCoverMap_ker_le_closedCommutator D N hDN)
  · exact TopologicalAbelianization.surjective_map_of_surjective
      f (arithmeticFirstCoverMap_surjective D N hDN)

/-- The canonical cover comparison acts on the same original representative. -/
theorem arithmeticFirstCoverAbelianizationEquiv_apply_mk (x : N.toSubgroup) :
    arithmeticFirstCoverAbelianizationEquiv D N hDN
        (TopologicalAbelianization.mk N.toSubgroup x) =
      TopologicalAbelianization.mk (arithmeticFirstCoverImage D N hDN).toSubgroup
        (arithmeticFirstCoverMap D N hDN x) := rfl

/-- Actual original transfer is retained by the first geometric quotient
both at the original arithmetic group and at every actual finite
constant-cover subgroup. -/
theorem arithmeticFirstCover_transfer :
    have _ : Finite (P ⧸ N.toSubgroup) :=
      Subgroup.quotient_finite_of_isOpen N.toSubgroup N.isOpen'
    have _ : Finite
        (ArithmeticFirstQuotient D ⧸ (arithmeticFirstCoverImage D N hDN).toSubgroup) :=
      finite_openNormalQuotientImage (arithmeticFirstMk D)
        (QuotientGroup.isQuotientMap_mk (arithmeticFirstKernel D)) N
        (arithmeticFirstMk_ker_le_cover D N hDN)
    ∀ z : TopologicalAbelianization P,
      arithmeticFirstCoverAbelianizationEquiv D N hDN
          (openNormalTransferTopologicalAbelianization N z) =
        openNormalTransferTopologicalAbelianization
          (arithmeticFirstCoverImage D N hDN) ((arithmeticFirstAbelianizationEquiv D).symm z) := by
  intro hNfinite hQfinite z
  exact openNormalTransfer_quotient_natural (arithmeticFirstMk D)
    (QuotientGroup.isQuotientMap_mk (arithmeticFirstKernel D)) N
    (arithmeticFirstMk_ker_le_cover D N hDN) z

end ProCGroups.Abelian
