/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CrowellExactSequence.Profinite.MainTheorem
public import Nyll.ProCGroups.Abelian.SubgroupCommutator
public import Nyll.ProCGroups.Completion.ProCIntegerPrimePower
public import Nyll.ProCGroups.FiniteGroups.PGroupFormation
public import Nyll.ProCGroups.ProC.Subgroups.Closed
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
public import Nyll.ProCGroups.FoxDifferential.Completed.FreeProC.Coordinates

/-!
# The faithful Magnus representation of an actual free pro-p metabelian quotient

The source is the existing closed-derived quotient `MaxSolvQuot F 2`. The kernel calculation
uses the actual separated Crowell boundary's injectivity; faithfulness is not an input.
This text has not yet been compiled. Power-series and degree-action comparisons are separate.
-/

@[expose] public section

noncomputable section

namespace CrowellExactSequence

open FoxDifferential ProCGroups ProCGroups.ProC ProCGroups.Completion
open ProCGroups.FiniteStepSolvableQuotients

universe u

section AbelianSource

variable (C : FiniteGroupClass.{u})
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The actual separated Crowell module for the topological abelianization map. -/
abbrev AbelianSeparatedCrowellModule : Type u :=
  ZCSeparatedCompletedDifferentialModule C
    (ProCGroups.Abelian.TopologicalAbelianization.mk G)

/-- The semidirect target uses the actual topological abelianization and its group-like action. -/
abbrev AbelianSeparatedMagnusTarget : Type u :=
  CrossedSemidirectProduct
    (scalarCrossedAction (A := AbelianSeparatedCrowellModule C G)
      (zcGroupLike C (TopologicalAbelianization G)))

/-- The canonical separated Magnus homomorphism before taking the metabelian quotient. -/
def abelianSeparatedMagnusHom : G →* AbelianSeparatedMagnusTarget C G where
  toFun g :=
    ⟨Multiplicative.ofAdd (zcSeparatedUniversalDifferential C
      (ProCGroups.Abelian.TopologicalAbelianization.mk G) g),
      ProCGroups.Abelian.TopologicalAbelianization.mk G g⟩
  map_one' := by
    apply SemidirectProduct.ext
    · change zcSeparatedUniversalDifferential C
        (ProCGroups.Abelian.TopologicalAbelianization.mk G) 1 = 0
      exact ScalarCrossedHom.map_one _
    · exact map_one (ProCGroups.Abelian.TopologicalAbelianization.mk G)
  map_mul' g h := by
    apply SemidirectProduct.ext
    · change zcSeparatedUniversalDifferential C
        (ProCGroups.Abelian.TopologicalAbelianization.mk G) (g * h) =
          zcSeparatedUniversalDifferential C
            (ProCGroups.Abelian.TopologicalAbelianization.mk G) g +
          zcGroupLike C (TopologicalAbelianization G)
            (ProCGroups.Abelian.TopologicalAbelianization.mk G g) •
          zcSeparatedUniversalDifferential C
            (ProCGroups.Abelian.TopologicalAbelianization.mk G) h
      exact ScalarCrossedHom.map_mul _ g h
    · exact map_mul (ProCGroups.Abelian.TopologicalAbelianization.mk G) g h

@[simp] theorem abelianSeparatedMagnusHom_left (g : G) :
    Multiplicative.toAdd (abelianSeparatedMagnusHom C G g).left =
      zcSeparatedUniversalDifferential C
        (ProCGroups.Abelian.TopologicalAbelianization.mk G) g := rfl

@[simp] theorem abelianSeparatedMagnusHom_right (g : G) :
    (abelianSeparatedMagnusHom C G g).right =
      ProCGroups.Abelian.TopologicalAbelianization.mk G g := rfl

end AbelianSource

/-- The group-like map of a pro-p group is injective, detected in finite p-group algebras. -/
theorem zcGroupLike_pGroup_injective
    (p : ℕ) [Fact (Nat.Prime p)]
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (hH : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) H) :
    Function.Injective (zcGroupLike (FiniteGroupClass.pGroup p) H) := by
  have hcoeff : Nontrivial (ModNCompletedCoeff (p ^ 1)) := by
    change Nontrivial (ZMod (p ^ 1))
    rw [pow_one]
    infer_instance
  intro x y hxy
  apply hH.eq_of_forall_openNormalSubgroupInClass_quotient_eq
  intro U
  let i : ZCCompletedGroupAlgebraIndex (FiniteGroupClass.pGroup p) H :=
    ⟨ProCIntegerIndex.pGroupPower p 1, OrderDual.toDual U⟩
  have hstage := congrArg
    (zcCompletedGroupAlgebraProjection (FiniteGroupClass.pGroup p) H i) hxy
  rw [zcCompletedGroupAlgebraProjection_groupLike,
    zcCompletedGroupAlgebraProjection_groupLike] at hstage
  let : Nontrivial (ModNCompletedCoeff i.1.modulus) := hcoeff
  exact MonoidAlgebra.of_injective hstage

section FreeProP

variable (p : ℕ) [Fact (Nat.Prime p)]
variable (sourceData : FreeProC.EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u}
  (FiniteGroupClass.pGroup p))
variable {r : ℕ} (hbasis : Cardinal.mk sourceData.basis = r)

include hbasis in
/-- The canonical Magnus map has exactly the second closed derived subgroup as kernel. -/
theorem ker_abelianSeparatedMagnusHom_freeProP :
    (abelianSeparatedMagnusHom (FiniteGroupClass.pGroup p) sourceData.carrier).ker =
      topDerivedTop sourceData.carrier 2 := by
  let : TotallyDisconnectedSpace (TopologicalAbelianization sourceData.carrier) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator sourceData.carrier)
      (Subgroup.isClosed_closedCommutator sourceData.carrier)
  let psi := ProCGroups.Abelian.TopologicalAbelianization.mkₜ sourceData.carrier
  let boundary := profiniteKernelAbelianizationBoundaryAddProCIntegerSep
    (FiniteGroupClass.pGroup p) psi
  have hboundary_injective : Function.Injective boundary :=
    freeProC_profKerAbBoundaryAddZCSep_inj_of_continuousMagnus
      (FiniteGroupClass.pGroup_fullFormation p) sourceData hbasis psi
      (ProCGroups.Abelian.TopologicalAbelianization.surjective_mk sourceData.carrier)
  have hsecond : topDerivedTop sourceData.carrier 2 =
      (Subgroup.closedCommutator (ProfiniteKernelSubgroup psi)).map
        (ProfiniteKernelSubgroup psi).subtype := by
    change topDerivedTop sourceData.carrier 2 =
      (Subgroup.closedCommutator
        (ProCGroups.Abelian.TopologicalAbelianization.mk sourceData.carrier).ker).map
        (ProCGroups.Abelian.TopologicalAbelianization.mk sourceData.carrier).ker.subtype
    rw [ProCGroups.Abelian.TopologicalAbelianization.ker_mk]
    exact (ProCGroups.Abelian.map_closedCommutator_subtype
      (Subgroup.closedCommutator sourceData.carrier)
      (Subgroup.isClosed_closedCommutator sourceData.carrier)).symm
  apply le_antisymm
  · intro g hg
    have hpsi : psi g = 1 :=
      congrArg SemidirectProduct.right
        (show abelianSeparatedMagnusHom (FiniteGroupClass.pGroup p)
          sourceData.carrier g = 1 from hg)
    have hd : zcSeparatedUniversalDifferential (FiniteGroupClass.pGroup p)
        psi.toMonoidHom g = 0 :=
      congrArg (fun z => Multiplicative.toAdd z.left)
        (show abelianSeparatedMagnusHom (FiniteGroupClass.pGroup p)
          sourceData.carrier g = 1 from hg)
    let n : ProfiniteKernelSubgroup psi := ⟨g, hpsi⟩
    have hnAb : Additive.ofMul
        (QuotientGroup.mk' (Subgroup.closedCommutator (ProfiniteKernelSubgroup psi)) n) =
          (0 : ProfiniteKernelAbelianizationAdd psi) := by
      apply hboundary_injective
      rw [map_zero]
      exact (profiniteKernelAbelianizationBoundaryAddProCIntegerSep_of
        (FiniteGroupClass.pGroup p) psi n).trans hd
    have hn : n ∈ Subgroup.closedCommutator (ProfiniteKernelSubgroup psi) :=
      (QuotientGroup.eq_one_iff
        (N := Subgroup.closedCommutator (ProfiniteKernelSubgroup psi)) n).mp
        (congrArg Additive.toMul hnAb)
    rw [hsecond]
    exact ⟨n, hn, rfl⟩
  · rw [hsecond]
    rintro g ⟨n, hn, rfl⟩
    have hnD : separatedCompletedKernelBoundaryProCInteger
        (FiniteGroupClass.pGroup p) psi n = 1 :=
      separatedBoundaryKillsTopologicalCommutatorProCInteger
        (FiniteGroupClass.pGroup p) psi hn
    have hd : zcSeparatedUniversalDifferential (FiniteGroupClass.pGroup p)
        psi.toMonoidHom n.val = 0 := congrArg Multiplicative.toAdd hnD
    apply SemidirectProduct.ext
    · exact congrArg Multiplicative.ofAdd hd
    · exact n.property

/-- The actual homomorphism on the existing maximal metabelian quotient. -/
def freeProPMetabelianMagnusHom :
    MaxSolvQuot sourceData.carrier 2 →*
      AbelianSeparatedMagnusTarget (FiniteGroupClass.pGroup p) sourceData.carrier :=
  QuotientGroup.lift (topDerivedTop sourceData.carrier 2)
    (abelianSeparatedMagnusHom (FiniteGroupClass.pGroup p) sourceData.carrier)
    (ker_abelianSeparatedMagnusHom_freeProP p sourceData hbasis).symm.le

/-- Faithfulness is supplied by the Crowell kernel calculation. -/
theorem freeProPMetabelianMagnusHom_injective :
    Function.Injective (freeProPMetabelianMagnusHom p sourceData hbasis) :=
  (QuotientGroup.injective_lift_iff (topDerivedTop sourceData.carrier 2)
    (abelianSeparatedMagnusHom (FiniteGroupClass.pGroup p) sourceData.carrier)
    (ker_abelianSeparatedMagnusHom_freeProP p sourceData hbasis).symm.le).mpr
    (ker_abelianSeparatedMagnusHom_freeProP p sourceData hbasis).symm

/-- The scalar character on the actual metabelian quotient. -/
def freeProPMetabelianFoxScalar :
    MaxSolvQuot sourceData.carrier 2 →*
      ZCCompletedGroupAlgebra (FiniteGroupClass.pGroup p)
        (TopologicalAbelianization sourceData.carrier) :=
  (zcGroupLike (FiniteGroupClass.pGroup p)
    (TopologicalAbelianization sourceData.carrier)).comp
      (SemidirectProduct.rightHom.comp (freeProPMetabelianMagnusHom p sourceData hbasis))

/-- The actual scalar crossed homomorphism on the metabelian quotient. -/
def freeProPMetabelianFoxDifferential :
    ScalarCrossedHom (freeProPMetabelianFoxScalar p sourceData hbasis)
      (AbelianSeparatedCrowellModule (FiniteGroupClass.pGroup p) sourceData.carrier) where
  toFun g := Multiplicative.toAdd (freeProPMetabelianMagnusHom p sourceData hbasis g).left
  map_mul' g h := by
    rw [map_mul, SemidirectProduct.mul_left]
    rfl

/-- The scalar crossed homomorphism and its character jointly distinguish quotient elements. -/
theorem freeProPMetabelianFoxDifferential_faithful :
    Function.Injective (fun g : MaxSolvQuot sourceData.carrier 2 =>
      (freeProPMetabelianFoxDifferential p sourceData hbasis g,
        freeProPMetabelianFoxScalar p sourceData hbasis g)) := by
  let : TotallyDisconnectedSpace (TopologicalAbelianization sourceData.carrier) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator sourceData.carrier)
      (Subgroup.isClosed_closedCommutator sourceData.carrier)
  have hAb : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
      (TopologicalAbelianization sourceData.carrier) :=
    HasOpenNormalBasisInClass.of_surjective
      (FiniteGroupClass.pGroup_fullFormation p).melnikovFormation.formation
      sourceData.isEpimorphicallyFree.hasOpenNormalBasisInClass
      (ProCGroups.Abelian.TopologicalAbelianization.mkₜ sourceData.carrier)
      (ProCGroups.Abelian.TopologicalAbelianization.surjective_mk sourceData.carrier)
  intro x y hxy
  apply freeProPMetabelianMagnusHom_injective p sourceData hbasis
  apply SemidirectProduct.ext
  · exact Multiplicative.toAdd.injective (congrArg Prod.fst hxy)
  · exact zcGroupLike_pGroup_injective p hAb (congrArg Prod.snd hxy)

/-- The scalar character on a quotient representative is the original group-like abelian image. -/
@[simp] theorem freeProPMetabelianFoxScalar_apply_mk (g : sourceData.carrier) :
    freeProPMetabelianFoxScalar p sourceData hbasis (toMaxSolvQuot sourceData.carrier 2 g) =
      zcGroupLike (FiniteGroupClass.pGroup p) (TopologicalAbelianization sourceData.carrier)
        (ProCGroups.Abelian.TopologicalAbelianization.mk sourceData.carrier g) := rfl

/-- The derivative on a quotient representative is the original separated universal derivative. -/
@[simp] theorem freeProPMetabelianFoxDifferential_apply_mk (g : sourceData.carrier) :
    freeProPMetabelianFoxDifferential p sourceData hbasis
        (toMaxSolvQuot sourceData.carrier 2 g) =
      zcSeparatedUniversalDifferential (FiniteGroupClass.pGroup p)
        (ProCGroups.Abelian.TopologicalAbelianization.mk sourceData.carrier) g := rfl

/-- The existing finite-basis Crowell coordinate equivalence for this same source and quotient. -/
def freeProPMetabelianFoxCoordinateEquiv :
    AbelianSeparatedCrowellModule (FiniteGroupClass.pGroup p) sourceData.carrier ≃ₗ[
      ZCCompletedGroupAlgebra (FiniteGroupClass.pGroup p)
        (TopologicalAbelianization sourceData.carrier)]
      ZCFreeFoxCoordinates (FiniteGroupClass.pGroup p)
        (X := ULift.{u} (Fin r)) (H := TopologicalAbelianization sourceData.carrier) := by
  let : TotallyDisconnectedSpace (TopologicalAbelianization sourceData.carrier) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator sourceData.carrier)
      (Subgroup.isClosed_closedCommutator sourceData.carrier)
  exact freeProCChosenULift_sepCoordinateEquiv
    (FiniteGroupClass.pGroup_fullFormation p) sourceData hbasis
    (ProCGroups.Abelian.TopologicalAbelianization.mkₜ sourceData.carrier)
    (ProCGroups.Abelian.TopologicalAbelianization.surjective_mk sourceData.carrier)

/-- The actual finite Fox vector on the metabelian quotient, with its scalar crossed law. -/
def freeProPMetabelianFoxVector :
    ScalarCrossedHom (freeProPMetabelianFoxScalar p sourceData hbasis)
      (ZCFreeFoxCoordinates (FiniteGroupClass.pGroup p)
        (X := ULift.{u} (Fin r)) (H := TopologicalAbelianization sourceData.carrier)) :=
  (freeProPMetabelianFoxDifferential p sourceData hbasis).mapLinear
    (freeProPMetabelianFoxCoordinateEquiv p sourceData hbasis).toLinearMap

/-- The actual metabelian Fox vector sends each chosen free generator to its standard vector. -/
@[simp] theorem freeProPMetabelianFoxVector_generator (i : ULift.{u} (Fin r)) :
    freeProPMetabelianFoxVector p sourceData hbasis
        (toMaxSolvQuot sourceData.carrier 2
          (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i)) =
      Pi.single i (1 : ZCCompletedGroupAlgebra (FiniteGroupClass.pGroup p)
        (TopologicalAbelianization sourceData.carrier)) := by
  change (freeProPMetabelianFoxCoordinateEquiv p sourceData hbasis)
    (zcSeparatedUniversalDifferential (FiniteGroupClass.pGroup p)
      (ProCGroups.Abelian.TopologicalAbelianization.mk sourceData.carrier)
      (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i)) = _
  apply (freeProPMetabelianFoxCoordinateEquiv p sourceData hbasis).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact (freeProCChosenULift_sepFamilyMap_single
    (C := FiniteGroupClass.pGroup p) sourceData hbasis
    (ProCGroups.Abelian.TopologicalAbelianization.mkₜ sourceData.carrier) i).symm

/-- Finite coordinates and the actual scalar character jointly distinguish metabelian elements. -/
theorem freeProPMetabelianFoxVector_faithful :
    Function.Injective (fun g : MaxSolvQuot sourceData.carrier 2 =>
      (freeProPMetabelianFoxVector p sourceData hbasis g,
        freeProPMetabelianFoxScalar p sourceData hbasis g)) := by
  intro x y hxy
  have hscalar := congrArg Prod.snd hxy
  apply freeProPMetabelianFoxDifferential_faithful p sourceData hbasis
  apply Prod.ext
  · exact (freeProPMetabelianFoxCoordinateEquiv p sourceData hbasis).injective
      (congrArg Prod.fst hxy)
  · exact hscalar

end FreeProP

end CrowellExactSequence
