/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CrowellExactSequence.Applications.ConcreteMagnus
public import Nyll.ProCGroups.CrowellExactSequence.Profinite.BlanchfieldLyndon
public import Nyll.ProCGroups.CrowellExactSequence.Profinite.FreeExactness
public import Nyll.ProCGroups.CrowellExactSequence.Profinite.SequenceMaps.Exactness

/-!
# Boundary and cycle realization for the actual metabelian Fox vector

These statements use the completed group algebra and the actual free pro-p metabelian
quotient. No power-series comparison or cycle-realization assumption is added.
-/

@[expose] public section

noncomputable section

namespace FoxDifferential

universe u

/-- The actual completed group algebra of an abelian group is commutative,
as witnessed by its finite group-algebra coordinates. -/
theorem zcCompletedGroupAlgebra_mul_comm
    (C : ProCGroups.FiniteGroupClass.{u})
    {H : Type u} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    (a b : ZCCompletedGroupAlgebra C H) : a * b = b * a := by
  apply Subtype.ext
  funext i
  change a.val i * b.val i = b.val i * a.val i
  exact @mul_comm (MonoidAlgebra (ZMod i.1.modulus)
    (H ⧸ ((OrderDual.ofDual i.2).val : Subgroup H))) inferInstance (a.val i) (b.val i)

end FoxDifferential

namespace CrowellExactSequence

open FoxDifferential ProCGroups ProCGroups.ProC
open ProCGroups.FiniteStepSolvableQuotients

universe u

variable (p : ℕ) [Fact (Nat.Prime p)]
variable (sourceData : FreeProC.EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u}
  (FiniteGroupClass.pGroup p))
variable {r : ℕ} (hbasis : Cardinal.mk sourceData.basis = r)

local notation "Λ" => ZCCompletedGroupAlgebra (FiniteGroupClass.pGroup p)
  (TopologicalAbelianization sourceData.carrier)
local notation "M" => MaxSolvQuot sourceData.carrier 2

/-- The boundary with coefficients `[xᵢ] - 1` in the actual completed group algebra. -/
noncomputable def freeProPMetabelianFoxBoundary : (ZCFreeFoxCoordinates (FiniteGroupClass.pGroup p)
      (X := ULift.{u} (Fin r)) (H := TopologicalAbelianization sourceData.carrier)) →ₗ[Λ] Λ :=
  blanchfieldLyndonFiniteFamilyMap (fun i : ULift.{u} (Fin r) =>
    zcGroupLike (FiniteGroupClass.pGroup p) (TopologicalAbelianization sourceData.carrier)
      (ProCGroups.Abelian.TopologicalAbelianization.mk sourceData.carrier
        (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i)) - 1)

/-- The boundary is the sum of `[xᵢ] - 1` times the coordinate coefficients. -/
theorem freeProPMetabelianFoxBoundary_apply (v : ZCFreeFoxCoordinates (FiniteGroupClass.pGroup p)
      (X := ULift.{u} (Fin r)) (H := TopologicalAbelianization sourceData.carrier)) :
    freeProPMetabelianFoxBoundary p sourceData hbasis v =
      ∑ i : ULift.{u} (Fin r),
        (zcGroupLike (FiniteGroupClass.pGroup p) (TopologicalAbelianization sourceData.carrier)
          (ProCGroups.Abelian.TopologicalAbelianization.mk sourceData.carrier
            (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i)) - 1) * v i := by
  change (∑ i : ULift.{u} (Fin r), v i *
    (zcGroupLike (FiniteGroupClass.pGroup p) (TopologicalAbelianization sourceData.carrier)
      (ProCGroups.Abelian.TopologicalAbelianization.mk sourceData.carrier
        (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i)) - 1)) = _
  apply Finset.sum_congr rfl
  intro i _
  exact zcCompletedGroupAlgebra_mul_comm (FiniteGroupClass.pGroup p)
    (H := TopologicalAbelianization sourceData.carrier) (v i) _

/-- The concrete coordinate boundary is the separated Crowell boundary. -/
theorem freeProPMetabelianFoxBoundary_coordinate
    (d : AbelianSeparatedCrowellModule (FiniteGroupClass.pGroup p) sourceData.carrier) :
    freeProPMetabelianFoxBoundary p sourceData hbasis
        (freeProPMetabelianFoxCoordinateEquiv p sourceData hbasis d) =
      presentedSeparatedDifferentialToCompletedGroupAlgebraProCInteger
        (FiniteGroupClass.pGroup p) (FiniteGroupClass.pGroup_fullFormation p).hereditary
        (ProCGroups.Abelian.TopologicalAbelianization.mkₜ sourceData.carrier) d := by
  have hc := presentedSeparatedDifferentialToCompletedGroupAlgebraProCInteger_comp_familyMap
    (FiniteGroupClass.pGroup p) (FiniteGroupClass.pGroup_fullFormation p).hereditary
    (ProCGroups.Abelian.TopologicalAbelianization.mkₜ sourceData.carrier)
    (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis)
  have h := congrArg
    (fun f => f (freeProPMetabelianFoxCoordinateEquiv p sourceData hbasis d)) hc
  change presentedSeparatedDifferentialToCompletedGroupAlgebraProCInteger
      (FiniteGroupClass.pGroup p) (FiniteGroupClass.pGroup_fullFormation p).hereditary
      (ProCGroups.Abelian.TopologicalAbelianization.mkₜ sourceData.carrier)
      ((freeProPMetabelianFoxCoordinateEquiv p sourceData hbasis).symm
        (freeProPMetabelianFoxCoordinateEquiv p sourceData hbasis d)) =
    freeProPMetabelianFoxBoundary p sourceData hbasis
      (freeProPMetabelianFoxCoordinateEquiv p sourceData hbasis d) at h
  rw [LinearEquiv.symm_apply_apply] at h
  exact h.symm

/-- The Fox fundamental identity on every element of the actual metabelian quotient. -/
theorem freeProPMetabelianFoxBoundary_vector (g : M) :
    freeProPMetabelianFoxBoundary p sourceData hbasis
        (freeProPMetabelianFoxVector p sourceData hbasis g) =
      freeProPMetabelianFoxScalar p sourceData hbasis g - 1 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (topDerivedTop sourceData.carrier 2) g
  change freeProPMetabelianFoxBoundary p sourceData hbasis
    (freeProPMetabelianFoxCoordinateEquiv p sourceData hbasis
      (zcSeparatedUniversalDifferential (FiniteGroupClass.pGroup p)
        (ProCGroups.Abelian.TopologicalAbelianization.mk sourceData.carrier) g)) = _
  rw [freeProPMetabelianFoxBoundary_coordinate,
    presentedSeparatedDifferentialToCompletedGroupAlgebraProCInteger_d]
  rfl

/-- Every zero-boundary vector is realized by an element with trivial abelian scalar. -/
theorem freeProPMetabelianFoxVector_exists_of_boundary_eq_zero
    (v : ZCFreeFoxCoordinates (FiniteGroupClass.pGroup p)
      (X := ULift.{u} (Fin r)) (H := TopologicalAbelianization sourceData.carrier))
    (hv : freeProPMetabelianFoxBoundary p sourceData hbasis v = 0) :
    ∃ g : M, freeProPMetabelianFoxScalar p sourceData hbasis g = 1 ∧
      freeProPMetabelianFoxVector p sourceData hbasis g = v := by
  let : TotallyDisconnectedSpace (TopologicalAbelianization sourceData.carrier) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator sourceData.carrier)
      (Subgroup.isClosed_closedCommutator sourceData.carrier)
  let psi := ProCGroups.Abelian.TopologicalAbelianization.mkₜ sourceData.carrier
  let coords := freeProPMetabelianFoxCoordinateEquiv p sourceData hbasis
  have hz : presentedSeparatedDifferentialToCompletedGroupAlgebraProCInteger
      (FiniteGroupClass.pGroup p) (FiniteGroupClass.pGroup_fullFormation p).hereditary
      psi (coords.symm v) = 0 := by
    rw [← freeProPMetabelianFoxBoundary_coordinate p sourceData hbasis,
      LinearEquiv.apply_symm_apply]
    exact hv
  have hex := freeProC_exactAtSepA_of_continuousMagnus_zcBifilteredAllFiniteQuotientStages
    (FiniteGroupClass.pGroup_fullFormation p) sourceData hbasis psi
    (ProCGroups.Abelian.TopologicalAbelianization.surjective_mk sourceData.carrier)
  obtain ⟨a, ha⟩ := (hex (coords.symm v)).mp hz
  obtain ⟨n, hn⟩ := QuotientGroup.mk'_surjective
    (Subgroup.closedCommutator (ProfiniteKernelSubgroup psi)) (Additive.toMul a)
  have ha' : a = Additive.ofMul
      (QuotientGroup.mk' (Subgroup.closedCommutator (ProfiniteKernelSubgroup psi)) n) :=
    (congrArg Additive.ofMul hn).symm
  rw [ha', profiniteKernelAbelianizationBoundaryAddProCIntegerSep_of] at ha
  refine ⟨toMaxSolvQuot sourceData.carrier 2 n.val, ?_, ?_⟩
  · change zcGroupLike (FiniteGroupClass.pGroup p)
      (TopologicalAbelianization sourceData.carrier) (psi n.val) = 1
    rw [show psi n.val = 1 from n.property, map_one]
  · change coords (zcSeparatedUniversalDifferential (FiniteGroupClass.pGroup p)
      psi.toMonoidHom n.val) = v
    rw [ha, LinearEquiv.apply_symm_apply]

/-- Conjugation preserves the completed abelian scalar. -/
theorem freeProPMetabelianFoxScalar_conj (g h : M) :
    freeProPMetabelianFoxScalar p sourceData hbasis (g * h * g⁻¹) =
      freeProPMetabelianFoxScalar p sourceData hbasis h := by
  let a : M →* TopologicalAbelianization sourceData.carrier :=
    SemidirectProduct.rightHom.comp (freeProPMetabelianMagnusHom p sourceData hbasis)
  change zcGroupLike (FiniteGroupClass.pGroup p) (TopologicalAbelianization sourceData.carrier)
      (a (g * h * g⁻¹)) =
    zcGroupLike (FiniteGroupClass.pGroup p) (TopologicalAbelianization sourceData.carrier) (a h)
  congr 1
  rw [map_mul, map_mul, map_inv, mul_comm (a g), mul_assoc, mul_inv_cancel, mul_one]

/-- The conjugation formula with the actual completed scalar and Fox vector. -/
theorem freeProPMetabelianFoxVector_conj (g h : M) :
    freeProPMetabelianFoxVector p sourceData hbasis (g * h * g⁻¹) =
      freeProPMetabelianFoxScalar p sourceData hbasis g •
        freeProPMetabelianFoxVector p sourceData hbasis h +
      (1 - freeProPMetabelianFoxScalar p sourceData hbasis h) •
        freeProPMetabelianFoxVector p sourceData hbasis g := by
  rw [ScalarCrossedHom.map_conj, freeProPMetabelianFoxScalar_conj,
    sub_smul, one_smul, add_comm (freeProPMetabelianFoxVector p sourceData hbasis g),
    add_sub_assoc]

end CrowellExactSequence
