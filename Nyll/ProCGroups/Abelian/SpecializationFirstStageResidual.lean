/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.SigmaMixedSpecializationCriterion
public import Nyll.ProCGroups.Abelian.SigmaExactSequence
public import Nyll.ProCGroups.ProC.MaximalQuotients.UniversalProperty

/-! # Specialization on the first-stage open subgroups -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC
open scoped IsMulCommutative

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u

/-- If specialization on each finite abelian cover kills only elements
in the abelian pro-Sigma kernel, a finite mixed quotient specializes exactly
when its abelianization specializes. -/
theorem finiteSpecializationFactorCriterion_of_firstStageAbelianResidual
    {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (sigma : Set ℕ) (s : G →ₜ* H) (hs : Function.Surjective s)
    (hStage : ∀ U : OpenNormalSubgroup H, Subgroup.closedCommutator H ≤ U.toSubgroup →
      (ContinuousMonoidHom.restrictPreimage s U.toSubgroup).ker ≤
        AbelianProSigmaQuotient.kernel sigma (U.toSubgroup.comap s.toMonoidHom))
    (sp : Quotient (G := G) sigma →ₜ* Quotient (G := H) sigma)
    (hsp : sp.comp (mk sigma) = (mk sigma).comp s) :
    FiniteSpecializationFactorCriterion sp := by
  have hcomp : Function.Surjective (sp.comp (mk sigma)) := by
    rw [hsp]
    exact (QuotientGroup.mk'_surjective (kernel sigma H)).comp hs
  have hs' : Function.Surjective sp := Function.Surjective.of_comp hcomp
  intro Q hQGroup hQTop hQTG hQFinite hQDiscrete f hf
  constructor
  · rintro ⟨v, hv⟩
    rw [← hv, TopologicalAbelianization.map_comp]
    intro x hx
    change TopologicalAbelianization.map v (TopologicalAbelianization.map sp x) = 1
    rw [show TopologicalAbelianization.map sp x = 1 from hx, map_one]
  · intro hker
    let φ := f.comp (mk sigma)
    let mQ := TopologicalAbelianization.mkₜ Q
    have hφ : Function.Surjective φ := hf.comp (QuotientGroup.mk'_surjective (kernel sigma G))
    have hkφ : kernel sigma G ≤ φ.ker := by
      intro x hx
      change f (mk sigma x) = 1
      have hmk : mk sigma x = (1 : Quotient (G := G) sigma) :=
        (QuotientGroup.eq_one_iff x).mpr hx
      rw [hmk, map_one]
    obtain ⟨hComm, hderived⟩ := finite_derived_structure_of_kernel_le sigma φ hφ hkφ
    let : IsMulCommutative (Subgroup.closedCommutator Q) := hComm
    obtain ⟨v, hv, _⟩ := existsUnique_continuous_factor_of_ker_le
      (TopologicalAbelianization.map sp)
      (TopologicalAbelianization.surjective_map_of_surjective sp hs')
      (TopologicalAbelianization.map f) hker
    let a := v.comp ((TopologicalAbelianization.mkₜ _).comp (mk sigma))
    let U := OpenNormalSubgroup.ker a
    have hU : Subgroup.closedCommutator H ≤ U.toSubgroup := by
      intro x hx
      change a x = 1
      rw [← TopologicalAbelianization.lift_apply_mk a x,
        TopologicalAbelianization.mk_eq_one_iff.mpr hx, map_one]
    let : CompactSpace (U.toSubgroup.comap s.toMonoidHom) :=
      (U.toOpenSubgroup.isClosed.preimage s.continuous).isClosedEmbedding_subtypeVal.compactSpace
    have hrep (x : G) : a (s x) = mQ (φ x) := by
      have h := DFunLike.congr_fun hsp x
      change sp (mk sigma x) = mk sigma (s x) at h
      change v (TopologicalAbelianization.mk _ (mk sigma (s x))) = mQ (φ x)
      rw [← h]
      exact DFunLike.congr_fun hv (TopologicalAbelianization.mk _ (mk sigma x))
    let D := Subgroup.closedCommutator Q
    let χ : (U.toSubgroup.comap s.toMonoidHom) →ₜ* D :=
      { toFun := fun x => ⟨φ x.val, TopologicalAbelianization.mk_eq_one_iff.mp
          ((hrep x.val).symm.trans x.property)⟩
        map_one' := Subtype.ext (map_one φ)
        map_mul' := fun x y => Subtype.ext (map_mul φ x.val y.val)
        continuous_toFun := (φ.continuous.comp continuous_subtypeVal).subtype_mk _ }
    have hm : s.ker ≤ φ.ker := by
      intro x hx
      have hx' : s x = 1 := hx
      let x' : U.toSubgroup.comap s.toMonoidHom :=
        ⟨x, by change a (s x) = 1; rw [hx', map_one]⟩
      have hx'' : x' ∈ (ContinuousMonoidHom.restrictPreimage s U.toSubgroup).ker :=
        Subtype.ext hx'
      have hD : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma) D :=
        HasOpenNormalBasisInClass.of_finite_discrete
          (FiniteGroupClass.sigmaGroup_quotientClosed sigma) hderived
      have hχ := AbelianProSigmaQuotient.kernel_le_ker sigma χ hD
      exact congrArg Subtype.val (show χ x' = 1 from hχ (hStage U hU hx''))
    obtain ⟨b, hb, _⟩ := existsUnique_continuous_factor_of_ker_le s hs φ hm
    let B := finiteLift sigma b hderived
    refine ⟨B, ?_⟩
    apply ContinuousMonoidHom.ext
    intro x
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (kernel sigma G) x
    change B (sp (mk sigma z)) = φ z
    rw [show sp (mk sigma z) = mk sigma (s z) from DFunLike.congr_fun hsp z]
    exact (finiteLift_apply_mk sigma b _ (s z)).trans (DFunLike.congr_fun hb z)

/-- The stronger condition using all pro-Sigma quotients also gives
the finite specialization criterion. -/
theorem finiteSpecializationFactorCriterion_of_firstStageResidual
    {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (sigma : Set ℕ) (s : G →ₜ* H) (hs : Function.Surjective s)
    (hStage : ∀ U : OpenNormalSubgroup H, Subgroup.closedCommutator H ≤ U.toSubgroup →
      (ContinuousMonoidHom.restrictPreimage s U.toSubgroup).ker ≤
        proCResidualCore (FiniteGroupClass.sigmaGroup sigma)
          (U.toSubgroup.comap s.toMonoidHom))
    (sp : Quotient (G := G) sigma →ₜ* Quotient (G := H) sigma)
    (hsp : sp.comp (mk sigma) = (mk sigma).comp s) :
    FiniteSpecializationFactorCriterion sp := by
  refine finiteSpecializationFactorCriterion_of_firstStageAbelianResidual sigma s hs ?_ sp hsp
  intro U hU
  let D := U.toSubgroup.comap s.toMonoidHom
  let : CompactSpace D :=
    (U.toOpenSubgroup.isClosed.preimage s.continuous).isClosedEmbedding_subtypeVal.compactSpace
  exact (hStage U hU).trans
    (proCResidualCore_le_ker_of_continuousMonoidHom_to_proC
      (FiniteGroupClass.sigmaGroup_fullFormation sigma).hereditary
      (AbelianProSigmaQuotient.mk sigma D)
      (AbelianProSigmaQuotient.hasOpenNormalBasisInClass sigma D))

end ProCGroups.Abelian.MixedAbelianProSigma
