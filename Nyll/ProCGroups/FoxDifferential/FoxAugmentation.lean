/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Generation.ProPFoxChainRule
public import Nyll.ProCGroups.CompletedGroupAlgebra.CompletedPowerSeriesIsomorphism

/-!
# Constant coefficients of the actual pro-p Fox vector

The completed augmentation, followed by the proved p-adic coefficient isomorphism, gives the
abelian coordinates of the actual Fox vector. Its power-series interpretation is the
constant coefficient. The power-series variables are reindexed by the same chosen finite
basis as the Fox vector.
-/

@[expose] public section

noncomputable section

namespace FoxDifferential

open ProCGroups ProCGroups.Completion
open MvPowerSeries.WithPiTopology

universe u v

variable (p : ℕ) [Fact p.Prime]
variable (H : Type u) [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The actual completed augmentation with its actual p-adic coefficient target. -/
def proPCompletedAugmentation :
    ZCCompletedGroupAlgebra (FiniteGroupClass.pGroup p) H →+* ℤ_[p] :=
  (proPIntegerToPadic p).comp
    (zcCompletedGroupAlgebraAugmentation (FiniteGroupClass.pGroup p) H)

/-- The p-adic completed augmentation is continuous. -/
theorem continuous_proPCompletedAugmentation :
    Continuous (proPCompletedAugmentation p H) :=
  (continuous_proPIntegerToPadic p).comp
    (continuous_zcCompletedGroupAlgebraAugmentation
      (C := FiniteGroupClass.pGroup p) (G := H))

/-- Every actual group-like element has augmentation one. -/
theorem proPCompletedAugmentation_groupLike (g : H) :
    proPCompletedAugmentation p H (zcGroupLike (FiniteGroupClass.pGroup p) H g) = 1 := by
  change proPIntegerToPadic p
    (zcCompletedGroupAlgebraAugmentation (FiniteGroupClass.pGroup p) H
      (zcGroupLike (FiniteGroupClass.pGroup p) H g)) = 1
  rw [zcCompletedGroupAlgebraAugmentation_groupLike, map_one]

/-- Augmentation recovers the actual p-adic coefficient map. -/
theorem proPCompletedAugmentation_coeff (a : ℤ_[p]) :
    proPCompletedAugmentation p H (padicCompletedGroupAlgebraCoeff H p a) = a := by
  have heq : (fun z : ℤ_[p] =>
      proPCompletedAugmentation p H (padicCompletedGroupAlgebraCoeff H p z)) = id := by
    apply (PadicInt.denseRange_intCast (p := p)).equalizer
      ((continuous_proPCompletedAugmentation p H).comp
        (continuous_padicCompletedGroupAlgebraCoeff H p)) continuous_id
    funext n
    change proPCompletedAugmentation p H
      (padicCompletedGroupAlgebraCoeff H p (n : ℤ_[p])) = (n : ℤ_[p])
    rw [map_intCast, map_intCast]
  exact congrFun heq a

variable {I : Type v} [Finite I] (x : I → H)

/-- Constant coefficients agree with augmentation for the existing power-series map. -/
theorem proPCompletedAugmentation_powerSeriesEval (f : MvPowerSeries I ℤ_[p]) :
    proPCompletedAugmentation p H (completedGroupAlgebraPowerSeriesEval H p x f) =
      MvPowerSeries.constantCoeff f := by
  let ev := completedGroupAlgebraPowerSeriesEval H p x
  let ε := proPCompletedAugmentation p H
  have hpoly (a : MvPolynomial I ℤ_[p]) :
      ε (ev (a : MvPowerSeries I ℤ_[p])) =
        MvPowerSeries.constantCoeff (a : MvPowerSeries I ℤ_[p]) := by
    induction a using MvPolynomial.induction_on with
    | C a =>
        rw [MvPolynomial.coe_C, completedGroupAlgebraPowerSeriesEval_C,
          proPCompletedAugmentation_coeff, MvPowerSeries.constantCoeff_C]
    | add a b ha hb =>
        rw [MvPolynomial.coe_add, map_add, map_add, map_add, ha, hb]
    | mul_X a i _ha =>
        rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, map_mul, map_mul,
          completedGroupAlgebraPowerSeriesEval_X, map_sub,
          proPCompletedAugmentation_groupLike, map_one, sub_self,
          MvPowerSeries.constantCoeff_X, mul_zero, mul_zero]
  have heq : (fun a : MvPowerSeries I ℤ_[p] => ε (ev a)) =
      MvPowerSeries.constantCoeff :=
    MvPowerSeries.WithPiTopology.denseRange_toMvPowerSeries.equalizer
      ((continuous_proPCompletedAugmentation p H).comp
        (continuous_completedGroupAlgebraPowerSeriesEval H p x))
      (MvPowerSeries.WithPiTopology.continuous_constantCoeff ℤ_[p]) (funext hpoly)
  exact congrFun heq f

end FoxDifferential

namespace CrowellExactSequence

open FoxDifferential ProCGroups ProCGroups.ProC ProCGroups.FreeProC ProCGroups.Completion
open ProCGroups.FiniteStepSolvableQuotients

universe u

variable (p : ℕ) [Fact p.Prime]
variable (sourceData : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u}
  (FiniteGroupClass.pGroup p))
variable {r : ℕ} (hbasis : Cardinal.mk sourceData.basis = r)

local notation "𝓜" => MaxSolvQuot sourceData.carrier 2
local notation "𝓐" => TopologicalAbelianization sourceData.carrier
local notation "Λ" => ZCCompletedGroupAlgebra (FiniteGroupClass.pGroup p) 𝓐
local notation "D" => freeProPMetabelianFoxVector p sourceData hbasis

/-- The original basis and the actual finite Fox index use this same equivalence. -/
def freeProPChosenFoxIndexEquiv : ULift.{u} (Fin r) ≃ sourceData.basis :=
  Equiv.ulift.trans (freeProCChosenBasisEquivOfBasisCard sourceData hbasis).symm

include hbasis in
/-- The cardinality hypothesis supplies finiteness of the original basis. -/
theorem freeProPChosenBasis_finite : Finite sourceData.basis :=
  Finite.of_equiv (Fin r) (freeProCChosenBasisEquivOfBasisCard sourceData hbasis).symm

/-- Actual abelian p-adic coordinates, indexed by the chosen Fox basis. -/
def freeProPChosenAbelianCoordinates : 𝓐 →ₜ* (ULift.{u} (Fin r) → Multiplicative ℤ_[p]) := by
  let : Finite sourceData.basis := freeProPChosenBasis_finite p sourceData hbasis
  exact
    { toFun a i := (freeProPAbelianCoordinates p sourceData a
        (freeProPChosenFoxIndexEquiv p sourceData hbasis i)).down
      map_one' := by
        funext i
        simp only [map_one, Pi.one_apply, ULift.one_down]
      map_mul' a b := by
        funext i
        simp only [map_mul, Pi.mul_apply, ULift.mul_down]
      continuous_toFun := continuous_pi fun i => continuous_uliftDown.comp
        ((continuous_apply (freeProPChosenFoxIndexEquiv p sourceData hbasis i)).comp
          (freeProPAbelianCoordinates p sourceData).continuous) }

/-- The actual metabelian scalar is a group-like element and augments to one. -/
theorem proPCompletedAugmentation_metabelianScalar (g : 𝓜) :
    proPCompletedAugmentation p 𝓐 (freeProPMetabelianFoxScalar p sourceData hbasis g) = 1 :=
  proPCompletedAugmentation_groupLike p 𝓐
    (freeProPMetabelianAbelianProjection p sourceData hbasis g)

/-- Augmenting the actual Fox vector removes its crossed action. -/
def freeProPMetabelianAugmentedFoxHom : 𝓜 →ₜ* (ULift.{u} (Fin r) → Multiplicative ℤ_[p]) where
  toFun g i := Multiplicative.ofAdd (proPCompletedAugmentation p 𝓐 (D g i))
  map_one' := by
    funext i
    apply Multiplicative.ext
    change proPCompletedAugmentation p 𝓐 (D 1 i) = 0
    rw [ScalarCrossedHom.map_one]
    exact map_zero (proPCompletedAugmentation p 𝓐)
  map_mul' g h := by
    funext i
    apply Multiplicative.ext
    change proPCompletedAugmentation p 𝓐 (D (g * h) i) =
      proPCompletedAugmentation p 𝓐 (D g i) + proPCompletedAugmentation p 𝓐 (D h i)
    rw [ScalarCrossedHom.map_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
      proPCompletedAugmentation_metabelianScalar, one_mul]
  continuous_toFun := continuous_pi fun i => continuous_ofAdd.comp
    ((continuous_proPCompletedAugmentation p 𝓐).comp
      ((continuous_apply i).comp (continuous_freeProPMetabelianFoxVector p sourceData hbasis)))

/-- The augmented Fox vector sends every chosen free generator to its standard coordinate. -/
theorem freeProPMetabelianAugmentedFoxHom_generator (i : ULift.{u} (Fin r)) :
    freeProPMetabelianAugmentedFoxHom p sourceData hbasis
      (toMaxSolvQuot sourceData.carrier 2
        (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i)) =
      Pi.mulSingle i (Multiplicative.ofAdd (1 : ℤ_[p])) := by
  funext j
  apply Multiplicative.ext
  change proPCompletedAugmentation p 𝓐
    (D (toMaxSolvQuot sourceData.carrier 2
      (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i)) j) = _
  rw [freeProPMetabelianFoxVector_generator]
  by_cases hji : j = i
  · subst j
    rw [Pi.single_eq_same, Pi.mulSingle_eq_same, map_one, toAdd_ofAdd]
  · rw [Pi.single_eq_of_ne hji, Pi.mulSingle_eq_of_ne hji, map_zero, toAdd_one]

/-- The abelian coordinates of the same chosen generator give the same standard vector. -/
theorem freeProPChosenAbelianCoordinates_projection_generator (i : ULift.{u} (Fin r)) :
    freeProPChosenAbelianCoordinates p sourceData hbasis
      (freeProPMetabelianAbelianProjection p sourceData hbasis
        (toMaxSolvQuot sourceData.carrier 2
          (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i))) =
      Pi.mulSingle i (Multiplicative.ofAdd (1 : ℤ_[p])) := by
  classical
  let : Finite sourceData.basis := freeProPChosenBasis_finite p sourceData hbasis
  funext j
  change (freeProPAbelianCoordinates p sourceData
    (Abelian.TopologicalAbelianization.mk sourceData.carrier
      (sourceData.inclusion (freeProPChosenFoxIndexEquiv p sourceData hbasis i)))
    (freeProPChosenFoxIndexEquiv p sourceData hbasis j)).down = _
  rw [freeProPAbelianCoordinates_basis]
  by_cases hji : j = i
  · subst j
    rw [padicBasisVector, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, ULift.down_up]
  · have hindex : freeProPChosenFoxIndexEquiv p sourceData hbasis j ≠
        freeProPChosenFoxIndexEquiv p sourceData hbasis i :=
      fun h => hji ((freeProPChosenFoxIndexEquiv p sourceData hbasis).injective h)
    rw [padicBasisVector, Pi.mulSingle_eq_of_ne hindex, Pi.mulSingle_eq_of_ne hji,
      ULift.one_down]

/-- Augmented Fox coordinates are precisely the actual abelian p-adic coordinates. -/
theorem freeProPMetabelianAugmentedFoxHom_eq :
    freeProPMetabelianAugmentedFoxHom p sourceData hbasis =
      (freeProPChosenAbelianCoordinates p sourceData hbasis).comp
        (freeProPMetabelianAbelianProjection p sourceData hbasis) := by
  apply Generation.continuousMonoidHom_ext_of_topologicallyGenerates
    (freeProCChosenULiftFamilyOfBasisCard_image_generates_of_surjective sourceData hbasis
      (continuousToMaxSolvQuot sourceData.carrier 2)
      (continuousToMaxSolvQuot_surjective sourceData.carrier 2))
  rintro _ ⟨i, rfl⟩
  exact (freeProPMetabelianAugmentedFoxHom_generator p sourceData hbasis i).trans
    (freeProPChosenAbelianCoordinates_projection_generator p sourceData hbasis i).symm

/-- The coordinate form of the actual Fox augmentation identity. -/
theorem proPCompletedAugmentation_FoxVector (g : 𝓜) (i : ULift.{u} (Fin r)) :
    proPCompletedAugmentation p 𝓐 (D g i) =
      (freeProPChosenAbelianCoordinates p sourceData hbasis
        (freeProPMetabelianAbelianProjection p sourceData hbasis g) i).toAdd :=
  congrArg (fun v : ULift.{u} (Fin r) → Multiplicative ℤ_[p] => (v i).toAdd)
    (DFunLike.congr_fun (freeProPMetabelianAugmentedFoxHom_eq p sourceData hbasis) g)

/-- The existing completed-algebra isomorphism uses the actual Fox index after renaming. -/
def freeProPChosenCompletedPowerSeriesEquiv :
    MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p] ≃+* Λ := by
  let : Finite sourceData.basis := freeProPChosenBasis_finite p sourceData hbasis
  exact (MvPowerSeries.renameEquiv ℤ_[p]
    (freeProPChosenFoxIndexEquiv p sourceData hbasis)).toRingEquiv.trans
      (CompletedGroupAlgebra.freeProPCompletedPowerSeriesEquiv p sourceData)

/-- In the reindexed actual group algebra, augmentation is still the constant coefficient. -/
theorem proPCompletedAugmentation_chosenPowerSeries (f : MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p]) :
    proPCompletedAugmentation p 𝓐 (freeProPChosenCompletedPowerSeriesEquiv p sourceData hbasis f) =
      MvPowerSeries.constantCoeff f := by
  let : Finite sourceData.basis := freeProPChosenBasis_finite p sourceData hbasis
  change proPCompletedAugmentation p 𝓐
    (completedGroupAlgebraPowerSeriesEval 𝓐 p
      (fun i => Abelian.TopologicalAbelianization.mk sourceData.carrier (sourceData.inclusion i))
      (MvPowerSeries.rename (freeProPChosenFoxIndexEquiv p sourceData hbasis) f)) = _
  rw [proPCompletedAugmentation_powerSeriesEval, MvPowerSeries.constantCoeff_rename]

/-- The inverse power-series coordinate map reads augmentation as its constant term. -/
theorem constantCoeff_chosenPowerSeriesInverse (a : Λ) :
    MvPowerSeries.constantCoeff
      ((freeProPChosenCompletedPowerSeriesEquiv p sourceData hbasis).symm a) =
      proPCompletedAugmentation p 𝓐 a := by
  have h := proPCompletedAugmentation_chosenPowerSeries p sourceData hbasis
    ((freeProPChosenCompletedPowerSeriesEquiv p sourceData hbasis).symm a)
  rw [RingEquiv.apply_symm_apply] at h
  exact h.symm

/-- The topological abelianization of a profinite group is totally disconnected. -/
theorem totallyDisconnectedSpace_topologicalAbelianization
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (TopologicalAbelianization G) :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)

attribute [local instance] totallyDisconnectedSpace_topologicalAbelianization

/-- The original abelianization inherits its pro-p basis from the actual free group. -/
theorem freeProPAbelian_hasOpenNormalBasis :
    HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) 𝓐 :=
  HasOpenNormalBasisInClass.of_surjective (FiniteGroupClass.pGroup_formation p)
    sourceData.isEpimorphicallyFree.hasOpenNormalBasisInClass
    (Abelian.TopologicalAbelianization.mkₜ sourceData.carrier)
    (Abelian.TopologicalAbelianization.surjective_mk sourceData.carrier)

/-- The actual abelian p-adic power acts by scalar multiplication on the chosen coordinates. -/
theorem freeProPChosenAbelianCoordinates_padicPower (a : 𝓐) (q : ℤ_[p])
    (i : ULift.{u} (Fin r)) :
    (freeProPChosenAbelianCoordinates p sourceData hbasis
      (padicPowerHom p (freeProPAbelian_hasOpenNormalBasis p sourceData) a
        (Multiplicative.ofAdd q)) i).toAdd =
      q * (freeProPChosenAbelianCoordinates p sourceData hbasis a i).toAdd := by
  let c := freeProPChosenAbelianCoordinates p sourceData hbasis
  let power := padicPowerHom p (freeProPAbelian_hasOpenNormalBasis p sourceData) a
  have heq : (fun z : ℤ_[p] => (c (power (Multiplicative.ofAdd z)) i).toAdd) =
      fun z => z * (c a i).toAdd := by
    apply (PadicInt.denseRange_intCast (p := p)).equalizer
      (continuous_toAdd.comp (((continuous_apply i).comp c.continuous).comp
        (power.continuous.comp continuous_ofAdd)))
      (continuous_id.mul continuous_const)
    funext n
    change (c (padicPowerHom p (freeProPAbelian_hasOpenNormalBasis p sourceData) a
      (Multiplicative.ofAdd (n : ℤ_[p]))) i).toAdd = (n : ℤ_[p]) * (c a i).toAdd
    rw [padicPowerHom_int, map_zpow]
    change n • (c a i).toAdd = (n : ℤ_[p]) * (c a i).toAdd
    rw [zsmul_eq_mul]
  exact congrFun heq q

/-- The actual Fox Jacobian has scalar constant matrix whenever the original
abelian endomorphism is p-adic scalar powering. The matrix condition is proved,
not included as an additional hypothesis. -/
theorem constantCoeff_freeProPMetabelianFoxJacobian
    (η : 𝓜 →ₜ* 𝓜) (q : ℤ_[p])
    (hη : ∀ a : 𝓐, freeProPMetabelianAbelianMap p sourceData hbasis η a =
      padicPowerHom p (freeProPAbelian_hasOpenNormalBasis p sourceData) a
        (Multiplicative.ofAdd q))
    (i j : ULift.{u} (Fin r)) :
    MvPowerSeries.constantCoeff
      ((freeProPChosenCompletedPowerSeriesEquiv p sourceData hbasis).symm
        (D (η (toMaxSolvQuot sourceData.carrier 2
          (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i))) j)) =
      if i = j then q else 0 := by
  rw [constantCoeff_chosenPowerSeriesInverse, proPCompletedAugmentation_FoxVector,
    ← freeProPMetabelianAbelianMap_projection, hη,
    freeProPChosenAbelianCoordinates_padicPower]
  have hb := congrArg (fun v : ULift.{u} (Fin r) → Multiplicative ℤ_[p] => (v j).toAdd)
    (freeProPChosenAbelianCoordinates_projection_generator p sourceData hbasis i)
  rw [hb]
  by_cases hij : i = j
  · subst j
    rw [Pi.mulSingle_eq_same, toAdd_ofAdd, mul_one, ite_eq_left rfl]
  · rw [Pi.mulSingle_eq_of_ne (Ne.symm hij), toAdd_one, mul_zero, ite_eq_right hij]

end CrowellExactSequence
