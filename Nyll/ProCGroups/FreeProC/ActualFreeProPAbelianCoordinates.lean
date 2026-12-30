/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.ProCGroups.CrowellExactSequence.Applications.ActualFreeProPBasisRigidity
public import Nyll.ProCGroups.FreeProC.ProPChosenCoordinateInjectivity
public import Nyll.ProCGroups.Abelian.AbelianProPModule
public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.PrimitiveLineIntersection
public import Mathlib.Algebra.NoZeroSMulDivisors.Pi

/-! # Actual free-basis coordinates are integral linear coordinates

These maps retain the original abelianization and its canonical p-adic action.
Their injectivity proves torsion-freeness; evaluation at a marked generator
supplies a coordinate retraction witnessing that its line is primitive.
-/

@[expose] public section
noncomputable section

namespace ProCGroups.FreeProC

open ProCGroups.ProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients

universe u
variable {p : ℕ} [Fact p.Prime]
variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
variable [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
variable {I : Type u} [Finite I] {μ : I → P}
variable (hμ : IsEpimorphicallyFreeProCGroupOnConvergingSet
  (C := FiniteGroupClass.pGroup p) I P μ)

local notation "S" => actualFreeProPBasisData hμ
local notation "A" => TopologicalAbelianization P
local notation "hA" => abelianization_hasPGroupOpenNormalBasis P p hμ.hasOpenNormalBasisInClass

local instance actualFreeAbelianTDS : TotallyDisconnectedSpace A :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator P) (Subgroup.isClosed_closedCommutator P)

/-- Original free-basis coordinates are linear for the actual p-adic action. -/
def actualFreeProPAbelianCoordinatesLinear :
    let : Module ℤ_[p] (Additive A) := abelianProPModule p hA
    Additive A →ₗ[ℤ_[p]] (I → ℤ_[p]) := by
  intro moduleA
  exact
    { toFun a i := (freeProPAbelianCoordinates p S a.toMul i).down.toAdd
      map_add' a b := by
        funext i
        change (freeProPAbelianCoordinates p S (a.toMul * b.toMul) i).down.toAdd = _
        rw [map_mul]
        rfl
      map_smul' a g := by
        funext i
        exact continuous_coordinate_padic_smul p hA (freeProPAbelianCoordinates p S) a g i }

/-- Faithfulness is inherited from the original continuous free-basis coordinates. -/
theorem actualFreeProPAbelianCoordinatesLinear_injective :
    Function.Injective (actualFreeProPAbelianCoordinatesLinear hμ) := by
  intro a b hab
  apply Additive.toMul.injective
  apply freeProPAbelianCoordinates_injective p S
  funext i
  apply ULift.ext
  apply Multiplicative.ext
  exact congrFun hab i

/-- The actual free pro-p abelianization is torsion-free for its canonical p-adic action. -/
theorem actualFreeProPAbelian_noZeroSMulDivisors :
    let : Module ℤ_[p] (Additive A) := abelianProPModule p hA
    NoZeroSMulDivisors ℤ_[p] (Additive A) := by
  intro moduleA
  exact Function.Injective.noZeroSMulDivisors
    (actualFreeProPAbelianCoordinatesLinear hμ)
    (actualFreeProPAbelianCoordinatesLinear_injective hμ)
    (map_zero _) (fun a g => map_smul _ a g)

/-- Evaluation at an actual basis coordinate is a linear functional on the original group. -/
def actualFreeProPAbelianCoordinate (i : I) :
    let : Module ℤ_[p] (Additive A) := abelianProPModule p hA
    Additive A →ₗ[ℤ_[p]] ℤ_[p] := by
  intro moduleA
  exact (LinearMap.proj i).comp (actualFreeProPAbelianCoordinatesLinear hμ)

/-- The marked basis element has coordinate one, supplying its primitive-line retraction. -/
theorem actualFreeProPAbelianCoordinate_basis (i : I) :
    actualFreeProPAbelianCoordinate hμ i
      (Additive.ofMul (TopologicalAbelianization.mk P (μ i))) = 1 := by
  classical
  change (freeProPAbelianCoordinates p S (TopologicalAbelianization.mk P (μ i)) i).down.toAdd = 1
  rw [freeProPAbelianCoordinates_basis]
  simp only [padicBasisVector, Pi.mulSingle_eq_same]
  rfl

end ProCGroups.FreeProC
