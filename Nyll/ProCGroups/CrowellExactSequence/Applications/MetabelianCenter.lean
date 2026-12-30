/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.CompletedPowerSeriesIsomorphism
public import Nyll.ProCGroups.FoxDifferential.Common.MagnusCentralizer
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.Algebra.Ring.Hom.InjSurj

/-!
# Applying the existing Fox centralizer criterion to the actual free pro-p quotient

Two basis directions and a faithful Fox representation detect a central element. The
completed algebra supplies the required domain and coordinate hypotheses.
-/

@[expose] public section

noncomputable section

namespace CrowellExactSequence

open FoxDifferential ProCGroups ProCGroups.ProC
open ProCGroups.FiniteStepSolvableQuotients CompletedGroupAlgebra

universe u

variable (p : ℕ) [Fact (Nat.Prime p)]
variable (sourceData : FreeProC.EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u}
  (FiniteGroupClass.pGroup p))

local notation "Λ" => ZCCompletedGroupAlgebra (FiniteGroupClass.pGroup p)
  (TopologicalAbelianization sourceData.carrier)
local notation "𝓜" => MaxSolvQuot sourceData.carrier 2

/-- The actual completed Fox coefficient algebra is a domain, by the proved power-series iso. -/
theorem isDomain_freeProPCompletedGroupAlgebra [Finite sourceData.basis] : IsDomain Λ := by
  let : IsDomain (MvPowerSeries sourceData.basis ℤ_[p]) := NoZeroDivisors.to_isDomain _
  exact Function.Injective.isDomain (freeProPCompletedPowerSeriesEquiv p sourceData).symm.toRingHom
    (freeProPCompletedPowerSeriesEquiv p sourceData).symm.injective

variable {r : ℕ} (hbasis : Cardinal.mk sourceData.basis = r)

/-- The actual scalar of each chosen free generator differs from one. -/
theorem freeProPMetabelianFoxScalar_generator_ne_one (i : ULift.{u} (Fin r)) :
    freeProPMetabelianFoxScalar p sourceData hbasis
      (toMaxSolvQuot sourceData.carrier 2
        (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i)) ≠ 1 := by
  classical
  let eb := freeProCChosenBasisEquivOfBasisCard sourceData hbasis
  let : Fintype sourceData.basis := Fintype.ofEquiv (Fin r) eb.symm
  let b := eb.symm i.down
  let e := freeProPCompletedPowerSeriesEquiv p sourceData
  have hx : (MvPowerSeries.X b : MvPowerSeries sourceData.basis ℤ_[p]) ≠ 0 := by
    intro h
    have hc := congrArg (MvPowerSeries.coeff (Finsupp.single b 1)) h
    rw [MvPowerSeries.coeff_index_single_self_X, map_zero] at hc
    exact one_ne_zero hc
  intro h
  apply hx
  apply e.injective
  rw [map_zero]
  change completedGroupAlgebraPowerSeriesEval (TopologicalAbelianization sourceData.carrier)
    p (fun j => Abelian.TopologicalAbelianization.mk sourceData.carrier
      (sourceData.inclusion j)) (MvPowerSeries.X b) = 0
  rw [completedGroupAlgebraPowerSeriesEval_X]
  change freeProPMetabelianFoxScalar p sourceData hbasis
    (toMaxSolvQuot sourceData.carrier 2
      (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i)) - 1 = 0
  rw [h, sub_self]

include hbasis in
/-- Rank at least two makes the actual free pro-p metabelian quotient center-free.
This is an application of the pre-existing separating-coordinate Fox criterion. -/
theorem center_eq_bot_freeProPMetabelian (hr : 2 ≤ r) : Subgroup.center 𝓜 = ⊥ := by
  classical
  let eb := freeProCChosenBasisEquivOfBasisCard sourceData hbasis
  let : Fintype sourceData.basis := Fintype.ofEquiv (Fin r) eb.symm
  let : IsDomain Λ := isDomain_freeProPCompletedGroupAlgebra p sourceData
  let i : ULift.{u} (Fin r) := ULift.up ⟨0, Nat.zero_lt_of_lt (show 1 < r from hr)⟩
  let j : ULift.{u} (Fin r) := ULift.up ⟨1, hr⟩
  have hij : i ≠ j := by
    intro h
    exact Nat.zero_ne_one (congrArg (fun k : ULift.{u} (Fin r) => k.down.val) h)
  apply le_antisymm ?_ bot_le
  intro c hc
  change c = 1
  apply eq_one_of_commute_of_scalarCrossedHom_separating_coordinate
    (freeProPMetabelianFoxScalar p sourceData hbasis)
    (freeProPMetabelianFoxVector p sourceData hbasis)
    (freeProPMetabelianFoxVector_faithful p sourceData hbasis)
    (LinearMap.proj j)
    (toMaxSolvQuot sourceData.carrier 2
      (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i))
    (toMaxSolvQuot sourceData.carrier 2
      (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis j))
    (freeProPMetabelianFoxScalar_generator_ne_one p sourceData hbasis i)
  · rw [freeProPMetabelianFoxVector_generator]
    change (Pi.single i (1 : Λ) : ULift.{u} (Fin r) → Λ) j = 0
    exact Pi.single_eq_of_ne (M := fun _ : ULift.{u} (Fin r) => Λ) hij.symm 1
  · rw [freeProPMetabelianFoxVector_generator]
    change (Pi.single j (1 : Λ) : ULift.{u} (Fin r) → Λ) j = 1
    exact Pi.single_eq_same (M := fun _ : ULift.{u} (Fin r) => Λ) j 1
  · exact ((Subgroup.mem_center_iff.mp hc) _).symm
  · exact ((Subgroup.mem_center_iff.mp hc) _).symm

end CrowellExactSequence
