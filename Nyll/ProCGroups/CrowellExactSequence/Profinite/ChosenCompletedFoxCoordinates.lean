/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CrowellExactSequence.Profinite.MainTheorem

/-! # The chosen finite profinite Fox coordinate differential -/

@[expose] public section

noncomputable section

open FoxDifferential
open ProCGroups ProCGroups.ProC ProCGroups.FreeProC
open scoped commutatorElement

namespace CrowellExactSequence

universe u

variable {C : FiniteGroupClass.{u}} [FiniteGroupClass.ContainsTrivialQuotients C]
variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]

/-- The separated differential read in the chosen finite Fox basis. -/
def chosenCompletedFoxDifferential
    (hC : FiniteGroupClass.FullFormation C)
    (D : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u} C)
    {r : ℕ} (hr : Cardinal.mk D.basis = r)
    (ψ : D.carrier →ₜ* H) (hψ : Function.Surjective ψ) :
    ScalarCrossedHom (zcCompletedGroupAlgebraScalar C ψ.toMonoidHom)
      (ZCFreeFoxCoordinates C (X := ULift.{u} (Fin r)) (H := H)) :=
  (zcSeparatedUniversalDifferential C ψ.toMonoidHom).mapLinear
    (freeProCChosenULift_sepCoordinateEquiv hC D hr ψ hψ).toLinearMap

/-- The chosen differential takes the prescribed coordinate basis values. -/
theorem chosenCompletedFoxDifferential_generator
    (hC : FiniteGroupClass.FullFormation C)
    (D : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u} C)
    {r : ℕ} (hr : Cardinal.mk D.basis = r)
    (ψ : D.carrier →ₜ* H) (hψ : Function.Surjective ψ) (i : ULift.{u} (Fin r)) :
    chosenCompletedFoxDifferential hC D hr ψ hψ (freeProCChosenULiftFamilyOfBasisCard D hr i) =
      Pi.single i 1 := by
  change freeProCChosenULift_sepCoordinateMap hC D hr ψ hψ
    (zcSeparatedUniversalDifferential C ψ.toMonoidHom
      (freeProCChosenULiftFamilyOfBasisCard D hr i)) = _
  rw [freeProCChosenULift_sepCoordinateMap_universal,
    freeProCZCCompletedFoxDerivativeVectorViaClosedGenerated_generator]

/-- Continuity of the chosen differential in the finite inverse-limit topology. -/
theorem continuous_chosenCompletedFoxDifferential
    (hC : FiniteGroupClass.FullFormation C)
    (D : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u} C)
    {r : ℕ} (hr : Cardinal.mk D.basis = r)
    (ψ : D.carrier →ₜ* H) (hψ : Function.Surjective ψ) :
    Continuous (chosenCompletedFoxDifferential hC D hr ψ hψ) := by
  let μ := freeProCChosenULiftFamilyOfBasisCard D hr
  let hμ := freeProCChosenULiftFamilyOfBasisCard_isEpimorphicallyFree D hr
  let φ := fun i => ψ (μ i)
  let htarget := freeProCClosedGeneratedTarget_proC_of_surjective (hC := hC) D hr ψ hψ
  let hφ := freeProCZCFoxSemiClosedGenGenerator_convergesToOneAlongOpenSubgroups_of_finite
    (C := C) φ
  have heq : (chosenCompletedFoxDifferential hC D hr ψ hψ :
      D.carrier → ZCFreeFoxCoordinates C (X := ULift.{u} (Fin r)) (H := H)) =
      freeProCZCCompletedFoxDerivativeVectorViaClosedGenerated hμ φ htarget hφ := by
    funext g
    exact freeProCChosenULift_sepCoordinateMap_universal hC D hr ψ hψ g
  rw [heq]
  exact continuous_freeProCZCCompletedFoxDerivativeVectorViaClosedGenerated
    (ULift.{u} (Fin r)) H hμ φ htarget hφ

end CrowellExactSequence
