/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.RankTwoMetabelianPeripheral
public import Nyll.ProCGroups.FreeProC.PeripheralNormalGenerator

/-! # Peripheral IA rigidity for any generator of the closed derived normal subgroup -/

@[expose] public section

noncomputable section

open FoxDifferential CrowellExactSequence
open ProCGroups ProCGroups.ProC ProCGroups.FreeProC ProCGroups.Abelian
open scoped commutatorElement

namespace ProCGroups.FreeProC

universe u

local notation "C" => FiniteGroupClass.allFinite
local notation "i₀" => (ULift.up (0 : Fin 2))
local notation "i₁" => (ULift.up (1 : Fin 2))

variable (D : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u} C)
variable (hr : Cardinal.mk D.basis = 2)

local notation "F" => D.carrier
local notation "H" => TopologicalAbelianization F
local notation "M" => FullMetabelianQuotient F
local notation "p" => fullMetabelianAbelianProjection F
local notation "q" => fullMetabelianMk F
local notation "μ" => freeProCChosenULiftFamilyOfBasisCard D hr
local notation "x" => q (μ i₀)
local notation "y" => q (μ i₁)

include hr in
/-- Any closed normal generator of the derived kernel can serve as the peripheral element
in rank-two free profinite metabelian IA rigidity. -/
theorem exists_conjugation_of_rankTwoMetabelianIA_of_normalGenerator
    (γ : (p).toMonoidHom.ker)
    (hγ : (Subgroup.normalClosure ({(γ : M)} : Set M)).topologicalClosure = (p).toMonoidHom.ker)
    (f : M →ₜ* M) (hf : ∀ g, p (f g) = p g)
    (hperiph : f γ ∈ (Subgroup.zpowers (γ : M)).topologicalClosure) :
    ∃ k : (p).toMonoidHom.ker, ∀ g, f g = (k : M) * g * (k : M)⁻¹ := by
  obtain ⟨E, hE, hE', hcomm, hAct⟩ := exists_rankTwoMetabelianDerivedBasis D hr
  let c := zcCompletedGroupAlgebraCoeffMap C H
  let ε := zcCompletedGroupAlgebraAugmentation C H
  obtain ⟨z, hz⟩ := exists_scalar_on_derivedKernel_of_peripheralIA p (zcGroupLike C H) E hE hE'
    hAct c (continuous_zcCompletedGroupAlgebraCoeffMap C H) γ hγ f hf hperiph
  let k := kernelCommutator (p).toMonoidHom x y
  let k' := kernelCommutator (p).toMonoidHom (f x) (f y)
  have hk : E (Additive.ofMul k) = 1 := hcomm k rfl
  have hfk : k' = ⟨f k, (hf k).trans k.property⟩ := by
    apply Subtype.ext
    exact (map_commutatorElement f.toMonoidHom x y).symm
  have hzk : E (Additive.ofMul k') = c z := by
    rw [hfk, hz k, hk, mul_one]
  have hz₁ : z = 1 := by
    have ha := augment_commutator_coordinate_of_IA (p).toMonoidHom (zcGroupLike C H) E
      hAct ε (zcCompletedGroupAlgebraAugmentation_groupLike C H) f.toMonoidHom hf x y
    change ε (E (Additive.ofMul k')) = ε (E (Additive.ofMul k)) at ha
    rw [hzk, hk, map_one] at ha
    rw [← zcCompletedGroupAlgebraAugmentation_coeffMap C H z]
    exact ha
  have hfixed : f ⁅x, y⁆ = ⁅x, y⁆ := by
    rw [map_commutatorElement]
    have he : E (Additive.ofMul k') = E (Additive.ofMul k) := by
      rw [hzk, hz₁, map_one, hk]
    exact congrArg (fun w : Additive (p).toMonoidHom.ker => (w.toMul : M)) (E.injective he)
  apply exists_conjugation_of_rankTwoMetabelianPeripheralIA D hr f hf
  rw [hfixed]
  exact (Subgroup.zpowers ⁅x, y⁆).le_topologicalClosure (Subgroup.mem_zpowers ⁅x, y⁆)

end ProCGroups.FreeProC
