/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.RankTwoMetabelianPeripheral
public import Nyll.ProCGroups.FreeProC.RankTwoMetabelianCenter
public import Nyll.ProCGroups.Abelian.PeripheralIAMarking

/-! # The rank-two peripheral stabilizer on the second closed derived quotient -/

@[expose] public section

noncomputable section

open CrowellExactSequence
open ProCGroups ProCGroups.FreeProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients
open scoped commutatorElement

namespace ProCGroups.FreeProC

universe u

variable (D : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u} FiniteGroupClass.allFinite)
variable (hr : Cardinal.mk D.basis = 2)

local notation "F" => D.carrier
local notation "M" => FullMetabelianQuotient F
local notation "N" => MaxSolvQuot F 2
local notation "p" => fullMetabelianAbelianProjection F
local notation "q" => fullMetabelianMk F
local notation "q₂" => continuousToMaxSolvQuot F 2
local notation "μ" => freeProCChosenULiftFamilyOfBasisCard D hr

/-- The closed cyclic subgroup of the chosen commutator in the full second derived quotient. -/
def rankTwoMaxSolvPeripheral : Subgroup N :=
  (Subgroup.zpowers ⁅q₂ (μ (ULift.up 0)), q₂ (μ (ULift.up 1))⁆).topologicalClosure

include hr in
/-- The full second derived quotient of a rank-two free profinite group is center-free. -/
theorem center_eq_bot_rankTwoMaxSolv :
    Subgroup.center N = ⊥ := by
  obtain ⟨e, _⟩ := exists_fullMetabelianQuotientEquivMaxSolv F
  rw [← Subgroup.map_center_eq e.toMulEquiv, center_eq_bot_rankTwoMetabelian D hr, Subgroup.map_bot]

/-- The peripheral IA kernel on the actual second derived quotient consists of inner
automorphisms. -/
theorem exists_conjugation_of_rankTwoMaxSolvPeripheralIA
    (f : N ≃ₜ* N)
    (hf : (rankTwoMaxSolvPeripheral D hr).map f.toMulEquiv.toMonoidHom =
      rankTwoMaxSolvPeripheral D hr)
    (hAb : ∀ z : N, TopologicalAbelianization.mk _ (f z) = TopologicalAbelianization.mk _ z) :
    ∃ k : N, ∀ z, f z = k * z * k⁻¹ := by
  let w := ⁅q (μ (ULift.up 0)), q (μ (ULift.up 1))⁆
  let I := (Subgroup.zpowers w).topologicalClosure
  obtain ⟨e, he⟩ := exists_fullMetabelianQuotientEquivMaxSolv F
  have hw : e w = ⁅q₂ (μ (ULift.up 0)), q₂ (μ (ULift.up 1))⁆ := by
    change e ⁅q (μ (ULift.up 0)), q (μ (ULift.up 1))⁆ = _
    rw [map_commutatorElement, he, he]
    rfl
  have heI : I.map e.toMulEquiv.toMonoidHom = rankTwoMaxSolvPeripheral D hr := by
    change (Subgroup.zpowers w).topologicalClosure.map e.toMulEquiv.toMonoidHom = _
    rw [Subgroup.map_topologicalClosure_eq_of_continuousMulEquiv e, MonoidHom.map_zpowers]
    change (Subgroup.zpowers (e w)).topologicalClosure = _
    rw [hw]
    rfl
  refine exists_peripheralIA_conjugation_of_marking I (rankTwoMaxSolvPeripheral D hr) e heI
    ?_ f hf hAb
  intro d hd hdAb
  have hAb' (z : M) : p (d z) = p z := by
    let l := TopologicalAbelianization.lift p
    exact congrArg l (hdAb z)
  have hPer : d w ∈ I := by
    rw [← hd]
    exact ⟨w, (Subgroup.zpowers w).le_topologicalClosure (Subgroup.mem_zpowers w), rfl⟩
  obtain ⟨k, hk⟩ := exists_conjugation_of_rankTwoMetabelianPeripheralIA D hr
    (ContinuousMonoidHom.ofClass d) hAb' hPer
  exact ⟨k, hk⟩

end ProCGroups.FreeProC
