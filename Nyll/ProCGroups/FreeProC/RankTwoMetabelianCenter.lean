/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.RankTwoMetabelianDerivedBasis
public import Nyll.ProCGroups.FreeProC.DerivedCyclicCoordinates

/-! # The center of the full free rank-two metabelian group -/

@[expose] public section

noncomputable section

open FoxDifferential CrowellExactSequence
open ProCGroups ProCGroups.ProC ProCGroups.FreeProC ProCGroups.Abelian ProCGroups.Completion
open scoped commutatorElement

namespace FoxDifferential

universe u

/-- A profinite element is detected by its full completed group-like coordinates. -/
theorem zcGroupLike_allFinite_injective {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H] :
    Function.Injective (zcGroupLike FiniteGroupClass.allFinite H) := by
  intro x y hxy
  have hH : HasOpenNormalBasisInClass FiniteGroupClass.allFinite H :=
    hasOpenNormalBasisInClass_allFinite
  apply hH.eq_of_forall_openNormalSubgroupInClass_quotient_eq
  intro U
  let i : ZCCompletedGroupAlgebraIndex FiniteGroupClass.allFinite H :=
    (ProCIntegerIndex.ofAllFiniteModulus 2 (by decide), OrderDual.toDual U)
  have he := congrArg (zcCompletedGroupAlgebraProjection FiniteGroupClass.allFinite H i) hxy
  rw [zcCompletedGroupAlgebraProjection_groupLike,
    zcCompletedGroupAlgebraProjection_groupLike] at he
  let : Nontrivial (ModNCompletedCoeff i.1.modulus) := inferInstanceAs (Nontrivial (ZMod 2))
  exact MonoidAlgebra.of_injective he

end FoxDifferential

namespace ProCGroups.FreeProC

universe u

local notation "C" => FiniteGroupClass.allFinite

variable (D : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u} C)
variable (hr : Cardinal.mk D.basis = 2)

local notation "F" => D.carrier
local notation "H" => TopologicalAbelianization F
local notation "M" => FullMetabelianQuotient F
local notation "p" => fullMetabelianAbelianProjection F
local notation "q" => fullMetabelianMk F
local notation "μ" => freeProCChosenULiftFamilyOfBasisCard D hr
local notation "x" => q (μ (ULift.up 0))
local notation "y" => q (μ (ULift.up 1))

include hr in
/-- The actual full free metabelian quotient in rank two is center-free. -/
theorem center_eq_bot_rankTwoMetabelian :
    Subgroup.center M = ⊥ := by
  let : TotallyDisconnectedSpace H := totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator F) (Subgroup.isClosed_closedCommutator F)
  obtain ⟨E, _, _, hγ, hAct⟩ := exists_rankTwoMetabelianDerivedBasis D hr
  let k := kernelCommutator (p).toMonoidHom x y
  have hk : E (Additive.ofMul k) = 1 := hγ k rfl
  apply le_antisymm _ bot_le
  intro g hg
  have hg' := Subgroup.mem_center_iff.mp hg
  have hkconj : MulAut.conjNormal g k = k := by
    apply Subtype.ext
    change g * (k : M) * g⁻¹ = k
    rw [← hg' k, mul_inv_cancel_right]
  have hgp : p g = 1 := by
    apply zcGroupLike_allFinite_injective
    have h := hAct g k
    rw [hkconj, hk, mul_one] at h
    rw [map_one]
    exact h.symm
  let z : (p).toMonoidHom.ker := ⟨g, hgp⟩
  have hzconj : MulAut.conjNormal x z = z := by
    apply Subtype.ext
    change x * g * x⁻¹ = g
    rw [hg' x, mul_inv_cancel_right]
  have hzero : (zcGroupLike C H (p x) - 1) * E (Additive.ofMul z) = 0 := by
    rw [sub_mul, one_mul, ← hAct x z, hzconj, sub_self]
  obtain ⟨e, he⟩ :=
    exists_freeProfiniteAbelianizationCoordinates (isFreeProfiniteChosenFamilyOfBasisCard D hr)
  have hz₀ : E (Additive.ofMul z) = 0 :=
    zcGroupLike_sub_one_mul_eq_zero_of_profiniteIntegerCharacter (p x)
      (profiniteIntegerCoordinate e (ULift.up 0))
      (profiniteIntegerCoordinate_apply_basis e (he (ULift.up 0))) _ hzero
  have hz₁ : Additive.ofMul z = 0 := E.injective (hz₀.trans (map_zero E).symm)
  exact Subgroup.mem_bot.mpr (congrArg (fun t : Additive (p).toMonoidHom.ker => (t.toMul : M)) hz₁)

end ProCGroups.FreeProC
