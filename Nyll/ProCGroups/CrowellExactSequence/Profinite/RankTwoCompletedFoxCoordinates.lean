/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CrowellExactSequence.Profinite.ChosenCompletedFoxCoordinates
public import Nyll.ProCGroups.CompletedGroupAlgebra.CompletedPowerSeriesEvaluation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-! # The completed Fox coordinates for a rank-two source -/

@[expose] public section

noncomputable section

open FoxDifferential
open ProCGroups ProCGroups.ProC ProCGroups.FreeProC ProCGroups.Abelian
open scoped commutatorElement

namespace CrowellExactSequence

universe u

local notation "C" => FiniteGroupClass.allFinite

/-- The unrestricted class of finite groups satisfies the full formation axioms. -/
theorem allFinite_fullFormation : FiniteGroupClass.FullFormation (C : FiniteGroupClass.{u}) :=
  ⟨⟨FiniteGroupClass.allFinite_formation, FiniteGroupClass.allFinite_normalSubgroupClosed,
    FiniteGroupClass.allFinite_extensionClosed⟩, FiniteGroupClass.allFinite_subgroupClosed⟩
local notation "i₀" => (ULift.up (0 : Fin 2))
local notation "i₁" => (ULift.up (1 : Fin 2))

variable {H : Type u} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]

variable (D : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u} C)
  (hr : Cardinal.mk D.basis = 2) (ψ : D.carrier →ₜ* H) (hψ : Function.Surjective ψ)

local notation "family" => freeProCChosenULiftFamilyOfBasisCard D hr
local notation "A" => ZCCompletedGroupAlgebra C H
local notation "δ" => chosenCompletedFoxDifferential allFinite_fullFormation D hr ψ hψ

/-- The head of the exact sequence on a literal kernel representative. -/
theorem profiniteRankTwoFoxHead_mk (k : ProfiniteKernelSubgroup ψ) :
    (profiniteSeparatedBlanchfieldLyndonFinLinearSequence allFinite_fullFormation
      D hr ψ hψ).head (Additive.ofMul (TopologicalAbelianization.mk _ k)) =
      fun i => δ (k : D.carrier) (ULift.up i) :=
  rfl

/-- The middle of the exact sequence in concrete two-coordinate form. -/
theorem profiniteRankTwoFoxMiddle_apply (v : Fin 2 → A) :
    (profiniteSeparatedBlanchfieldLyndonFinLinearSequence allFinite_fullFormation
      D hr ψ hψ).middle v =
      (zcGroupLike C H (ψ (family i₀)) - 1) * v 0 +
        (zcGroupLike C H (ψ (family i₁)) - 1) * v 1 := by
  change (∑ i : ULift.{u} (Fin 2), v i.down •
    presentedCompletedDifferentialBoundaryProCInteger C ψ (family i)) = _
  rw [← (finULiftEquiv 2).sum_comp]
  simp only [Fin.sum_univ_two, finULiftEquiv, Equiv.coe_fn_mk,
    presentedCompletedDifferentialBoundaryProCInteger, zcCompletedGroupAlgebraBoundary,
    ContinuousMonoidHom.coe_toMonoidHom, smul_eq_mul]
  change v 0 * (zcGroupLike C H (ψ (family i₀)) - 1) +
    v 1 * (zcGroupLike C H (ψ (family i₁)) - 1) = _
  ring

/-- Conjugating a kernel element translates its Fox coordinates by its abelian label. -/
theorem chosenCompletedFoxDifferential_conj_kernel (g : D.carrier)
    (k : ProfiniteKernelSubgroup ψ) :
    δ (g * k * g⁻¹) = zcGroupLike C H (ψ g) • δ (k : D.carrier) := by
  have hk : ψ k = 1 := k.property
  have hconj : ψ (g * k * g⁻¹) = 1 := by
    simp only [map_mul, hk, mul_one, map_inv, mul_inv_cancel]
  rw [ScalarCrossedHom.map_conj]
  change δ g + zcGroupLike C H (ψ g) • δ k -
    zcGroupLike C H (ψ (g * k * g⁻¹)) • δ g = _
  rw [hconj, map_one, one_smul, add_sub_cancel_left]

/-- The standard commutator has the two Koszul coordinates. -/
theorem chosenCompletedFoxDifferential_basis_commutator :
    δ ⁅family i₀, family i₁⁆ =
      fun i => if i = i₀ then 1 - zcGroupLike C H (ψ (family i₁))
        else zcGroupLike C H (ψ (family i₀)) - 1 := by
  classical
  have hconj : ψ (family i₀ * family i₁ * (family i₀)⁻¹) = ψ (family i₁) := by
    rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
  have hcomm : ψ ⁅family i₀, family i₁⁆ = 1 := by
    rw [map_commutatorElement]
    exact (Commute.all _ _).commutator_eq
  rw [ScalarCrossedHom.map_commutator, chosenCompletedFoxDifferential_generator,
    chosenCompletedFoxDifferential_generator]
  change Pi.single i₀ (1 : A) +
    zcGroupLike C H (ψ (family i₀)) • Pi.single i₁ (1 : A) -
    zcGroupLike C H (ψ (family i₀ * family i₁ * (family i₀)⁻¹)) • Pi.single i₀ (1 : A) -
    zcGroupLike C H (ψ ⁅family i₀, family i₁⁆) • Pi.single i₁ (1 : A) = _
  rw [hconj, hcomm, map_one, one_smul]
  have hne : (i₀ : ULift.{u} (Fin 2)) ≠ i₁ := by decide
  funext i
  rcases i with ⟨i⟩
  have hi : ∀ j : Fin 2, j = 0 ∨ j = 1 := Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr rfl⟩
  rcases hi i with rfl | rfl
  · rw [ite_eq_left rfl]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hne, smul_eq_mul, mul_zero, add_zero, mul_one, sub_zero]
  · rw [ite_eq_right hne.symm]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hne.symm, smul_eq_mul, mul_zero, zero_add, sub_zero, mul_one]

end CrowellExactSequence
