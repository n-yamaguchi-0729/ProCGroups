/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.MixedPadicCharacters
public import Nyll.ProCGroups.Abelian.TopologicalAbelianizationFunctoriality

/-!
# Independence of arithmetic lifts on cover characters

Conjugation on the full topological abelianization already factors through the
arithmetic quotient. Applying its universal property proves that any two lifts
of the same arithmetic element act identically on continuous abelian characters.
The integral linear statement applies in particular to Frobenius lifts in an
actual arithmetic cover subgroup and its literal geometric kernel.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

universe u v w

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
variable {Γ : Type v} [Group Γ]

/-- Two lifts of the same arithmetic element give the same pullback of every
continuous character of the actual geometric kernel. -/
theorem character_conjugation_eq_of_projection_eq
    (π : P →* Γ) {a b : P} (hab : π a = π b)
    {A : Type w} [CommGroup A] [TopologicalSpace A] [T1Space A]
    (χ : π.ker →ₜ* A) :
    χ.comp (ContinuousMonoidHom.toContinuousMonoidHom
      (Subgroup.conjNormalContinuousMulEquiv π.ker a)) =
      χ.comp (ContinuousMonoidHom.toContinuousMonoidHom
        (Subgroup.conjNormalContinuousMulEquiv π.ker b)) := by
  have hclass : (a : P ⧸ π.ker) = (b : P ⧸ π.ker) := by
    apply QuotientGroup.eq.mpr
    change π (a⁻¹ * b) = 1
    rw [map_mul, map_inv, hab, inv_mul_cancel]
  apply ContinuousMonoidHom.ext
  intro x
  have hAb := congrArg
    (fun q : P ⧸ π.ker => quotientConjugationTopologicalAbelianizationMap π.ker q
      (TopologicalAbelianization.mk π.ker x)) hclass
  change TopologicalAbelianization.mk π.ker ((MulAut.conjNormal a) x) =
    TopologicalAbelianization.mk π.ker ((MulAut.conjNormal b) x) at hAb
  exact congrArg (TopologicalAbelianization.lift χ) hAb

/-- The integral p-adic character operator depends only on the arithmetic image
of a chosen lift, with the same pointwise module structures as mixed descent. -/
theorem padicCharacterPullback_conjugation_eq_of_projection_eq
    (p : ℕ) [Fact p.Prime] (π : P →* Γ) {a b : P} (hab : π a = π b) :
    padicCharacterPullback p (ContinuousMonoidHom.toContinuousMonoidHom
      (Subgroup.conjNormalContinuousMulEquiv π.ker a)) =
      padicCharacterPullback p (ContinuousMonoidHom.toContinuousMonoidHom
        (Subgroup.conjNormalContinuousMulEquiv π.ker b)) := by
  let : Module ℤ_[p] (Additive (π.ker →ₜ* Multiplicative ℤ_[p])) :=
    padicCharacterModule p π.ker
  apply LinearMap.ext
  intro χ
  exact character_conjugation_eq_of_projection_eq π hab χ.toMul

end ProCGroups.Abelian
