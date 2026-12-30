/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.ProCGroups.ProC.MaximalQuotients.ArithmeticProPQuotient
public import Nyll.ProCGroups.ProC.InverseLimits.FiniteQuotients
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.Commutators.Basic

/-!
# Actual finite cyclic characters on the arithmetic pro-p metabelian quotient

An original continuous character with finite p-power exponent kills the geometric pro-p
residual core. Its commutative target then kills the second geometric derived subgroup. Thus
the original cyclic cover character really descends to the arithmetic geometrically pro-p
metabelian quotient.
-/

@[expose] public section
noncomputable section

namespace ProCGroups.ProC

open FiniteStepSolvableQuotients Abelian.MixedAbelianProSigma

universe u v

variable (p : ℕ) [Fact p.Prime]
variable {P C : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
variable [CommGroup C] [TopologicalSpace C] [DiscreteTopology C] [Finite C]

/-- A finite p-power character on the original group descends through geometric pro-p reduction. -/
def arithmeticProPFiniteCharacter (D : Subgroup P) [D.Normal] [CompactSpace D]
    (n : ℕ) (χ : P →ₜ* C) (hpow : ∀ z : C, z ^ (p ^ n) = 1) :
    ArithmeticProPQuotient p D →ₜ* C := by
  let χD : D →ₜ* C := χ.comp
    { toMonoidHom := D.subtype
      continuous_toFun := continuous_subtypeVal }
  have hC : FiniteGroupClass.pGroup p C :=
    ⟨inferInstance, isPGroup_iff_pow_pow_eq_one.mpr (fun z => ⟨n, hpow z⟩)⟩
  have hbasis : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) C :=
    HasOpenNormalBasisInClass.of_finite_discrete
      (FiniteGroupClass.pGroup_formation p).quotientClosed hC
  have hcore := proCResidualCore_le_ker_of_continuousMonoidHom_to_proC
    (FiniteGroupClass.pGroup_hereditary p) χD hbasis
  refine QuotientGroup.liftₜ _ χ ?_
  rintro x ⟨d, hd, rfl⟩
  exact hcore hd

/-- The descended finite character keeps every original value. -/
@[simp] theorem arithmeticProPFiniteCharacter_apply_mk
    (D : Subgroup P) [D.Normal] [CompactSpace D]
    (n : ℕ) (χ : P →ₜ* C) (hpow : ∀ z : C, z ^ (p ^ n) = 1) (x : P) :
    arithmeticProPFiniteCharacter p D n χ hpow (arithmeticProPMk p D x) = χ x := rfl

/-- Every original finite cyclic p-power character is defined on the actual arithmetic
pro-p metabelian quotient, without a factoring hypothesis. -/
def arithmeticProPMetabelianCharacter
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]
    (n : ℕ) (χ : P →ₜ* C) (hpow : ∀ z : C, z ^ (p ^ n) = 1) :
    ArithmeticProPMetabelianQuotient p π →ₜ* C := by
  let f := arithmeticProPFiniteCharacter p π.toMonoidHom.ker n χ hpow
  let D := (arithmeticProPProjection p π).toMonoidHom.ker
  let fD : D →ₜ* C := f.comp
    { toMonoidHom := D.subtype
      continuous_toFun := continuous_subtypeVal }
  refine QuotientGroup.liftₜ _ f ?_
  rintro x ⟨d, hd, rfl⟩
  have h := topDerived_map_le fD 2 ⟨d, hd, rfl⟩
  rw [topDerivedTop_eq_bot_of_commGroup (G := C) (m := 2) (by decide)] at h
  exact h

/-- The original cyclic cover character is unchanged on every arithmetic representative. -/
@[simp] theorem arithmeticProPMetabelianCharacter_apply_mk
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]
    (n : ℕ) (χ : P →ₜ* C) (hpow : ∀ z : C, z ^ (p ^ n) = 1) (x : P) :
    arithmeticProPMetabelianCharacter p π n χ hpow
      (arithmeticMetabelianMk (arithmeticProPProjection p π).toMonoidHom.ker
        (arithmeticProPMk p π.toMonoidHom.ker x)) = χ x := rfl

end ProCGroups.ProC
