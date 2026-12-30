/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.ProfinitePowers
public import Nyll.GaloisCohomology.ProfiniteIntegers.ProfiniteIntegerPrimeProduct
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-! # A unit pivot for unimodular pairs of profinite integers -/

public section

noncomputable section

namespace ProCGroups.Completion

open ClassFormation

private abbrev integerStagesClass : FiniteGroupClass.{0} := FiniteGroupClass.allFinite

private def zHatToProfiniteInteger : ZHat →+* ProfiniteInteger where
  toFun z := ⟨fun i => zHatReduction i.modulus i.positive z, fun i j hij =>
    zHatReduction_transition i.positive j.positive hij z⟩
  map_zero' := by
    apply ProCIntegerLimitCarrier.ext
    intro i
    exact map_zero (zHatReduction i.modulus i.positive)
  map_one' := by
    apply ProCIntegerLimitCarrier.ext
    intro i
    exact map_one (zHatReductionRingHom i.modulus i.positive)
  map_add' x y := by
    apply ProCIntegerLimitCarrier.ext
    intro i
    exact map_add (zHatReduction i.modulus i.positive) x y
  map_mul' x y := by
    apply ProCIntegerLimitCarrier.ext
    intro i
    exact map_mul (zHatReductionRingHom i.modulus i.positive) x y

private theorem continuous_zHatToProfiniteInteger : Continuous zHatToProfiniteInteger :=
  (continuous_pi fun i : ProCIntegerIndex integerStagesClass =>
    (zHatReduction i.modulus i.positive).continuous).subtype_mk _

/-- The closure model and the inverse-limit model of the profinite integers
are canonically identified by their reductions modulo every positive integer. -/
def zHatRingEquivProfiniteInteger : ZHat ≃+* ProfiniteInteger := by
  apply RingEquiv.ofBijective zHatToProfiniteInteger
  constructor
  · intro a b h
    apply ZHat.ext
    intro n hn
    exact congrArg
      (proCIntegerProj (C := integerStagesClass) (ProCIntegerIndex.ofAllFiniteModulus n hn)) h
  · have hClosed : IsClosed (Set.range zHatToProfiniteInteger) :=
      (isCompact_range continuous_zHatToProfiniteInteger).isClosed
    have hInt : Set.range (intToProCInteger (C := integerStagesClass)) ⊆
        Set.range zHatToProfiniteInteger := by
      rintro _ ⟨n, rfl⟩
      exact ⟨(n : ZHat), map_intCast zHatToProfiniteInteger n⟩
    intro x
    exact closure_minimal hInt hClosed (denseRange_intToProCInteger_allFinite x)

/-- The comparison of the two profinite integer models as continuous additive groups,
written multiplicatively. -/
def zHatContinuousMulEquivProfiniteInteger : Multiplicative ZHat ≃ₜ*
    Multiplicative ProfiniteInteger := by
  let e := zHatRingEquivProfiniteInteger.toAddEquiv.toMultiplicative
  exact ContinuousMulEquiv.ofBijectiveCompactToT2 e.toMonoidHom
    (continuous_ofAdd.comp (continuous_zHatToProfiniteInteger.comp continuous_toAdd)) e.bijective

private theorem isUnit_add_of_not_isUnit_of_isUnit {R : Type*} [CommRing R] [IsLocalRing R]
    {a b : R} (ha : ¬ IsUnit a) (hb : IsUnit b) : IsUnit (a + b) := by
  by_contra hab
  have h₁ : a + b ∈ IsLocalRing.maximalIdeal R := hab
  have h₂ : a ∈ IsLocalRing.maximalIdeal R := ha
  have h₃ := (IsLocalRing.maximalIdeal R).sub_mem h₁ h₂
  rw [add_sub_cancel_left] at h₃
  exact h₃ hb

private theorem exists_unit_pivot_in_product
    {I : Type*} {R : I → Type*} [∀ i, CommRing (R i)] [∀ i, IsLocalRing (R i)]
    (a b x y : ∀ i, R i) (h : a * x + b * y = 1) : ∃ t, IsUnit (a + t * b) := by
  classical
  let t (i : I) : R i := if IsUnit (a i) then 0 else 1
  refine ⟨t, Pi.isUnit_iff.mpr ?_⟩
  intro i
  have hi : a i * x i + b i * y i = 1 := congrFun h i
  change IsUnit (a i + t i * b i)
  by_cases ha : IsUnit (a i)
  · rw [show t i = 0 from ite_eq_left ha, zero_mul, add_zero]
    exact ha
  · rw [show t i = 1 from ite_eq_right ha, one_mul]
    have hs : IsUnit (a i * x i + b i * y i) := hi.symm ▸ isUnit_one
    have hb := (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hs).resolve_left
      (fun hax => ha (isUnit_of_mul_isUnit_left hax))
    exact isUnit_add_of_not_isUnit_of_isUnit ha (isUnit_of_mul_isUnit_left hb)

/-- A unimodular pair of profinite integers can be made to have a unit
first coordinate by adding a multiple of the second coordinate. -/
theorem profiniteInteger_exists_unit_pivot
    (a b x y : ProfiniteInteger) (h : a * x + b * y = 1) :
    ∃ t : ProfiniteInteger, IsUnit (a + t * b) := by
  let e := zHatRingEquivProfiniteInteger.symm.trans zHatRingEquivProfiniteIntegerPrimeProduct
  have he : e a * e x + e b * e y = 1 := by
    simpa only [map_add, map_mul, map_one] using congrArg e h
  obtain ⟨t, ht⟩ := exists_unit_pivot_in_product (e a) (e b) (e x) (e y) he
  refine ⟨e.symm t, ?_⟩
  have hback : IsUnit (e.symm (e a + t * e b)) := ht.map e.symm.toMonoidHom
  simpa only [map_add, map_mul, RingEquiv.symm_apply_apply] using hback

end ProCGroups.Completion
