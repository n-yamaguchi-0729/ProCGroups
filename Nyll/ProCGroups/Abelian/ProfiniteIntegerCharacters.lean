/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.CharacterValues
public import Nyll.ProCGroups.Abelian.ProfiniteBidual
public import Nyll.ProCGroups.Completion.ProfinitePowers

/-!
# Duality between the profinite integers and the rational circle

Every possible value at the topological generator extends by profinite powers in
a finite cyclic subgroup. This realizes both isomorphisms in Ribes–Zalesskii,
Example 2.9.5(3).
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Duality

open ProCGroups.Completion

/-- Every element of the rational circle has finite order. -/
theorem rationalCircle_torsion : IsMulTorsion RationalCircle := by
  intro x
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (mem_range_rationalInclusion_iff.mp (show rationalInclusion x ∈
      rationalInclusion.toMonoidHom.range from ⟨x, rfl⟩))
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, rationalInclusion_injective
    ((map_pow rationalInclusion x n).trans (he.trans (map_one rationalInclusion).symm))⟩

/-- The character associated to an element of the rational circle, defined by
profinite powers in the cyclic subgroup it generates. -/
def profiniteIntegerCharacter (x : RationalCircle) :
    Multiplicative ProfiniteInteger →ₜ* RationalCircle := by
  have := (rationalCircle_torsion x).finite_zpowers
  let ι : Subgroup.zpowers x →ₜ* RationalCircle :=
    ⟨(Subgroup.zpowers x).subtype, continuous_subtypeVal⟩
  exact ι.comp (profinitePowerHom (⟨x, Subgroup.mem_zpowers x⟩ : Subgroup.zpowers x))

/-- The character at an ordinary integer is an ordinary power. -/
theorem profiniteIntegerCharacter_int (x : RationalCircle) (n : ℤ) :
    profiniteIntegerCharacter x (Multiplicative.ofAdd (n : ProfiniteInteger)) = x ^ n := by
  have := (rationalCircle_torsion x).finite_zpowers
  let y : Subgroup.zpowers x := ⟨x, Subgroup.mem_zpowers x⟩
  exact (congrArg (Subgroup.zpowers x).subtype (profinitePowerHom_int y n)).trans
    (map_zpow (Subgroup.zpowers x).subtype y n)

/-- Evaluation at one is a bijection on the characters of the profinite integers. -/
theorem profiniteIntegerEvaluation_bijective :
    Function.Bijective (rationalEvaluation (Multiplicative.ofAdd (1 : ProfiniteInteger))) := by
  constructor
  · apply rationalEvaluation_injective
    have h : DenseRange (fun n : ℤ ↦ Multiplicative.ofAdd (n : ProfiniteInteger)) :=
      denseRange_intToProCInteger_allFinite
    exact (show (fun n : ℤ ↦ Multiplicative.ofAdd (n : ProfiniteInteger)) =
        (fun n : ℤ ↦ Multiplicative.ofAdd (1 : ProfiniteInteger) ^ n) from
      funext (multiplicativeIntToProCInteger_zpow_one (C := FiniteGroupClass.allFinite))) ▸ h
  · intro x
    refine ⟨profiniteRationalEquiv (profiniteIntegerCharacter x), ?_⟩
    apply rationalInclusion_injective
    rw [rationalInclusion_evaluation, profiniteRationalEquiv_apply]
    have he := profiniteIntegerCharacter_int x 1
    rw [Int.cast_one, zpow_one] at he
    rw [he]

/-- The Pontryagin dual of the profinite integers is the discrete rational circle,
via evaluation at one (Ribes–Zalesskii, Example 2.9.5(3)). -/
def profiniteIntegerCharacterEquiv :
    PontryaginDual (Multiplicative ProfiniteInteger) ≃ₜ* RationalCircle where
  toMulEquiv := MulEquiv.ofBijective _ profiniteIntegerEvaluation_bijective
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- The dual of the discrete rational circle is the additive group of the profinite
integers (Ribes–Zalesskii, Example 2.9.5(3)). -/
def rationalCircleCharacterEquiv :
    PontryaginDual RationalCircle ≃ₜ* Multiplicative ProfiniteInteger :=
  (dualGroupContinuousMulEquiv profiniteIntegerCharacterEquiv).trans profiniteBidualEquiv.symm

/-- The character corresponding to the integer one is the ordinary inclusion. -/
theorem rationalCircleCharacterEquiv_symm_one (x : RationalCircle) :
    rationalCircleCharacterEquiv.symm (Multiplicative.ofAdd (1 : ProfiniteInteger)) x =
      rationalInclusion x := by
  obtain ⟨χ, rfl⟩ := profiniteIntegerCharacterEquiv.surjective x
  change profiniteIntegerCharacterEquiv.symm (profiniteIntegerCharacterEquiv χ)
    (Multiplicative.ofAdd (1 : ProfiniteInteger)) = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  exact (rationalInclusion_evaluation _ χ).symm

end ProCGroups.Duality
