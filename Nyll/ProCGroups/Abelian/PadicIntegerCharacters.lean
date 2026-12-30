/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.CharacterValues
public import Nyll.ProCGroups.Abelian.ProfiniteBidual
public import Nyll.ProCGroups.Completion.PadicPowers
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import Mathlib.GroupTheory.Torsion

/-!
# Duality between the p-adic integers and the Prüfer group

As a model for the Prüfer group we use the p-primary component of the
rational circle. Evaluation at one takes its values there since the powers
of p tend to zero. Each such value extends by reduction modulo a power of p.
See Ribes–Zalesskii, Example 2.9.5(2).
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Duality

open ProCGroups.Completion
open scoped Topology

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- A character of the p-adic integers takes a value of p-power order at one. -/
theorem padicIntegerEvaluation_mem (χ : PontryaginDual (Multiplicative ℤ_[p])) :
    rationalEvaluation (Multiplicative.ofAdd (1 : ℤ_[p])) χ ∈
      CommGroup.primaryComponent RationalCircle p := by
  let f := profiniteRationalEquiv.symm χ
  have hp : Filter.Tendsto (fun n : ℕ ↦ (p : ℤ_[p]) ^ n) Filter.atTop (𝓝 0) := by
    rw [tendsto_pow_atTop_nhds_zero_iff_norm_lt_one, PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : Nat.Prime p).one_lt)
  have h : Filter.Tendsto (fun n : ℕ ↦ f (Multiplicative.ofAdd ((p : ℤ_[p]) ^ n)))
      Filter.atTop (𝓝 (f (Multiplicative.ofAdd 0))) :=
    (f.continuous.comp continuous_ofAdd).continuousAt.tendsto.comp hp
  rw [ofAdd_zero, map_one, nhds_discrete, Filter.tendsto_pure] at h
  obtain ⟨n, hn⟩ := h.exists
  refine CommGroup.mem_primaryComponent.mpr ⟨n, ?_⟩
  change f (Multiplicative.ofAdd (1 : ℤ_[p])) ^ p ^ n = 1
  rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, Nat.cast_pow]
  exact hn

/-- Evaluation at one as a homomorphism to the Prüfer group. -/
def padicIntegerEvaluation :
    PontryaginDual (Multiplicative ℤ_[p]) →* CommGroup.primaryComponent RationalCircle p :=
  (rationalEvaluation (Multiplicative.ofAdd (1 : ℤ_[p]))).codRestrict _
    (padicIntegerEvaluation_mem p)

/-- The image of evaluation is the whole Prüfer group, and the integers are dense
so the character with a given value is unique. -/
theorem padicIntegerEvaluation_bijective : Function.Bijective (padicIntegerEvaluation p) := by
  constructor
  · have hd : DenseRange (fun n : ℤ ↦ Multiplicative.ofAdd (1 : ℤ_[p]) ^ n) := by
      simp only [← ofAdd_zsmul, zsmul_eq_mul, mul_one]
      exact PadicInt.denseRange_intCast
    exact fun _ _ h ↦ rationalEvaluation_injective hd (congrArg Subtype.val h)
  · intro x
    obtain ⟨n, hn⟩ := CommGroup.mem_primaryComponent.mp x.property
    let f := finitePadicPower p x.val n hn
    refine ⟨profiniteRationalEquiv f, Subtype.ext ?_⟩
    change profiniteRationalEquiv.symm (profiniteRationalEquiv f)
      (Multiplicative.ofAdd (1 : ℤ_[p])) = x.val
    rw [ContinuousMulEquiv.symm_apply_apply]
    have he := finitePadicPower_int p x.val n hn 1
    rw [Int.cast_one, zpow_one] at he
    exact he

/-- The dual of the p-adic integers is the discrete Prüfer group
(Ribes–Zalesskii, Example 2.9.5(2)). -/
def padicIntegerCharacterEquiv :
    PontryaginDual (Multiplicative ℤ_[p]) ≃ₜ* CommGroup.primaryComponent RationalCircle p where
  toMulEquiv := MulEquiv.ofBijective _ (padicIntegerEvaluation_bijective p)
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- The dual of the discrete Prüfer group is the additive group of the p-adic integers
(Ribes–Zalesskii, Example 2.9.5(2)). -/
def pruferCharacterEquiv :
    PontryaginDual (CommGroup.primaryComponent RationalCircle p) ≃ₜ* Multiplicative ℤ_[p] :=
  (dualGroupContinuousMulEquiv (padicIntegerCharacterEquiv p)).trans profiniteBidualEquiv.symm

/-- The character corresponding to the integer one is the canonical inclusion. -/
theorem pruferCharacterEquiv_symm_one (x : CommGroup.primaryComponent RationalCircle p) :
    (pruferCharacterEquiv p).symm (Multiplicative.ofAdd (1 : ℤ_[p])) x =
      rationalInclusion x.val := by
  obtain ⟨χ, rfl⟩ := (padicIntegerCharacterEquiv p).surjective x
  change (padicIntegerCharacterEquiv p).symm (padicIntegerCharacterEquiv p χ)
    (Multiplicative.ofAdd (1 : ℤ_[p])) = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  exact (rationalInclusion_evaluation _ χ).symm

end ProCGroups.Duality
