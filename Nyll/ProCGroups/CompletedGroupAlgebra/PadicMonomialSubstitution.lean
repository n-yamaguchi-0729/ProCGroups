/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.PowerSeries.ContinuousPowerSeriesSubstitution
public import Nyll.ProCGroups.CompletedGroupAlgebra.PadicNonlinearSubstitution

/-!
# Substitution of actual p-adic monomials

The binomial substitution scales the original p-adic monomial exponents. The identity
follows for natural exponents from multiplicativity and then for all p-adic exponents by
continuity in their original topology.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC

open MvPowerSeries
open scoped BigOperators MvPowerSeries.WithPiTopology

universe u

variable (p : ℕ) [Fact (Nat.Prime p)] {I : Type u}

/-- The actual binomial substitution multiplies the original variable-power exponent. -/
theorem subst_padicVariablePower [Finite I] (q b : ℤ_[p]) (i : I) :
    subst (padicVariableSubstitution p q) (padicVariablePower p i (Multiplicative.ofAdd b)) =
      padicVariablePower p i (Multiplicative.ofAdd (q * b)) := by
  let a : I → MvPowerSeries I ℤ_[p] := padicVariableSubstitution p q
  have ha : HasSubst a := padicVariableSubstitution_hasSubst p q
  have hunit : subst a (1 + (X i : MvPowerSeries I ℤ_[p])) =
      padicVariablePower p i (Multiplicative.ofAdd q) := by
    have h1 : subst a (1 : MvPowerSeries I ℤ_[p]) = 1 := by
      have h : subst a (C (1 : ℤ_[p])) = C (1 : ℤ_[p]) := subst_C 1
      simpa only [map_one] using h
    rw [subst_add ha, h1, subst_X ha]
    change 1 + (padicVariablePower p i (Multiplicative.ofAdd q) - 1) = _
    rw [← add_sub_assoc, add_sub_cancel_left]
  have heq : (fun z : ℤ_[p] => subst a (padicVariablePower p i (Multiplicative.ofAdd z))) =
      fun z => padicVariablePower p i (Multiplicative.ofAdd (q * z)) := by
    apply (PadicInt.denseRange_natCast (p := p)).equalizer
      ((continuous_subst_withPiTopology a ha).comp
        ((padicVariablePower p i).continuous.comp continuous_ofAdd))
      ((padicVariablePower p i).continuous.comp
        (continuous_ofAdd.comp (continuous_const.mul continuous_id)))
    funext n
    change subst a (padicVariablePower p i (Multiplicative.ofAdd (n : ℤ_[p]))) =
      padicVariablePower p i (Multiplicative.ofAdd (q * (n : ℤ_[p])))
    have hn : Multiplicative.ofAdd (n : ℤ_[p]) =
        (Multiplicative.ofAdd (1 : ℤ_[p])) ^ n := by
      apply Multiplicative.ext
      change (n : ℤ_[p]) = n • (1 : ℤ_[p])
      rw [nsmul_eq_mul, mul_one]
    have hqn : Multiplicative.ofAdd (q * (n : ℤ_[p])) =
        (Multiplicative.ofAdd q) ^ n := by
      apply Multiplicative.ext
      change q * (n : ℤ_[p]) = n • q
      rw [nsmul_eq_mul, mul_comm]
    rw [hn, map_pow, padicVariablePower_one, subst_pow ha, hunit, hqn, map_pow]
  exact congrFun heq b

/-- Substitution of an actual monomial scales all of its original p-adic exponents. -/
theorem subst_padicMonomial [Fintype I] (q : ℤ_[p])
    (b : I → ULift.{u} (Multiplicative ℤ_[p])) :
    subst (padicVariableSubstitution p q) (padicMonomial p b) =
      padicMonomial p (fun i => ULift.up (Multiplicative.ofAdd (q * (b i).down.toAdd))) := by
  change subst (padicVariableSubstitution p q) (∏ i, padicVariablePower p i (b i).down) =
    ∏ i, padicVariablePower p i (Multiplicative.ofAdd (q * (b i).down.toAdd))
  rw [← substAlgHom_apply (padicVariableSubstitution_hasSubst p q), map_prod]
  apply Finset.prod_congr rfl
  intro i _
  simpa only [substAlgHom_apply, ofAdd_toAdd] using
    subst_padicVariablePower p q (b i).down.toAdd i

end ProCGroups.FreeProC
