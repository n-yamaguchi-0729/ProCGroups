/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.PadicMonomialLinearTerms

/-!
# Rigidity after removing the linear monomial

The actual p-adic monomial multiplying a normalized substituted series is determined by its
linear coefficients. Once this monomial is removed, the nonlinear fixed-series theorem gives
the constant series one.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC

open MvPowerSeries

universe u

variable (p : ℕ) [Fact (Nat.Prime p)] {I : Type u}

/-- The actual binomial substitution preserves the original constant coefficient. -/
theorem constantCoeff_padicVariableSubstitution [Finite I] (q : ℤ_[p])
    (f : MvPowerSeries I ℤ_[p]) :
    constantCoeff (subst (padicVariableSubstitution p q) f) = constantCoeff f := by
  have h := coeff_padicVariableSubstitution_of_le_order p q f 0
    (by simp only [map_zero, Nat.cast_zero]; exact bot_le)
  simpa only [map_zero, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply] using h

/-- On arbitrary series, the actual substitution multiplies each linear coefficient by q. -/
theorem coeff_single_padicVariableSubstitution [Finite I] (q : ℤ_[p])
    (f : MvPowerSeries I ℤ_[p]) (j : I) :
    coeff (Finsupp.single j 1) (subst (padicVariableSubstitution p q) f) =
      q * coeff (Finsupp.single j 1) f := by
  have hf : constantCoeff (f - C (constantCoeff f)) = 0 := by
    rw [map_sub, constantCoeff_C, sub_self]
  have hd : Finsupp.single j 1 ≠ (0 : I →₀ ℕ) :=
    Finsupp.single_ne_zero.mpr Nat.one_ne_zero
  have h := coeff_padicVariableSubstitution_of_le_order p q
    (f - C (constantCoeff f)) (Finsupp.single j 1)
    (by simpa only [Finsupp.degree_single, Nat.cast_one] using
      one_le_order_iff_constCoeff_eq_zero.mpr hf)
  simpa only [subst_sub (padicVariableSubstitution_hasSubst p q), subst_C,
    map_sub, coeff_C_of_ne_zero hd, sub_zero, Finsupp.degree_single, pow_one] using h

/-- After cancellation of all linear terms, an actual monomial-twisted fixed series is one. -/
theorem monomial_eq_one_and_series_eq_one_of_padicSubstitution_eq
    [Fintype I]
    (q : ℤ_[p]ˣ) (hq : ¬ IsOfFinOrder q)
    (B : MvPowerSeries I ℤ_[p]) (hB : constantCoeff B = 1)
    (hB₁ : ∀ j, coeff (Finsupp.single j 1) B = 0)
    (a : I → ULift.{u} (Multiplicative ℤ_[p]))
    (h : padicMonomial p a * subst (padicVariableSubstitution p (q : ℤ_[p])) B = B) :
    padicMonomial p a = 1 ∧ B = 1 := by
  have ha : padicMonomial p a = 1 := by
    apply padicMonomial_eq_one_of_linearCoefficients_zero p a
    intro j
    have hh := congrArg (coeff (Finsupp.single j 1)) h
    simpa only [coeff_single_mul, padicMonomial_constantCoeff,
      constantCoeff_padicVariableSubstitution, hB, one_mul,
      coeff_single_padicVariableSubstitution, hB₁ j, mul_zero, zero_add] using hh
  have hfixed : subst (padicVariableSubstitution p (q : ℤ_[p])) B = B := by
    simpa only [ha, one_mul] using h
  refine ⟨ha, ?_⟩
  simpa only [hB, map_one] using
    eq_constant_of_padicVariableSubstitution_eq p q hq B hfixed

end ProCGroups.FreeProC
