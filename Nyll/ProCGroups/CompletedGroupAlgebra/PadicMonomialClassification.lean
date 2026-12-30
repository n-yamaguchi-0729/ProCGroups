/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.PadicMonomialSubstitution
public import Nyll.ProCGroups.CompletedGroupAlgebra.PadicSeriesRigidity

/-!
# Monomial classification of a twisted fixed series

If an actual monomial times the binomial substitution of B equals B, and B has constant
coefficient one, then B itself is the actual monomial of its linear coefficients.
Normalization occurs entirely inside the power series ring; no new choice of a group
conjugator is required.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC

open MvPowerSeries

universe u

variable (p : ℕ) [Fact (Nat.Prime p)] {I : Type u} [Fintype I]

/-- A monomial-twisted binomial fixed series is exactly the monomial of its linear terms. -/
theorem eq_padicMonomial_of_twisted_substitution_eq
    (q : ℤ_[p]ˣ) (hq : ¬ IsOfFinOrder q)
    (B : MvPowerSeries I ℤ_[p]) (hB : constantCoeff B = 1)
    (a : I → ULift.{u} (Multiplicative ℤ_[p]))
    (h : padicMonomial p a * subst (padicVariableSubstitution p (q : ℤ_[p])) B = B) :
    B = padicMonomial p
      (fun i => ULift.up (Multiplicative.ofAdd (coeff (Finsupp.single i 1) B))) := by
  let u : I → ULift.{u} (Multiplicative ℤ_[p]) :=
    fun i => ULift.up (Multiplicative.ofAdd (-coeff (Finsupp.single i 1) B))
  let uq : I → ULift.{u} (Multiplicative ℤ_[p]) :=
    fun i => ULift.up (Multiplicative.ofAdd ((q : ℤ_[p]) * (u i).down.toAdd))
  have hsubst : subst (padicVariableSubstitution p (q : ℤ_[p])) (padicMonomial p u) =
      padicMonomial p uq := subst_padicMonomial p (q : ℤ_[p]) u
  have hinv : padicMonomial p (uq⁻¹) * padicMonomial p uq = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  have htwist : padicMonomial p (a * u * uq⁻¹) *
      subst (padicVariableSubstitution p (q : ℤ_[p])) (B * padicMonomial p u) =
        B * padicMonomial p u := by
    calc
      _ = (padicMonomial p a * subst (padicVariableSubstitution p (q : ℤ_[p])) B) *
          padicMonomial p u * (padicMonomial p (uq⁻¹) * padicMonomial p uq) := by
        rw [subst_mul (padicVariableSubstitution_hasSubst p (q : ℤ_[p])), hsubst,
          map_mul, map_mul]
        ring
      _ = B * padicMonomial p u := by rw [h, hinv, mul_one]
  have hc : constantCoeff (B * padicMonomial p u) = 1 :=
    constantCoeff_mul_cancelLinearMonomial p B hB
  have hl : ∀ i, coeff (Finsupp.single i 1) (B * padicMonomial p u) = 0 :=
    coeff_single_mul_cancelLinearMonomial p B hB
  have hcancel : B * padicMonomial p u = 1 :=
    (monomial_eq_one_and_series_eq_one_of_padicSubstitution_eq p q hq
      (B * padicMonomial p u) hc hl (a * u * uq⁻¹) htwist).2
  calc
    B = (B * padicMonomial p u) * padicMonomial p (u⁻¹) := by
      rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    _ = padicMonomial p (u⁻¹) := by rw [hcancel, one_mul]
    _ = padicMonomial p
        (fun i => ULift.up (Multiplicative.ofAdd (coeff (Finsupp.single i 1) B))) := by
      apply congrArg (padicMonomial p)
      funext i
      apply ULift.ext
      apply Multiplicative.ext
      change -(-coeff (Finsupp.single i 1) B) = coeff (Finsupp.single i 1) B
      exact neg_neg _

end ProCGroups.FreeProC
