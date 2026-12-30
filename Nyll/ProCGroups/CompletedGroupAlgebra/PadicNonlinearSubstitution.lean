/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.PowerSeries.NonlinearPowerSeries
public import Nyll.ProCGroups.CompletedGroupAlgebra.PowerSeriesMonomials

/-!
# Actual p-adic binomial substitutions and their lowest-degree action

The substitution is constructed from the existing continuous binomial power of each formal
unit. Its constant and linear coefficients are proved from the binomial coefficients,
supplying the nonlinear rigidity theorem.
-/

@[expose] public section

noncomputable section

namespace MvPowerSeries

variable {σ τ R : Type*} [CommRing R]

/-- Injective renaming preserves every total-degree homogeneous component. -/
theorem homogeneousComponent_rename_embedding (e : σ ↪ τ) (f : MvPowerSeries σ R)
    (n : ℕ) :
    homogeneousComponent n (rename e f) = rename e (homogeneousComponent n f) := by
  classical
  ext d
  by_cases hd : d ∈ Set.range (Finsupp.embDomain e)
  · obtain ⟨c, rfl⟩ := hd
    rw [coeff_homogeneousComponent, coeff_embDomain_rename, coeff_embDomain_rename,
      coeff_homogeneousComponent, Finsupp.embDomain_eq_mapDomain, Finsupp.degree_mapDomain]
  · have hd' : d ∉ Set.range (Finsupp.mapDomain e) := by
      rintro ⟨c, hc⟩
      exact hd ⟨c, (Finsupp.embDomain_eq_mapDomain e c).trans hc⟩
    rw [coeff_homogeneousComponent, coeff_rename_eq_zero e f hd',
      coeff_rename_eq_zero e (homogeneousComponent n f) hd']
    exact ite_self _

private theorem homogeneousComponent_one_one :
    homogeneousComponent 1 (1 : MvPowerSeries σ R) = 0 := by
  classical
  ext d
  rw [coeff_homogeneousComponent, coeff_one, map_zero]
  by_cases hd : d = 0
  · subst d
    simp only [map_zero, zero_ne_one, ite_false]
  · rw [ite_eq_right hd]
    exact ite_self _

end MvPowerSeries

namespace ProCGroups.FreeProC

open MvPowerSeries

variable (p : ℕ) [Fact (Nat.Prime p)]

private theorem binomialSeries_linearPart (q : ℤ_[p]) :
    homogeneousComponent 1 (PowerSeries.binomialSeries ℤ_[p] q) =
      q • (MvPowerSeries.X () : MvPowerSeries Unit ℤ_[p]) := by
  classical
  apply MvPowerSeries.ext
  intro d
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = Finsupp.single () n := by
    refine ⟨d (), ?_⟩
    apply Finsupp.ext
    intro u
    cases u
    rw [Finsupp.single_eq_same]
  rw [coeff_homogeneousComponent, Finsupp.degree_single, coeff_smul, coeff_X]
  change (if n = 1 then PowerSeries.coeff n (PowerSeries.binomialSeries ℤ_[p] q) else 0) = _
  rw [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]
  by_cases hn : n = 1
  · subst n
    simp only [Ring.choose_one_right, ite_true, mul_one]
  · have hs : Finsupp.single () n ≠ Finsupp.single () 1 := by
      intro h
      apply hn
      simpa only [Finsupp.single_eq_same] using congrArg (fun e : Unit →₀ ℕ => e ()) h
    rw [ite_eq_right hn, ite_eq_right hs, mul_zero]

variable {I : Type*}

/-- The original p-adic power of a variable unit has constant coefficient one. -/
theorem padicVariablePower_constantCoeff (i : I) (q : ℤ_[p]) :
    constantCoeff (padicVariablePower p i (Multiplicative.ofAdd q)) = 1 := by
  change constantCoeff (rename (fun _ : Unit => i)
    (PowerSeries.binomialSeries ℤ_[p] q)) = 1
  rw [constantCoeff_rename]
  exact PowerSeries.binomialSeries_constantCoeff q

/-- The actual binomial variable power has linear part q times the original variable. -/
theorem padicVariablePower_linearPart (i : I) (q : ℤ_[p]) :
    homogeneousComponent 1 (padicVariablePower p i (Multiplicative.ofAdd q)) =
      q • MvPowerSeries.X i := by
  let e : Unit ↪ I := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  change homogeneousComponent 1 (rename e (PowerSeries.binomialSeries ℤ_[p] q)) = _
  rw [homogeneousComponent_rename_embedding, binomialSeries_linearPart, map_smul, rename_X]
  rfl

/-- The actual nonlinear substitution of x_i by x_i^q in the coordinates T_i=x_i−1. -/
def padicVariableSubstitution (q : ℤ_[p]) (i : I) : MvPowerSeries I ℤ_[p] :=
  padicVariablePower p i (Multiplicative.ofAdd q) - 1

/-- The actual substituted coordinate has zero constant coefficient. -/
theorem padicVariableSubstitution_constantCoeff (q : ℤ_[p]) (i : I) :
    constantCoeff (padicVariableSubstitution p q i) = 0 := by
  rw [padicVariableSubstitution, map_sub, padicVariablePower_constantCoeff, map_one, sub_self]

/-- The actual substituted coordinate has the scalar linear part required by Fox calculus. -/
theorem padicVariableSubstitution_linearPart (q : ℤ_[p]) (i : I) :
    homogeneousComponent 1 (padicVariableSubstitution p q i) = q • MvPowerSeries.X i := by
  rw [padicVariableSubstitution, map_sub, padicVariablePower_linearPart,
    MvPowerSeries.homogeneousComponent_one_one, sub_zero]

variable [Finite I]

/-- The actual family of p-adic binomial coordinates admits formal substitution. -/
theorem padicVariableSubstitution_hasSubst (q : ℤ_[p]) :
    HasSubst (padicVariableSubstitution p q : I → MvPowerSeries I ℤ_[p]) :=
  hasSubst_of_constantCoeff_zero (padicVariableSubstitution_constantCoeff p q)

/-- Actual p-adic substitution scales the first possible nonzero coefficient by q^degree. -/
theorem coeff_padicVariableSubstitution_of_le_order (q : ℤ_[p])
    (f : MvPowerSeries I ℤ_[p]) (d : I →₀ ℕ) (hf : d.degree ≤ f.order) :
    coeff d (subst (padicVariableSubstitution p q) f) = q ^ d.degree * coeff d f :=
  coeff_subst_diagonal_of_le_order _ (padicVariableSubstitution_hasSubst p q)
    (padicVariableSubstitution_constantCoeff p q) q
    (padicVariableSubstitution_linearPart p q) f d hf

/-- Infinite-order p-adic binomial substitution has no nonconstant fixed series. -/
theorem eq_constant_of_padicVariableSubstitution_eq
    (q : ℤ_[p]ˣ) (hq : ¬ IsOfFinOrder q) (f : MvPowerSeries I ℤ_[p])
    (hf : subst (padicVariableSubstitution p (q : ℤ_[p])) f = f) :
    f = C (constantCoeff f) :=
  eq_constant_of_subst_eq _ (padicVariableSubstitution_hasSubst p (q : ℤ_[p]))
    (padicVariableSubstitution_constantCoeff p (q : ℤ_[p])) q hq
    (padicVariableSubstitution_linearPart p (q : ℤ_[p])) f hf

end ProCGroups.FreeProC
