/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.PowerSeries.ContinuousPowerSeriesSubstitution
public import Nyll.ProCGroups.CompletedGroupAlgebra.PadicNonlinearSubstitution

/-!
# Reduction of actual p-adic substitutions at a variable

Setting a chosen variable equal to zero commutes with the actual binomial substitution. This
realizes the quotient used in the first stage of the conjugacy argument, without changing
the original coefficient topology.
-/

@[expose] public section

noncomputable section

open scoped BigOperators MvPowerSeries.WithPiTopology

namespace MvPowerSeries

variable {σ τ R : Type*} [CommRing R]

/-- Erasing a variable is continuous for any original coefficient topology. -/
theorem continuous_eraseVariable [TopologicalSpace R] [DecidableEq σ] (i : σ) :
    Continuous (eraseVariable (R := R) i) := by
  apply continuous_pi
  intro d
  change Continuous (fun f : MvPowerSeries σ R => coeff d (eraseVariable i f))
  by_cases hd : d i = 0
  · simpa only [coeff_eraseVariable, ite_eq_left hd] using
      WithPiTopology.continuous_coeff R d
  · simpa only [coeff_eraseVariable, ite_eq_right hd] using
      (continuous_const : Continuous (fun _ : MvPowerSeries σ R => (0 : R)))

/-- The erased coordinate is zero and all other coordinates are preserved. -/
theorem eraseVariable_X [DecidableEq σ] (i j : σ) :
    eraseVariable (R := R) i (X j) = if j = i then 0 else X j := by
  change rescale (fun k => if k = i then (0 : R) else 1) (X j) = _
  rw [rescale_eq_subst, subst_X (HasSubst.smul_X _)]
  change (if j = i then (0 : R) else 1) • (X j : MvPowerSeries σ R) = _
  by_cases hji : j = i
  · rw [ite_eq_left hji, ite_eq_left hji, zero_smul]
  · rw [ite_eq_right hji, ite_eq_right hji, one_smul]

/-- Erasure passes through substitution by erasing each substituted coordinate. -/
theorem eraseVariable_subst [DecidableEq τ] (i : τ)
    (a : σ → MvPowerSeries τ R) (ha : HasSubst a) (f : MvPowerSeries σ R) :
    eraseVariable i (subst a f) = subst (fun j => eraseVariable i (a j)) f := by
  let s : τ → R := fun j => if j = i then 0 else 1
  have hr (g : MvPowerSeries τ R) : eraseVariable i g = subst (s • X) g :=
    rescale_eq_subst s g
  calc
    eraseVariable i (subst a f) = subst (s • X) (subst a f) := hr _
    _ = subst (fun j => subst (s • X) (a j)) f :=
      subst_comp_subst_apply ha (HasSubst.smul_X s) f
    _ = subst (fun j => eraseVariable i (a j)) f :=
      congrArg (fun b : σ → MvPowerSeries τ R => subst b f)
        (funext fun j => (hr (a j)).symm)

/-- Erasure of a series in one designated variable is explicit. -/
theorem eraseVariable_rename_single [DecidableEq σ] (i j : σ)
    (f : MvPowerSeries Unit R) :
    eraseVariable i (rename (fun _ : Unit => j) f) =
      if j = i then C (constantCoeff f) else rename (fun _ : Unit => j) f := by
  rw [rename_eq_subst, eraseVariable_subst i _ (HasSubst.X_comp _)]
  simp only [Function.comp_apply, eraseVariable_X]
  by_cases hji : j = i
  · simp only [ite_eq_left hji]
    exact (subst_zero_eq_C_constantCoeff (R := R) (S := R)).trans
      (by rw [map_C, Algebra.algebraMap_self_apply])
  · simp only [ite_eq_right hji]
    rfl

/-- A coordinatewise compatible substitution commutes with variable erasure. -/
theorem eraseVariable_subst_comm [DecidableEq σ] (i : σ)
    (a : σ → MvPowerSeries σ R) (ha : HasSubst a)
    (h : ∀ j, eraseVariable i (a j) = (if j = i then (0 : R) else 1) • a j)
    (f : MvPowerSeries σ R) :
    eraseVariable i (subst a f) = subst a (eraseVariable i f) := by
  let s : σ → R := fun j => if j = i then 0 else 1
  have hr : eraseVariable i f = subst (s • X) f := rescale_eq_subst s f
  rw [eraseVariable_subst i a ha f, hr, subst_comp_subst_apply (HasSubst.smul_X s) ha]
  apply congrArg (fun b : σ → MvPowerSeries σ R => subst b f)
  funext j
  change eraseVariable i (a j) = subst a (s j • (X j : MvPowerSeries σ R))
  rw [subst_smul ha, subst_X ha]
  exact h j

end MvPowerSeries

namespace ProCGroups.FreeProC

open MvPowerSeries

universe u

variable (p : ℕ) [Fact (Nat.Prime p)] {I : Type u} [DecidableEq I]

/-- The original binomial unit becomes one precisely at the erased variable. -/
theorem eraseVariable_padicVariablePower (i j : I) (q : ℤ_[p]) :
    eraseVariable i (padicVariablePower p j (Multiplicative.ofAdd q)) =
      if j = i then 1 else padicVariablePower p j (Multiplicative.ofAdd q) := by
  change eraseVariable i (rename (fun _ : Unit => j)
    (PowerSeries.binomialSeries ℤ_[p] q)) = _
  have hc : constantCoeff (PowerSeries.binomialSeries ℤ_[p] q) = 1 :=
    PowerSeries.binomialSeries_constantCoeff q
  rw [eraseVariable_rename_single, hc, map_one]
  rfl

/-- Reduction at one variable is preserved by the actual p-adic substitution. -/
theorem eraseVariable_padicVariableSubstitution [Finite I]
    (i : I) (q : ℤ_[p]) (f : MvPowerSeries I ℤ_[p]) :
    eraseVariable i (subst (padicVariableSubstitution p q) f) =
      subst (padicVariableSubstitution p q) (eraseVariable i f) := by
  apply eraseVariable_subst_comm i _ (padicVariableSubstitution_hasSubst p q)
  intro j
  rw [padicVariableSubstitution, map_sub, map_one, eraseVariable_padicVariablePower]
  by_cases hji : j = i
  · rw [ite_eq_left hji, ite_eq_left hji, sub_self, zero_smul]
  · rw [ite_eq_right hji, ite_eq_right hji, one_smul]

/-- Erasure of an actual monomial sets precisely its original designated exponent to zero. -/
theorem eraseVariable_padicMonomial [Fintype I] (i : I)
    (a : I → ULift.{u} (Multiplicative ℤ_[p])) :
    eraseVariable i (padicMonomial p a) =
      padicMonomial p (fun j => if j = i then 1 else a j) := by
  change eraseVariable i (∏ j, padicVariablePower p j (a j).down) =
    ∏ j, padicVariablePower p j (if j = i then 1 else a j).down
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j _
  have h := eraseVariable_padicVariablePower p i j (a j).down.toAdd
  simp only [ofAdd_toAdd] at h
  rw [h]
  by_cases hji : j = i
  · rw [ite_eq_left hji, ite_eq_left hji, ULift.one_down, map_one]
  · rw [ite_eq_right hji, ite_eq_right hji]

end ProCGroups.FreeProC
