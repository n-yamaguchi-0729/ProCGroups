/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.MvPowerSeries.PiTopology

/-!
# Substitution is continuous for the actual coefficient topology

Substitution has finite coefficient support independently of the input series. Each output
coefficient is therefore a fixed finite linear combination of the original input
coefficients. The coefficient ring need not carry the discrete topology.
-/

@[expose] public section

namespace MvPowerSeries

open scoped BigOperators MvPowerSeries.WithPiTopology

variable {σ τ R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- Formal substitution is continuous for the original coefficientwise topology,
including p-adic coefficients with their original topology. -/
theorem continuous_subst_withPiTopology
    (a : σ → MvPowerSeries τ R) (ha : HasSubst a) :
    Continuous (subst a : MvPowerSeries σ R → MvPowerSeries τ R) := by
  classical
  apply continuous_pi
  intro e
  change Continuous (fun f : MvPowerSeries σ R => coeff e (subst a f))
  have hs : (fun d : σ →₀ ℕ => coeff e (d.prod fun i n => a i ^ n)).HasFiniteSupport := by
    have h := coeff_subst_finite (R := R) ha
      (show MvPowerSeries σ R from fun _ => 1) e
    change (fun d : σ →₀ ℕ => (1 : R) •
      coeff e (d.prod fun i n => a i ^ n)).HasFiniteSupport at h
    simpa only [one_smul] using h
  have hcoeff (f : MvPowerSeries σ R) :
      coeff e (subst a f) = ∑ d ∈ hs.toFinset,
        coeff d f • coeff e (d.prod fun i n => a i ^ n) := by
    rw [coeff_subst ha]
    apply finsum_eq_sum_of_support_subset
    intro d hd
    exact hs.mem_toFinset.mpr (right_ne_zero_of_smul hd)
  have heq : (fun f : MvPowerSeries σ R => coeff e (subst a f)) =
      (fun f => ∑ d ∈ hs.toFinset, coeff d f * coeff e (d.prod fun i n => a i ^ n)) :=
    funext hcoeff
  rw [heq]
  exact continuous_finsetSum _ (fun d _ =>
    (WithPiTopology.continuous_coeff R d).mul continuous_const)

end MvPowerSeries
