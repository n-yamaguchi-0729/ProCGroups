/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.PadicIntegerSequences
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Power series with natural coefficients evaluated at p

We allow coefficients larger than p. This keeps the intermediate
results of addition and convolution, before carrying, within the
same class of absolutely convergent p-adic series.
-/

@[expose] public section

namespace ProCGroups.PadicExpansion

open Finset

variable (p : ℕ)

/-- The natural number obtained by stopping before the power p^n. -/
def partialValue (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, a i * p ^ i

/-- The next term of the expansion. -/
theorem partialValue_succ (a : ℕ → ℕ) (n : ℕ) :
    partialValue p a (n + 1) = partialValue p a n + a n * p ^ n :=
  sum_range_succ _ _

variable [Fact p.Prime]

/-- Evaluation of the power series at p in the p-adic integers. -/
noncomputable def value (a : ℕ → ℕ) : ℤ_[p] :=
  ∑' i, (a i : ℤ_[p]) * (p : ℤ_[p]) ^ i

/-- Every natural coefficient has norm at most one. The powers of p
therefore give a summable geometric bound. -/
theorem summable_norm (a : ℕ → ℕ) :
    Summable (fun i ↦ ‖(a i : ℤ_[p]) * (p : ℤ_[p]) ^ i‖) := by
  have hp : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
    (summable_geometric_of_lt_one (norm_nonneg _) hp)
  intro i
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)

/-- The series converges to its stated value. -/
theorem hasSum_value (a : ℕ → ℕ) :
    HasSum (fun i ↦ (a i : ℤ_[p]) * (p : ℤ_[p]) ^ i) (value p a) :=
  (summable_norm p a).of_norm.hasSum

/-- Reducing modulo p^n ignores all coefficients from n onwards. -/
theorem reduce_value (a : ℕ → ℕ) (n : ℕ) :
    PadicInt.toZModPow n (value p a) = (partialValue p a n : ZMod (p ^ n)) := by
  unfold value
  rw [(summable_norm p a).of_norm.map_tsum _ (PadicInt.continuous_toZModPow n)]
  rw [tsum_eq_sum (s := range n)]
  · simp only [partialValue, map_mul, map_natCast, map_pow,
      Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  · intro i hi
    have hni : n ≤ i := Nat.le_of_not_gt (fun h ↦ hi (mem_range.mpr h))
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ hni) _

/-- A partial sum sequence is compatible under reduction. -/
theorem partialValue_compatible (a : ℕ → ℕ) :
    partialValue p a ∈ ResidueSequences.compatible (fun n ↦ p ^ n) := by
  intro i j hij
  rw [← ZMod.natCast_eq_natCast_iff, ← reduce_value,
    ← map_natCast (ZMod.castHom hij (ZMod (p ^ i))), ← reduce_value]
  exact ResidueSequences.padic_transition p i j hij _

/-- Evaluation agrees with the compatible-sequence presentation. -/
theorem value_eq_padicValue (a : ℕ → ℕ) :
    value p a = ResidueSequences.padicValue p
      ⟨partialValue p a, partialValue_compatible p a⟩ := by
  apply PadicInt.ext_of_toZModPow.mp
  intro i
  rw [reduce_value, ResidueSequences.reduce_padicValue]
  rfl

end ProCGroups.PadicExpansion
