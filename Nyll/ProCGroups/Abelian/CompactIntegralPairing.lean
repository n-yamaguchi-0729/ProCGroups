/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integral pairing on complex-valued continuous functions

For a finite measure on a compact space the integral pairing gives continuous
functionals in the uniform norm. It is positive definite when the measure gives
every nonempty open set positive measure.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Duality.CompactCharacters

open MeasureTheory
open scoped ComplexConjugate

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- Integration of the product with the conjugate of the first argument. -/
def integralPairing (v : C(X, ℂ)) : C(X, ℂ) →L[ℂ] ℂ := by
  have hi (w : C(X, ℂ)) : Integrable (fun x ↦ conj (v x) * w x) μ :=
    ((Complex.continuous_conj.comp v.continuous).mul w.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let L : C(X, ℂ) →ₗ[ℂ] ℂ :=
    { toFun w := ∫ x, conj (v x) * w x ∂μ
      map_add' := by
        intro a b
        simp only [add_apply, mul_add]
        exact integral_add (hi a) (hi b)
      map_smul' := by
        intro c w
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c]
        exact integral_const_mul c _ }
  refine L.mkContinuous (μ.real Set.univ * ‖v‖) fun w ↦ ?_
  rw [mul_assoc, mul_comm (μ.real _)]
  apply norm_integral_le_of_norm_le_const
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul (v.norm_coe_le_norm x) (w.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _)

/-- Evaluation of the continuous linear functional. -/
theorem integralPairing_apply (v w : C(X, ℂ)) :
    integralPairing μ v w = ∫ x, conj (v x) * w x ∂μ := rfl

/-- Interchanging the arguments conjugates the value. -/
theorem integralPairing_swap (v w : C(X, ℂ)) :
    integralPairing μ v w = conj (integralPairing μ w v) := by
  rw [integralPairing_apply, integralPairing_apply, ← integral_conj]
  simp only [map_mul, starRingEnd_self_apply, mul_comm]

/-- The real part of the pairing is symmetric. -/
theorem integralPairing_re_swap (v w : C(X, ℂ)) :
    (integralPairing μ v w).re = (integralPairing μ w v).re := by
  rw [integralPairing_swap, Complex.conj_re]

/-- The diagonal of the pairing is the integral of the squared norm. -/
theorem integralPairing_self (v : C(X, ℂ)) :
    integralPairing μ v v = (↑(∫ x, ‖v x‖ ^ 2 ∂μ) : ℂ) := by
  rw [integralPairing_apply, ← integral_complex_ofReal]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x ↦ ?_
  change conj (v x) * v x = ↑(‖v x‖ ^ 2)
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Positivity of the real part on the diagonal. -/
theorem integralPairing_nonneg (v : C(X, ℂ)) : 0 ≤ (integralPairing μ v v).re := by
  rw [integralPairing_self, Complex.ofReal_re]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- For a measure of full support a function nonzero at even one point has positive
squared integral norm. -/
theorem integralPairing_pos [μ.IsOpenPosMeasure] (v : C(X, ℂ)) {x : X} (hx : v x ≠ 0) :
    0 < (integralPairing μ v v).re := by
  rw [integralPairing_self, Complex.ofReal_re]
  have hc : Continuous (fun y ↦ ‖v y‖ ^ 2) := v.continuous.norm.pow 2
  exact integral_pos_of_integrable_nonneg_ne_zero (x := x) hc
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun _ ↦ sq_nonneg _) (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))

end ProCGroups.Duality.CompactCharacters
