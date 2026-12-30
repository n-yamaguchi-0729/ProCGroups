/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.CompactConvolution
public import Nyll.ProCGroups.Abelian.CompactIntegralPairing

/-!
# Translation and adjunction formulas for convolution

Moving a continuous linear functional through a vector-valued integral avoids
any product measurability assumption on the compact group.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Duality.CompactCharacters

open MeasureTheory
open scoped ComplexConjugate

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Involution on weights, sending a weight to its conjugate under inversion. -/
def adjointWeight (f : C(G, ℂ)) : C(G, ℂ) :=
  ⟨fun x ↦ conj (f x⁻¹), Complex.continuous_conj.comp (f.continuous.comp continuous_inv)⟩

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ]

/-- Pairing on the left commutes with a weighted orbit integral in the right variable. -/
theorem integralPairing_convolution (v f w : C(G, ℂ)) :
    integralPairing μ v (convolution μ f w) =
      ∫ y, f y * integralPairing μ v (translation y w) ∂μ := by
  rw [convolution_apply, ← (integralPairing μ v).integral_comp_comm
    (integrable_weighted_translation μ f w)]
  simp only [map_smul, smul_eq_mul]

/-- The convolution with the conjugate function at one detects the weight. -/
theorem convolution_star_one (f : C(G, ℂ)) :
    convolution μ f (star f) 1 = integralPairing μ f f := by
  rw [convolution_apply_apply, integralPairing_apply]
  simp only [mul_one, ContinuousMap.star_apply, Complex.star_def, mul_comm]

variable [μ.IsMulLeftInvariant]

/-- Left translating the output of a convolution translates its weight by the inverse. -/
theorem translate_mul_average (g : G) (f : C(G, ℂ)) :
    translate g * average μ f = average μ (translation g⁻¹ f) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousMap.ext
  intro x
  change convolution μ f v (g * x) = convolution μ (translation g⁻¹ f) v x
  rw [convolution_apply_apply, convolution_apply_apply]
  refine Eq.trans ?_ (integral_mul_left_eq_self
    (fun y ↦ translation g⁻¹ f y * v (y * x)) g)
  simp only [translation_apply, inv_mul_cancel_left, mul_assoc, mul_left_comm g]

/-- After multiplying by a fixed convolution operator the translations are
norm-continuous in the operator algebra. -/
theorem continuous_translate_mul_average (f : C(G, ℂ)) :
    Continuous (fun g : G ↦ translate g * average μ f) := by
  simp only [translate_mul_average]
  exact (average μ).continuous.comp ((continuous_translation f).comp continuous_inv)

/-- Transposition of translation is translation by the inverse. -/
theorem integralPairing_translation (g : G) (v w : C(G, ℂ)) :
    integralPairing μ (translation g v) w = integralPairing μ v (translation g⁻¹ w) := by
  rw [integralPairing_apply, integralPairing_apply]
  refine Eq.trans ?_ (integral_mul_left_eq_self
    (fun x ↦ conj (v x) * translation g⁻¹ w x) g)
  simp only [translation_apply, inv_mul_cancel_left]

/-- The adjoint of convolution is convolution by the involuted weight. -/
theorem integralPairing_convolution_adjoint [μ.IsInvInvariant] (f v w : C(G, ℂ)) :
    integralPairing μ (convolution μ f v) w =
      integralPairing μ v (convolution μ (adjointWeight f) w) := by
  rw [integralPairing_swap, integralPairing_convolution, integralPairing_convolution,
    ← integral_conj]
  refine Eq.trans ?_ (integral_inv_eq_self
    (fun y ↦ adjointWeight f y * integralPairing μ v (translation y w)) μ)
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y ↦ ?_
  change conj (f y * integralPairing μ w (translation y v)) =
    conj (f y⁻¹⁻¹) * integralPairing μ v (translation y⁻¹ w)
  rw [map_mul, inv_inv, ← integralPairing_swap, integralPairing_translation]

end ProCGroups.Duality.CompactCharacters
