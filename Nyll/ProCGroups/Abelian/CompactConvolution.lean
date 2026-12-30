/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.TranslationOperators
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Continuous convolution operators

The integral of a translated vector, weighted by a continuous function, is a
continuous function. The resulting operator is bounded in the uniform norm
and depends continuously on its weight. The vector-valued integrals here only
use continuity on a compact space, with no countability condition on the group.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Duality.CompactCharacters

open MeasureTheory

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ]

/-- Integrability of a continuous weighted orbit in the space of continuous functions. -/
theorem integrable_weighted_translation (f v : C(G, ℂ)) :
    Integrable (fun y ↦ f y • translation y v) μ :=
  (f.continuous.smul (continuous_translation v)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Convolution as a bilinear map before imposing the uniform norm. -/
def convolutionLinear : C(G, ℂ) →ₗ[ℂ] C(G, ℂ) →ₗ[ℂ] C(G, ℂ) :=
  LinearMap.mk₂ ℂ (fun f v ↦ ∫ y, f y • translation y v ∂μ)
    (by
      intro f g v
      simp only [add_apply, add_smul]
      exact integral_add (integrable_weighted_translation μ f v)
        (integrable_weighted_translation μ g v))
    (by
      intro c f v
      simp only [smul_apply, smul_eq_mul, mul_smul]
      exact integral_smul c _)
    (by
      intro f v w
      simp only [map_add, smul_add]
      exact integral_add (integrable_weighted_translation μ f v)
        (integrable_weighted_translation μ f w))
    (by
      intro c f v
      simp only [map_smul, smul_comm _ c]
      exact integral_smul c _)

/-- Uniform bound for the weighted orbit integral. -/
theorem norm_convolutionLinear_le (f v : C(G, ℂ)) :
    ‖convolutionLinear μ f v‖ ≤ μ.real Set.univ * ‖f‖ * ‖v‖ := by
  rw [mul_assoc, mul_comm (μ.real _)]
  apply norm_integral_le_of_norm_le_const
  refine Filter.Eventually.of_forall fun y ↦ ?_
  rw [norm_smul]
  have ht : ‖translation y v‖ ≤ ‖v‖ :=
    ((translation y).le_opNorm v).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_translation_le y))
  exact mul_le_mul (f.norm_coe_le_norm y) ht (norm_nonneg _) (norm_nonneg _)

/-- Convolution operators with the operator norm. -/
def convolution : C(G, ℂ) →L[ℂ] C(G, ℂ) →L[ℂ] C(G, ℂ) :=
  (convolutionLinear μ).mkContinuous₂ (μ.real Set.univ) (norm_convolutionLinear_le μ)

/-- The operator applied to a vector is its weighted orbit integral. -/
theorem convolution_apply (f v : C(G, ℂ)) :
    convolution μ f v = ∫ y, f y • translation y v ∂μ := rfl

/-- Evaluating the integral gives the ordinary scalar convolution formula. -/
theorem convolution_apply_apply (f v : C(G, ℂ)) (x : G) :
    convolution μ f v x = ∫ y, f y * v (y * x) ∂μ :=
  ContinuousMap.integral_apply (integrable_weighted_translation μ f v) x

/-- A weighted orbit integral commutes with every operator commuting with translations. -/
theorem convolution_mem_operatorAlgebra (f : C(G, ℂ)) :
    convolution μ f ∈ operatorAlgebra G := by
  apply (Subalgebra.mem_centralizer_iff ℂ).mpr
  intro L hL
  apply ContinuousLinearMap.ext
  intro v
  change L (convolution μ f v) = convolution μ f (L v)
  rw [convolution_apply, convolution_apply, ← L.integral_comp_comm
    (integrable_weighted_translation μ f v)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y ↦ ?_
  have he : translation y * L = L * translation y :=
    Set.mem_centralizer_iff.mp hL (translation y) ⟨y, rfl⟩
  exact (map_smul L (f y) (translation y v)).trans
    (congrArg (fun T : C(G, ℂ) →L[ℂ] C(G, ℂ) ↦ f y • T v) he.symm)

/-- Convolution as a continuous linear map into the translation bicommutant. -/
def average : C(G, ℂ) →L[ℂ] operatorAlgebra G where
  toFun f := ⟨convolution μ f, convolution_mem_operatorAlgebra μ f⟩
  map_add' f g := Subtype.ext (map_add (convolution μ) f g)
  map_smul' r f := Subtype.ext (map_smul (convolution μ) r f)
  cont := (convolution μ).continuous.subtype_mk _

end ProCGroups.Duality.CompactCharacters
