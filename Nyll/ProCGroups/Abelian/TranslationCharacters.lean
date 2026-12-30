/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.SymmetricOperatorCharacters
public import Nyll.ProCGroups.Abelian.ConvolutionAdjoint
public import Mathlib.Topology.Algebra.PontryaginDual

/-!
# From algebra characters to continuous group characters

A character of the translation bicommutant gives unit complex numbers on the
translations. When it detects a convolution operator, these values are continuous
on the group. Every nonzero convolution weight gives such a character.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Duality.CompactCharacters

open MeasureTheory WeakDual

/-- A character of a complex Banach algebra is contractive. -/
theorem norm_character_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (ξ : characterSpace ℂ A) (a : A) : ‖ξ a‖ ≤ ‖a‖ :=
  spectrum.norm_le_norm_of_mem (CharacterSpace.apply_mem_spectrum ξ a)

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Algebra characters have unit modulus on translation operators. -/
theorem norm_character_translate (ξ : characterSpace ℂ (operatorAlgebra G)) (g : G) :
    ‖ξ (translate g)‖ = 1 := by
  have hs (x : G) : ‖ξ (translate x)‖ ≤ 1 :=
    (norm_character_le ξ (translate x)).trans (norm_translation_le x)
  apply le_antisymm (hs g)
  have h : ξ (translate g) * ξ (translate g⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  calc
    1 = ‖ξ (translate g) * ξ (translate g⁻¹)‖ := by rw [h, norm_one]
    _ ≤ ‖ξ (translate g)‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hs g⁻¹)

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ]
  [μ.IsMulLeftInvariant]

/-- Multiplication by a detected convolution operator supplies continuity of the
algebra character on the translations. -/
theorem continuous_character_translate (ξ : characterSpace ℂ (operatorAlgebra G))
    (f : C(G, ℂ)) (hf : ξ (average μ f) ≠ 0) :
    Continuous (fun g : G ↦ ξ (translate g)) := by
  have hc : Continuous (fun a : operatorAlgebra G ↦ ξ a) :=
    (WeakDual.toStrongDual ξ.val).continuous
  have he : (fun g : G ↦ ξ (translate g)) =
      (fun g : G ↦ ξ (translate g * average μ f) / ξ (average μ f)) := by
    funext g
    rw [map_mul, mul_div_cancel_right₀ _ hf]
  rw [he]
  exact (hc.comp (continuous_translate_mul_average μ f)).div_const _

/-- The group character obtained from an algebra character detecting a convolution. -/
def translationCharacter (ξ : characterSpace ℂ (operatorAlgebra G))
    (f : C(G, ℂ)) (hf : ξ (average μ f) ≠ 0) : PontryaginDual G where
  toFun g := ⟨ξ (translate g), mem_sphere_zero_iff_norm.mpr (norm_character_translate ξ g)⟩
  map_one' := Circle.ext (by
    change ξ (translate 1) = ↑(1 : Circle)
    rw [map_one, map_one, Circle.coe_one])
  map_mul' g h := Circle.ext ((congrArg ξ (map_mul translate g h)).trans
    (map_mul ξ (translate g) (translate h)))
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_character_translate μ ξ f hf

/-- A nonzero continuous weight gives a convolution detected by a character of
the operator algebra. -/
theorem exists_character_average [μ.IsOpenPosMeasure] [μ.IsInvInvariant]
    (f : C(G, ℂ)) {x : G} (hx : f x ≠ 0) :
    ∃ ξ : characterSpace ℂ (operatorAlgebra G), ξ (average μ f) ≠ 0 := by
  refine exists_character_of_adjoint (integralPairing μ) (integralPairing_re_swap μ)
    (integralPairing_nonneg μ) (operatorAlgebra G) operatorAlgebra_comm
    (average μ f) (average μ (adjointWeight f)) ?_ (star f) ?_
  · intro v w
    exact congrArg Complex.re (integralPairing_convolution_adjoint μ f v w)
  · apply integralPairing_pos μ _ (x := 1)
    change convolution μ f (star f) 1 ≠ 0
    rw [convolution_star_one]
    intro he
    have hp := integralPairing_pos μ f hx
    rw [he, Complex.zero_re] at hp
    exact lt_irrefl _ hp

end ProCGroups.Duality.CompactCharacters
