/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.TranslationCharacters
public import Nyll.ProCGroups.Abelian.FiniteBidual
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.UrysohnsLemma

/-!
# Continuous characters separate points of compact Hausdorff abelian groups

If a translation moves a continuous function, the difference of the corresponding
convolution operators is detected by an algebra character. Its restriction to the
translation group is a continuous circle character which detects that translation.
No total disconnectedness or second countability is required.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Duality

open CompactCharacters MeasureTheory

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- A translation moving a function is detected by a continuous group character. -/
theorem exists_character_of_moved_weight [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] [μ.IsMulLeftInvariant]
    [μ.IsInvInvariant] (g : G) (f : C(G, ℂ)) (hf : f g⁻¹ ≠ f 1) :
    ∃ χ : PontryaginDual G, χ g ≠ 1 := by
  have h : (translation g⁻¹ f - f) 1 ≠ 0 := by
    rw [sub_apply, translation_apply, mul_one]
    exact sub_ne_zero.mpr hf
  obtain ⟨ξ, hξ⟩ := exists_character_average μ _ h
  rw [map_sub, ← translate_mul_average, map_sub, map_mul] at hξ
  have hn : ξ (average μ f) ≠ 0 := by
    intro he
    rw [he, mul_zero, sub_self] at hξ
    exact hξ rfl
  refine ⟨translationCharacter μ ξ f hn, ?_⟩
  intro he
  have he' : ξ (translate g) = 1 := (congrArg Subtype.val he).trans Circle.coe_one
  rw [he', one_mul, sub_self] at hξ
  exact hξ rfl

variable [T2Space G]

/-- Continuous characters of a compact Hausdorff abelian group detect every
nonidentity element. This is the compact abelian character separation needed
in Ribes–Zalesskii, Proposition 5.1.2. -/
theorem exists_compact_character_not_one {g : G} (hg : g ≠ 1) :
    ∃ χ : PontryaginDual G, χ g ≠ 1 := by
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  obtain ⟨u, hu, hv, _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := g⁻¹)) (isClosed_singleton (x := (1 : G)))
    (Set.disjoint_singleton.mpr (inv_ne_one.mpr hg))
  let f : C(G, ℂ) := ⟨fun x ↦ (u x : ℂ), Complex.continuous_ofReal.comp u.continuous⟩
  apply exists_character_of_moved_weight Measure.haar g f
  have h₀ : u g⁻¹ = 0 := hu rfl
  have h₁ : u 1 = 1 := hv rfl
  change (u g⁻¹ : ℂ) ≠ (u 1 : ℂ)
  rw [h₀, h₁, Complex.ofReal_zero, Complex.ofReal_one]
  exact zero_ne_one

/-- Point separation by continuous characters for an arbitrary compact Hausdorff
abelian group. -/
theorem compact_characters_separate {x y : G} (h : ∀ χ : PontryaginDual G, χ x = χ y) :
    x = y := by
  by_contra hne
  obtain ⟨χ, hχ⟩ := exists_compact_character_not_one (div_ne_one.mpr hne)
  exact hχ ((map_div χ x y).trans (div_eq_one.mpr (h χ)))

/-- The canonical continuous map from a compact Hausdorff abelian group into its
bidual is a topological embedding. -/
theorem compact_bidualEvaluation_isEmbedding : Topology.IsEmbedding (bidualEvaluation G) :=
  ((bidualEvaluation G).continuous.isClosedEmbedding fun _ _ he ↦
    compact_characters_separate fun χ ↦ congrArg
      (fun η : PontryaginDual (PontryaginDual G) ↦ η χ) he).isEmbedding

end ProCGroups.Duality
