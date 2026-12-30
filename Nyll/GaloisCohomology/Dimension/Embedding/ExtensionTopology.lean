/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Embedding.TwistedExtension

/-!
# Topological extensions realizing splitting problems

The projection of the twisted product is a continuous epimorphism.
It has a continuous homomorphic section if and only if the factor set
splits.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopRep ContRepresentation

namespace ContinuousCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]
  {A : TopRep.{u} ℤ G}

namespace FactorSet

namespace Extension

variable {c : FactorSet A} {hc : c.Normalized}

/-- Projection to the coefficient coordinate is continuous. -/
theorem continuous_coeff : Continuous (fun x : c.Extension hc ↦ x.coeff) :=
  continuous_fst.comp (homeomorphProd c hc).continuous

/-- Projection to the base coordinate is continuous. -/
theorem continuous_base : Continuous (fun x : c.Extension hc ↦ x.base) :=
  continuous_snd.comp (homeomorphProd c hc).continuous

/-- Joint continuity of the representation action gives continuous
group operations on the extension. -/
theorem isTopologicalGroup [IsTopologicalGroup G] (c : FactorSet A) (hc : c.Normalized)
    (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2)) : IsTopologicalGroup (c.Extension hc) := by
  have h₁ := continuous_coeff (hc := hc)
  have h₂ := continuous_base (hc := hc)
  have : ContinuousMul (c.Extension hc) := by
    constructor
    rw [continuous_induced_rng]
    have hl := h₂.comp (continuous_fst (Y := c.Extension hc))
    have hr := h₂.comp (continuous_snd (X := c.Extension hc))
    have ha := hA.comp (hl.prodMk (h₁.comp continuous_snd))
    exact (((h₁.comp continuous_fst).add ha).add (c.continuous.comp (hl.prodMk hr))).prodMk
      (hl.mul hr)
  have : ContinuousInv (c.Extension hc) := by
    constructor
    rw [continuous_induced_rng]
    exact ((hA.comp (h₂.inv.prodMk h₁)).neg.sub (c.continuous.comp
      (h₂.inv.prodMk h₂))).prodMk h₂.inv
  exact IsTopologicalGroup.mk

/-- Canonical epimorphism onto the base group. -/
def projection (c : FactorSet A) (hc : c.Normalized) : c.Extension hc →ₜ* G where
  toFun x := x.base
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_base

/-- The map onto G has a set-theoretic section with zero coefficient. -/
theorem projection_surjective (c : FactorSet A) (hc : c.Normalized) :
    Function.Surjective (projection c hc) :=
  fun x ↦ ⟨⟨0, x⟩, rfl⟩

/-- A homomorphic section determines a solution of the splitting
equation and conversely. -/
theorem splits_iff_section (c : FactorSet A) (hc : c.Normalized) :
    c.Splits ↔ ∃ s : G →ₜ* c.Extension hc,
      (projection c hc).comp s = ContinuousMonoidHom.id G := by
  constructor
  · rintro ⟨b, hb⟩
    let s : G →ₜ* c.Extension hc :=
      { toFun g := ⟨b g, g⟩
        map_one' := by
          have he := hb 1 1
          rw [one_mul, act_one, show c.value 1 1 = 0 from hc, add_zero] at he
          exact ext (add_eq_left.mp he.symm) rfl
        map_mul' g h := ext (hb g h) rfl
        continuous_toFun := continuous_induced_rng.mpr (b.continuous.prodMk continuous_id) }
    exact ⟨s, rfl⟩
  rintro ⟨s, hs⟩
  have he (g : G) : (s g).base = g :=
    DFunLike.congr_fun hs g
  refine ⟨⟨fun g ↦ (s g).coeff, continuous_coeff.comp s.continuous⟩, fun g h ↦ ?_⟩
  change (s (g * h)).coeff = (s g).coeff + A.ρ g (s h).coeff + c.value g h
  rw [map_mul]
  change (s g).coeff + A.ρ (s g).base (s h).coeff + c.value (s g).base (s h).base = _
  rw [he, he]

end Extension
end FactorSet
end ContinuousCohomology
