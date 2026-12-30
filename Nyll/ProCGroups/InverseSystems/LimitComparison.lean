/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.InverseSystems.Basic

/-!
# Recognizing and comparing inverse limits

Ribes–Zalesskii, Proposition 1.1.1. An abstract cone is limiting exactly
when it is homeomorphic over the stages to the compatible-family model.
The resulting comparison between two limiting cones is unique even if
their carriers are in different universes.
-/

@[expose] public section

namespace ProCGroups.InverseSystems.InverseSystem

variable {I : Type*} [Preorder I] {S : InverseSystem (I := I)}
  {L M : Type*} [TopologicalSpace L] [TopologicalSpace M]
  {π : ∀ i, L → S.X i} {ρ : ∀ i, M → S.X i}

/-- A comparison with the concrete model that is a homeomorphism
exhibits the given family as an inverse limit. -/
theorem isInverseLimit_of_homeomorph (e : L ≃ₜ S.inverseLimit)
    (he : ∀ i x, S.projection i (e x) = π i x) : S.IsInverseLimit π := by
  have he' (i) : π i = S.projection i ∘ e := (funext (he i)).symm
  constructor
  · intro i
    rw [he']
    exact (S.continuous_projection i).comp e.continuous
  · intro i j h
    funext x
    exact (congrArg (S.map h) (he j x).symm).trans
      ((S.projection_compatible (e x) i j h).trans (he i x))
  · intro Y _ ψ hψ hc
    refine ⟨e.symm ∘ S.inverseLimitLift ψ hc, ⟨e.symm.continuous.comp
      (S.continuous_inverseLimitLift ψ hψ hc), ?_⟩, ?_⟩
    · intro i
      funext y
      rw [Function.comp_apply, Function.comp_apply, ← he, e.apply_symm_apply]
      rfl
    · intro g hg
      funext y
      apply e.injective
      rw [Function.comp_apply, e.apply_symm_apply]
      exact S.ext fun i ↦ (he i (g y)).trans (congrFun (hg.2 i) y)

namespace IsInverseLimit

/-- Projections of any limiting cone separate points. -/
theorem eq_of_proj_eq (hπ : S.IsInverseLimit π) {x y : L} (h : ∀ i, π i x = π i y) :
    x = y := hπ.homeomorphToInverseLimit.injective (S.ext h)

/-- Universality with a source in an arbitrary universe. -/
theorem existsUnique_continuous (hπ : S.IsInverseLimit π)
    (hρ : ∀ i, Continuous (ρ i)) (hc : S.CompatibleMaps ρ) :
    ∃! f : M → L, Continuous f ∧ ∀ i, π i ∘ f = ρ i := by
  let e := hπ.homeomorphToInverseLimit
  let φ := e.symm ∘ S.inverseLimitLift ρ hc
  have hφ (i : I) : π i ∘ φ = ρ i := by
    funext x
    exact congrArg (S.projection i) (e.apply_symm_apply (S.inverseLimitLift ρ hc x))
  refine ⟨φ, ⟨e.symm.continuous.comp (S.continuous_inverseLimitLift ρ hρ hc), hφ⟩, ?_⟩
  exact fun _ hg ↦ funext fun x ↦ hπ.eq_of_proj_eq fun i ↦
    congrFun ((hg.2 i).trans (hφ i).symm) x

/-- The canonical comparison commutes with all projections. -/
theorem homeomorph_fac (hπ : S.IsInverseLimit π) (hρ : S.IsInverseLimit ρ) (i : I) (x : L) :
    ρ i (hπ.homeomorph hρ x) = π i x :=
  congrArg (S.projection i) (hρ.homeomorphToInverseLimit.apply_symm_apply
    (hπ.homeomorphToInverseLimit x))

/-- **Ribes–Zalesskii, Proposition 1.1.1(b), spaces.** There is a unique
homeomorphism between inverse limits inducing the identity on the stages. -/
theorem existsUnique_homeomorph (hπ : S.IsInverseLimit π) (hρ : S.IsInverseLimit ρ) :
    ∃! e : L ≃ₜ M, ∀ i x, ρ i (e x) = π i x := by
  refine ⟨hπ.homeomorph hρ, hπ.homeomorph_fac hρ, ?_⟩
  exact fun _ he ↦ Homeomorph.ext fun x ↦ hρ.eq_of_proj_eq fun i ↦
    (he i x).trans (hπ.homeomorph_fac hρ i x).symm

end IsInverseLimit

end ProCGroups.InverseSystems.InverseSystem
