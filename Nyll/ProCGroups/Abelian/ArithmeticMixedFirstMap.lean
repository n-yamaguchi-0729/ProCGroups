/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ArithmeticMixedCongr
public import Nyll.ProCGroups.Abelian.FirstAbelianCovers
public import Nyll.ProCGroups.Abelian.FirstQuotientFunctoriality
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient

/-! # The first layer of a marked mixed map followed by a quotient -/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u v

variable {P₁ P₂ Q : Type u}
  [Group P₁] [TopologicalSpace P₁] [IsTopologicalGroup P₁]
  [Group P₂] [TopologicalSpace P₂] [IsTopologicalGroup P₂]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (sigma : Set ℕ) (π₁ : P₁ →ₜ* Γ) (π₂ : P₂ →ₜ* Γ) (ρ : Q →ₜ* Γ)
  (s : P₂ →ₜ* Q) (hs : ∀ x, ρ (s x) = π₂ x)

/-- The induced first map for a homomorphism preserving the marking. -/
def firstMapOverBase :
    ArithmeticFirstQuotient π₂.toMonoidHom.ker →ₜ*
      ArithmeticFirstQuotient ρ.toMonoidHom.ker :=
  arithmeticFirstMap π₂.toMonoidHom.ker ρ.toMonoidHom.ker s (fun x hx => (hs x).trans hx)

/-- The first map keeps the original representative. -/
theorem firstMapOverBase_apply_mk (x : P₂) :
    firstMapOverBase π₂ ρ s hs (arithmeticFirstMk π₂.toMonoidHom.ker x) =
      arithmeticFirstMk ρ.toMonoidHom.ker (s x) := rfl

variable [CompactSpace π₁.toMonoidHom.ker] [CompactSpace π₂.toMonoidHom.ker]
  [CompactSpace ρ.toMonoidHom.ker]
  (e : ArithmeticQuotient sigma π₁.toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma π₂.toMonoidHom.ker)

/-- The original source map through its mixed quotient, the marked equivalence
and finally the induced arithmetic quotient map. -/
def markedMixedMap : P₁ →ₜ* ArithmeticQuotient sigma ρ.toMonoidHom.ker :=
  (arithmeticMap sigma π₂ ρ s (ContinuousMonoidHom.id Γ) hs).comp
    ((ContinuousMonoidHom.ofClass e).comp
      (arithmeticMk sigma π₁.toMonoidHom.ker))

/-- Passing this composite to the full first quotient is exactly the map
through the recovered first equivalence and the target first map. -/
theorem firstProjection_markedMixedMap
    [T2Space P₁] [T2Space P₂] [CompactSpace P₁] [CompactSpace P₂]
    (he : ∀ z, arithmeticProjection sigma π₂ (e z) = arithmeticProjection sigma π₁ z)
    (x : P₁) :
    firstProjection ρ.toMonoidHom.ker sigma (markedMixedMap sigma π₁ π₂ ρ s hs e x) =
      firstMapOverBase π₂ ρ s hs
        (firstEquivOfMarked sigma π₁ π₂ e he (arithmeticFirstMk π₁.toMonoidHom.ker x)) := by
  have h (z) : firstProjection ρ.toMonoidHom.ker sigma
        (arithmeticMap sigma π₂ ρ s (ContinuousMonoidHom.id Γ) hs z) =
      firstMapOverBase π₂ ρ s hs (firstProjection π₂.toMonoidHom.ker sigma z) := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticKernel sigma π₂.toMonoidHom.ker) z
    rfl
  let z := arithmeticMk sigma π₁.toMonoidHom.ker x
  exact (h (e z)).trans (congrArg (firstMapOverBase π₂ ρ s hs)
    (firstEquivOfMarked_firstProjection sigma π₁ π₂ e he z).symm)

end ProCGroups.Abelian.MixedAbelianProSigma
