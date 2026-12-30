/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ArithmeticMixedCongr
public import Nyll.ProCGroups.Abelian.ArithmeticMixedFirstMap
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient

/-! # A marked mixed comparison square on the full first quotients -/

public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u v

variable {P₁ P₂ Q₁ Q₂ : Type u}
  [Group P₁] [TopologicalSpace P₁] [IsTopologicalGroup P₁] [CompactSpace P₁] [T2Space P₁]
  [Group P₂] [TopologicalSpace P₂] [IsTopologicalGroup P₂] [CompactSpace P₂] [T2Space P₂]
  [Group Q₁] [TopologicalSpace Q₁] [IsTopologicalGroup Q₁] [T2Space Q₁]
  [Group Q₂] [TopologicalSpace Q₂] [IsTopologicalGroup Q₂] [T2Space Q₂]
  [CompactSpace Q₁]
  [CompactSpace Q₂]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (sigma : Set ℕ) (π₁ : P₁ →ₜ* Γ) (π₂ : P₂ →ₜ* Γ)
  (ρ₁ : Q₁ →ₜ* Γ) (ρ₂ : Q₂ →ₜ* Γ)
  [CompactSpace π₁.toMonoidHom.ker] [CompactSpace π₂.toMonoidHom.ker]
  [CompactSpace ρ₁.toMonoidHom.ker] [CompactSpace ρ₂.toMonoidHom.ker]
  (s₁ : P₁ →ₜ* Q₁) (s₂ : P₂ →ₜ* Q₂)
  (h₁ : ∀ x, ρ₁ (s₁ x) = π₁ x) (h₂ : ∀ x, ρ₂ (s₂ x) = π₂ x)

local notation "u₁" => arithmeticMap sigma π₁ ρ₁ s₁ (ContinuousMonoidHom.id Γ) h₁
local notation "u₂" => arithmeticMap sigma π₂ ρ₂ s₂ (ContinuousMonoidHom.id Γ) h₂

/-- A commuting square between marked mixed equivalences induces an actual
commuting square on their full arithmetic first quotients. -/
theorem firstEquivOfMarked_commutes_arithmeticMap
    (e : ArithmeticQuotient sigma π₁.toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma π₂.toMonoidHom.ker)
    (he : ∀ z, arithmeticProjection sigma π₂ (e z) = arithmeticProjection sigma π₁ z)
    (E : ArithmeticQuotient sigma ρ₁.toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma ρ₂.toMonoidHom.ker)
    (hE : ∀ z, arithmeticProjection sigma ρ₂ (E z) = arithmeticProjection sigma ρ₁ z)
    (hcomm : ∀ z, E (u₁ z) = u₂ (e z))
    (x : ArithmeticFirstQuotient π₁.toMonoidHom.ker) :
    firstEquivOfMarked sigma ρ₁ ρ₂ E hE (firstMapOverBase π₁ ρ₁ s₁ h₁ x) =
      firstMapOverBase π₂ ρ₂ s₂ h₂ (firstEquivOfMarked sigma π₁ π₂ e he x) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel π₁.toMonoidHom.ker) x
  let z := arithmeticMk sigma π₁.toMonoidHom.ker g
  exact (firstEquivOfMarked_firstProjection sigma ρ₁ ρ₂ E hE (u₁ z)).trans
    ((congrArg (firstProjection ρ₂.toMonoidHom.ker sigma) (hcomm z)).trans
      (firstProjection_markedMixedMap sigma π₁ π₂ ρ₂ s₂ h₂ e he g))

end ProCGroups.Abelian.MixedAbelianProSigma
