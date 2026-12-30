/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ArithmeticMixedCongr
public import Nyll.ProCGroups.Abelian.ArithmeticMixedFirstMap
public import Nyll.ProCGroups.Abelian.ArithmeticMixedFirstSquare
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotientTransitivity

/-! # The full first square after reducing the derived prime set -/

public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u v

variable {P₁ P₂ Q₁ Q₂ : Type u}
  [Group P₁] [TopologicalSpace P₁] [IsTopologicalGroup P₁] [CompactSpace P₁] [T2Space P₁]
  [Group P₂] [TopologicalSpace P₂] [IsTopologicalGroup P₂] [CompactSpace P₂] [T2Space P₂]
  [Group Q₁] [TopologicalSpace Q₁] [IsTopologicalGroup Q₁] [T2Space Q₁]
  [Group Q₂] [TopologicalSpace Q₂] [IsTopologicalGroup Q₂] [T2Space Q₂]
  [CompactSpace Q₁] [CompactSpace Q₂]
  [TotallyDisconnectedSpace P₁] [TotallyDisconnectedSpace P₂]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
  {sigma tau : Set ℕ} (hsub : tau ⊆ sigma)
  (π₁ : P₁ →ₜ* Γ) (π₂ : P₂ →ₜ* Γ)
  (ρ₁ : Q₁ →ₜ* Γ) (ρ₂ : Q₂ →ₜ* Γ)
  [CompactSpace π₁.toMonoidHom.ker] [CompactSpace π₂.toMonoidHom.ker]
  [CompactSpace ρ₁.toMonoidHom.ker] [CompactSpace ρ₂.toMonoidHom.ker]
  (s₁ : P₁ →ₜ* Q₁) (s₂ : P₂ →ₜ* Q₂)
  (h₁ : ∀ x, ρ₁ (s₁ x) = π₁ x) (h₂ : ∀ x, ρ₂ (s₂ x) = π₂ x)

local notation "u₁" => arithmeticMap tau π₁ ρ₁ s₁ (ContinuousMonoidHom.id Γ) h₁
local notation "u₂" => arithmeticMap tau π₂ ρ₂ s₂ (ContinuousMonoidHom.id Γ) h₂

/-- A mixed comparison square after shrinking the derived prime set retains
the first equivalence of the original mixed map. -/
theorem firstEquivOfMarked_commutes_arithmeticMap_of_subset
    (e : ArithmeticQuotient sigma π₁.toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma π₂.toMonoidHom.ker)
    (he : ∀ z, arithmeticProjection sigma π₂ (e z) = arithmeticProjection sigma π₁ z)
    (E : ArithmeticQuotient tau ρ₁.toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient tau ρ₂.toMonoidHom.ker)
    (hE : ∀ z, arithmeticProjection tau ρ₂ (E z) = arithmeticProjection tau ρ₁ z)
    (hcomm : ∀ z, E (u₁ (arithmeticChangeSigma hsub π₁ z)) =
      u₂ (arithmeticChangeSigma hsub π₂ (e z)))
    (x : ArithmeticFirstQuotient π₁.toMonoidHom.ker) :
    firstEquivOfMarked tau ρ₁ ρ₂ E hE (firstMapOverBase π₁ ρ₁ s₁ h₁ x) =
      firstMapOverBase π₂ ρ₂ s₂ h₂ (firstEquivOfMarked sigma π₁ π₂ e he x) := by
  obtain ⟨a, ha, hchange, hfirst⟩ := exists_arithmeticMixedEquiv_of_subset π₁ π₂ hsub e he
  have hs (z) : E (u₁ z) = u₂ (a z) := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticKernel tau π₁.toMonoidHom.ker) z
    let y := arithmeticMk sigma π₁.toMonoidHom.ker g
    exact (hcomm y).trans (congrArg u₂ (hchange y).symm)
  rw [← hfirst]
  exact firstEquivOfMarked_commutes_arithmeticMap
    tau π₁ π₂ ρ₁ ρ₂ s₁ s₂ h₁ h₂ a ha E hE hs x

end ProCGroups.Abelian.MixedAbelianProSigma
