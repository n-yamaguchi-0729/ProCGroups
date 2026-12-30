/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ArithmeticMixedCongr
public import Nyll.ProCGroups.Abelian.ArithmeticMixedDescent
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-! # Descending marked mixed equivalences along two surjections -/

public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u v

variable {P₁ P₂ Q₁ Q₂ : Type u}
  [Group P₁] [TopologicalSpace P₁] [IsTopologicalGroup P₁] [CompactSpace P₁]
  [Group P₂] [TopologicalSpace P₂] [IsTopologicalGroup P₂] [CompactSpace P₂]
  [Group Q₁] [TopologicalSpace Q₁] [IsTopologicalGroup Q₁] [T2Space Q₁]
  [Group Q₂] [TopologicalSpace Q₂] [IsTopologicalGroup Q₂] [T2Space Q₂]
  [CompactSpace Q₁] [TotallyDisconnectedSpace Q₁]
  [CompactSpace Q₂] [TotallyDisconnectedSpace Q₂]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
  (sigma : Set ℕ) (π₁ : P₁ →ₜ* Γ) (π₂ : P₂ →ₜ* Γ)
  (ρ₁ : Q₁ →ₜ* Γ) (ρ₂ : Q₂ →ₜ* Γ)
  [CompactSpace π₁.toMonoidHom.ker] [CompactSpace π₂.toMonoidHom.ker]
  [CompactSpace ρ₁.toMonoidHom.ker] [CompactSpace ρ₂.toMonoidHom.ker]
  (s₁ : P₁ →ₜ* Q₁) (s₂ : P₂ →ₜ* Q₂)
  (hs₁ : Function.Surjective s₁) (hs₂ : Function.Surjective s₂)
  (h₁ : ∀ x, ρ₁ (s₁ x) = π₁ x) (h₂ : ∀ x, ρ₂ (s₂ x) = π₂ x)

local notation "u₁" => arithmeticMap sigma π₁ ρ₁ s₁ (ContinuousMonoidHom.id Γ) h₁
local notation "u₂" => arithmeticMap sigma π₂ ρ₂ s₂ (ContinuousMonoidHom.id Γ) h₂

include hs₁ hs₂ in
/-- Descent along the original marked surjections. Only the original kernels must
vanish in the opposite mixed quotient, in both directions. -/
theorem exists_arithmeticMap_equiv_of_ker_le
    (e : ArithmeticQuotient sigma π₁.toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma π₂.toMonoidHom.ker)
    (he : ∀ z, arithmeticProjection sigma π₂ (e z) = arithmeticProjection sigma π₁ z)
    (hk : ∀ g, s₁ g = 1 → u₂ (e (arithmeticMk sigma π₁.toMonoidHom.ker g)) = 1)
    (hl : ∀ g, s₂ g = 1 → u₁ (e.symm (arithmeticMk sigma π₂.toMonoidHom.ker g)) = 1) :
    ∃ E : ArithmeticQuotient sigma ρ₁.toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma ρ₂.toMonoidHom.ker,
      (∀ z, E (u₁ z) = u₂ (e z)) ∧
      ∀ z, arithmeticProjection sigma ρ₂ (E z) = arithmeticProjection sigma ρ₁ z := by
  have he' (z) : arithmeticProjection sigma π₁ (e.symm z) =
      arithmeticProjection sigma π₂ z :=
    (he (e.symm z)).symm.trans (congrArg (arithmeticProjection sigma π₂) (e.apply_symm_apply z))
  let r := (u₂).comp (ContinuousMonoidHom.ofClass e)
  let t := (u₁).comp (ContinuousMonoidHom.ofClass e.symm)
  have hr (z) : arithmeticProjection sigma ρ₂ (r z) = arithmeticProjection sigma π₁ z :=
    (arithmeticMap_over_base sigma π₂ ρ₂ s₂ (ContinuousMonoidHom.id Γ) h₂ (e z)).trans (he z)
  have ht (z) : arithmeticProjection sigma ρ₁ (t z) = arithmeticProjection sigma π₂ z :=
    (arithmeticMap_over_base sigma π₁ ρ₁ s₁ (ContinuousMonoidHom.id Γ) h₁
      (e.symm z)).trans (he' z)
  obtain ⟨f, hf, hb⟩ := exists_arithmeticMap_factor_of_ker_le
    sigma π₁ ρ₁ ρ₂ s₁ hs₁ h₁ r hr (fun g hg => hk g hg)
  obtain ⟨g, hg, -⟩ := exists_arithmeticMap_factor_of_ker_le
    sigma π₂ ρ₂ ρ₁ s₂ hs₂ h₂ t ht (fun y hy => hl y hy)
  have hf' (z) : f (u₁ z) = u₂ (e z) := hf z
  have hg' (z) : g (u₂ z) = u₁ (e.symm z) := hg z
  have hleft : Function.LeftInverse g f := by
    intro x
    obtain ⟨z, rfl⟩ := arithmeticMap_surjective
      sigma π₁ ρ₁ s₁ (ContinuousMonoidHom.id Γ) h₁ hs₁ x
    rw [hf', hg', e.symm_apply_apply]
  have hright : Function.RightInverse g f := by
    intro y
    obtain ⟨z, rfl⟩ := arithmeticMap_surjective
      sigma π₂ ρ₂ s₂ (ContinuousMonoidHom.id Γ) h₂ hs₂ y
    rw [hg', hf', e.apply_symm_apply]
  exact ⟨ContinuousMulEquiv.ofHomInv f g hleft hright, hf', hb⟩

end ProCGroups.Abelian.MixedAbelianProSigma
