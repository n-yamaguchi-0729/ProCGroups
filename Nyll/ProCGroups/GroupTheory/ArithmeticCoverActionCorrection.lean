/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-! # Strict coefficient actions for paired arithmetic cover models -/

@[expose] public section

noncomputable section

namespace ProCGroups

/-- The two label comparisons differ by a specified inner automorphism of
the common coefficient group. Its action on the target corrects the very
same primary comparison to preserve the actual coefficient labels. -/
theorem exists_equivariantContinuousMulEquiv_of_conjugate_labels
    {Γ A B : Type*} [Group Γ] [Group A] [Group B]
    [TopologicalSpace A] [TopologicalSpace B]
    (ρ : Γ →* MulAut A) (τ : Γ →* MulAut B)
    (e : A ≃ₜ* B) (c : Γ) (hc : Continuous (τ c)) (hc' : Continuous (τ c⁻¹))
    (he : ∀ σ x, e (ρ σ x) = τ (c * σ * c⁻¹) (e x)) :
    ∃ E : A ≃ₜ* B, (∀ x, E x = τ c⁻¹ (e x)) ∧
      ∀ σ x, E (ρ σ x) = τ σ (E x) := by
  let i : B ≃ₜ* B :=
    { toMulEquiv := τ c⁻¹
      continuous_toFun := hc'
      continuous_invFun := by
        change Continuous ((τ c⁻¹).symm : B → B)
        rw [map_inv]
        exact hc }
  refine ⟨e.trans i, fun _ => rfl, ?_⟩
  intro σ x
  change τ c⁻¹ (e (ρ σ x)) = τ σ (τ c⁻¹ (e x))
  rw [he]
  have h : c⁻¹ * (c * σ * c⁻¹) = σ * c⁻¹ := by
    rw [mul_assoc c σ c⁻¹, inv_mul_cancel_left]
  have hmul : τ c⁻¹ * τ (c * σ * c⁻¹) = τ σ * τ c⁻¹ := by
    rw [← map_mul, ← map_mul, h]
  exact DFunLike.congr_fun hmul (e x)

end ProCGroups
