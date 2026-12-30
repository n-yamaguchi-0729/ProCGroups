/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FirstMapInnerLift
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient

/-! # The arithmetic first map of an equivalence compared after projection -/

public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u v

variable {P₁ P₂ Q : Type u} {Γ : Type v}
  [Group P₁] [TopologicalSpace P₁] [IsTopologicalGroup P₁]
  [Group P₂] [TopologicalSpace P₂] [IsTopologicalGroup P₂]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [Group Γ] [TopologicalSpace Γ]
  (π₁ : P₁ →ₜ* Γ) (π₂ : P₂ →ₜ* Γ) (ρ : Q →ₜ* Γ)
  (s : P₂ →ₜ* Q) (hs : ∀ y, ρ (s y) = π₂ y)

local notation "A₁" => ArithmeticFirstQuotient π₁.toMonoidHom.ker
local notation "A₂" => ArithmeticFirstQuotient π₂.toMonoidHom.ker
local notation "q" => firstMapOverBase π₂ ρ s hs

/-- The comparison on projected representatives implies compatibility of the
actual equivalence with the original arithmetic labels. The resulting first
equivalence retains the same comparison element. -/
theorem exists_firstMap_of_projected_inner
    (e : A₁ ≃ₜ* A₂)
    (he : ∀ g, arithmeticFirstProjection π₂ (e g) = arithmeticFirstProjection π₁ g)
    (T : P₁ ≃ₜ* P₂) (δ : (arithmeticFirstProjection ρ).toMonoidHom.ker)
    (hδ : ∀ g, arithmeticFirstMk ρ.toMonoidHom.ker (s (T g)) =
      δ.val⁻¹ * q (e (arithmeticFirstMk π₁.toMonoidHom.ker g)) * δ.val) :
    ∃ f : A₁ ≃ₜ* A₂,
      (∀ g, f (arithmeticFirstMk π₁.toMonoidHom.ker g) =
        arithmeticFirstMk π₂.toMonoidHom.ker (T g)) ∧
      (∀ x, arithmeticFirstProjection π₂ (f x) = arithmeticFirstProjection π₁ x) ∧
      ∀ x, q (f x) = δ.val⁻¹ * q (e x) * δ.val := by
  have hT (g : P₁) : π₂ (T g) = π₁ g := by
    have h := congrArg (arithmeticFirstProjection ρ) (hδ g)
    rw [arithmeticFirstProjection_apply_mk, hs, map_mul, map_mul, map_inv,
      show arithmeticFirstProjection ρ δ.val = 1 from δ.property, inv_one, one_mul, mul_one,
      firstMapOverBase_arithmetic, he, arithmeticFirstProjection_apply_mk] at h
    exact h
  have hT' (y : P₂) : π₁ (T.symm y) = π₂ y := by
    have h := hT (T.symm y)
    rw [T.apply_symm_apply] at h
    exact h.symm
  let F := firstMapOverBase π₁ π₂ (ContinuousMonoidHom.ofClass T) hT
  let G := firstMapOverBase π₂ π₁ (ContinuousMonoidHom.ofClass T.symm) hT'
  let f : A₁ ≃ₜ* A₂ :=
    { toFun := F
      invFun := G
      left_inv := by
        intro x
        obtain ⟨g, rfl⟩ :=
          QuotientGroup.mk'_surjective (arithmeticFirstKernel π₁.toMonoidHom.ker) x
        exact congrArg (arithmeticFirstMk π₁.toMonoidHom.ker) (T.symm_apply_apply g)
      right_inv := by
        intro y
        obtain ⟨g, rfl⟩ :=
          QuotientGroup.mk'_surjective (arithmeticFirstKernel π₂.toMonoidHom.ker) y
        exact congrArg (arithmeticFirstMk π₂.toMonoidHom.ker) (T.apply_symm_apply g)
      map_mul' := map_mul F
      continuous_toFun := F.continuous
      continuous_invFun := G.continuous }
  refine ⟨f, fun _ => rfl, ?_, ?_⟩
  · intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel π₁.toMonoidHom.ker) x
    exact hT g
  · intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel π₁.toMonoidHom.ker) x
    exact hδ g

end ProCGroups.Abelian.MixedAbelianProSigma
