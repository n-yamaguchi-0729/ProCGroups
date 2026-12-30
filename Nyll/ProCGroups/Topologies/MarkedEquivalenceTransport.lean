/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-!
# Transport of marked continuous equivalences with fixed carriers

This isolates the three-map composition from concrete curve quotient types. The marking
equation follows from the two supplied original comparison equations and the given map's
marking; no geometric conclusion is assumed.
-/

@[expose] public section

namespace ContinuousMulEquiv

variable {A₁ A₂ B₁ B₂ Γ : Type*}
  [Mul A₁] [Mul A₂] [Mul B₁] [Mul B₂]
  [TopologicalSpace A₁] [TopologicalSpace A₂]
  [TopologicalSpace B₁] [TopologicalSpace B₂]

/-- Transport an equivalence using the specified comparisons of both carriers. -/
def transportAcrossEquivs (a : A₁ ≃ₜ* B₁) (b : A₂ ≃ₜ* B₂) (e : B₁ ≃ₜ* B₂) :
    A₁ ≃ₜ* A₂ :=
  a.trans (e.trans b.symm)

/-- The transport is the prescribed composite on each original element. -/
theorem transportAcrossEquivs_apply
    (a : A₁ ≃ₜ* B₁) (b : A₂ ≃ₜ* B₂) (e : B₁ ≃ₜ* B₂) (x : A₁) :
    transportAcrossEquivs a b e x = b.symm (e (a x)) := rfl

/-- The same composite retains the marking on the original carriers. -/
theorem transportAcrossEquivs_over
    (a : A₁ ≃ₜ* B₁) (b : A₂ ≃ₜ* B₂) (e : B₁ ≃ₜ* B₂)
    (p₁ : A₁ → Γ) (p₂ : A₂ → Γ) (q₁ : B₁ → Γ) (q₂ : B₂ → Γ)
    (ha : ∀ x : A₁, q₁ (a x) = p₁ x)
    (hb : ∀ x : A₂, q₂ (b x) = p₂ x)
    (he : ∀ x : B₁, q₂ (e x) = q₁ x) (x : A₁) :
    p₂ (transportAcrossEquivs a b e x) = p₁ x := by
  rw [transportAcrossEquivs_apply, ← hb, b.apply_symm_apply, he, ha]

end ContinuousMulEquiv
