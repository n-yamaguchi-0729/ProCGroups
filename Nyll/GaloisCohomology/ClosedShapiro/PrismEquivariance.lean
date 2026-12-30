/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ClosedShapiro.Prism

/-!
# Equivariance of the prism

If both vertex maps intertwine the translations on the source and
target then the prism respects equivariance for each coefficient
endomorphism.
-/

@[expose] public section

noncomputable section

namespace ContinuousCohomology.Tuple

variable {X Y M : Type*} [AddCommGroup M] {n : ℕ}

variable (f g : X → Y) (σ : X → X) (τ : Y → Y) (φ : M →+ M)

/-- Naturality of the prism under a simultaneous translation of vertices. -/
theorem prism_translate (hf : ∀ x, τ (f x) = f (σ x)) (hg : ∀ x, τ (g x) = g (σ x))
    (c d : (Fin (n + 1) → Y) → M) (hc : ∀ b, d (τ ∘ b) = φ (c b)) (a : Fin n → X) :
    prism f g d (σ ∘ a) = φ (prism f g c a) := by
  induction n with
  | zero => simp only [prism, map_zero]
  | succ k ih =>
    rw [prism, prism, map_sub]
    have h₀ : g ∘ (σ ∘ a) = τ ∘ (g ∘ a) := funext fun i ↦ (hg (a i)).symm
    have h₁ : Fin.tail (σ ∘ a) = σ ∘ Fin.tail a := rfl
    rw [h₀, h₁, Function.comp_apply, ← hf, ← comp_prepend, hc]
    congr 1
    apply ih
    intro b
    rw [Function.comp_apply, Function.comp_apply, ← comp_prepend, hc]

end ContinuousCohomology.Tuple
