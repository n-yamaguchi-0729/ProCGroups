/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.WreathProducts

/-!
# A wreath product lift supported at a fixed point

When a subgroup fixes a point in a permutation action, insert
the subgroup into the base at that point alone and retain its
original image on the acting group.
-/

@[expose] public section

namespace ProCGroups.FreeProducts

open WreathProducts

universe u v w

variable {F : Type u} [Group F] [TopologicalSpace F]
    {A : Type v} [Group A] [TopologicalSpace A] {i : A →ₜ* F}
    {S : Type w} [MulAction F S] {s : S}

/-- The wreath product map supported at a fixed point of the factor. -/
noncomputable def supportedLift (hs : ∀ a, i a • s = s) :
    A →ₜ* PermutationalWreathProduct F S F := by
  classical
  refine
    { toFun := fun a ↦ ⟨fun t ↦ if t = s then i a else 1, i a⟩
      map_one' := ?_
      map_mul' := ?_
      continuous_toFun := ?_ }
  · refine SemidirectProduct.ext ?_ (map_one i)
    funext t
    change (if t = s then i 1 else 1) = 1
    rw [map_one, ite_self]
  · intro a b
    refine SemidirectProduct.ext ?_ (map_mul i a b)
    funext t
    have he : (i a)⁻¹ • t = s ↔ t = s := by
      rw [inv_smul_eq_iff, hs]
    change (if t = s then i (a * b) else 1) =
      (if t = s then i a else 1) * (if (i a)⁻¹ • t = s then i b else 1)
    rw [he, map_mul]
    by_cases ht : t = s
    · rw [ite_eq_left ht, ite_eq_left ht, ite_eq_left ht]
    · rw [ite_eq_right ht, ite_eq_right ht, ite_eq_right ht, one_mul]
  · apply continuous_induced_rng.mpr
    change Continuous (fun a ↦ ((fun t : S ↦ if t = s then i a else 1), i a))
    refine Continuous.prodMk (continuous_pi fun t ↦ ?_) i.continuous
    by_cases ht : t = s
    · simp only [ite_eq_left ht]
      exact i.continuous
    · simp only [ite_eq_right ht]
      exact continuous_const

/-- Projection recovers the original factor map. -/
theorem supportedLift_right (hs : ∀ a, i a • s = s) (a : A) :
    (supportedLift hs a).right = i a := rfl

/-- The distinguished coordinate carries the original factor map. -/
theorem supportedLift_base (hs : ∀ a, i a • s = s) (a : A) :
    (supportedLift hs a).left s = i a := by
  classical
  exact ite_eq_left rfl

/-- All other coordinates are trivial. -/
theorem supportedLift_off (hs : ∀ a, i a • s = s) (a : A) {t : S} (ht : t ≠ s) :
    (supportedLift hs a).left t = 1 := by
  classical
  exact ite_eq_right ht

end ProCGroups.FreeProducts
