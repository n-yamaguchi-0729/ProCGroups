/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.NormalCharacterSpace

/-! # Continuous characters with values in a topological field -/

@[expose] public section

universe u v

open Function

namespace ProCGroups.Abelian

variable (A : Type u) [Group A] [TopologicalSpace A]
    (K : Type v) [Field K] [TopologicalSpace K] [IsTopologicalRing K]

/-- The full space of continuous additive characters, viewed
as a subspace of functions for use with conjugation actions. -/
def additiveCharacterSpace : Submodule K (A → K) where
  carrier := {f | Continuous f ∧ ∀ x y, f (x * y) = f x + f y}
  zero_mem' := ⟨continuous_const, fun _ _ ↦ (add_zero _).symm⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨hf.1.add hg.1, ?_⟩
    intro x y
    simp only [Pi.add_apply, hf.2, hg.2]
    exact add_add_add_comm _ _ _ _
  smul_mem' := by
    intro r f hf
    refine ⟨continuous_const.mul hf.1, ?_⟩
    intro x y
    simp only [Pi.smul_apply, smul_eq_mul, hf.2, mul_add]

variable {A K}

/-- A normal eigencharacter defines an ordinary additive character. -/
theorem normalCharacterSpace_le (D : Subgroup A) [D.Normal] (a : A →* Kˣ) :
    normalCharacterSpace D a ≤ additiveCharacterSpace D K :=
  fun _ h ↦ ⟨h.1, h.2.1⟩

namespace additiveCharacterSpace

variable (f : additiveCharacterSpace A K)

/-- A continuous additive character is continuous as a function. -/
theorem continuous : Continuous f.val := f.property.1

/-- A continuous additive character carries products to sums. -/
theorem mul (x y : A) : f.val (x * y) = f.val x + f.val y := f.property.2 x y

/-- The value at one is zero. -/
theorem one : f.val 1 = 0 := by
  have h := mul f 1 1
  rw [one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- An additive character ignores inner automorphisms. -/
theorem conj (x y : A) : f.val (x * y * x⁻¹) = f.val y := by
  rw [mul, mul, add_right_comm, ← mul, mul_inv_cancel, one, zero_add]

end additiveCharacterSpace

end ProCGroups.Abelian
