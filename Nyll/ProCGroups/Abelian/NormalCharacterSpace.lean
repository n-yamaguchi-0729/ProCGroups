/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Module.Pi

/-! # Continuous eigencharacters on normal subgroups -/

@[expose] public section

universe u v

open Function
open scoped commutatorElement

namespace ProCGroups.Abelian

variable {G : Type u} [Group G] [TopologicalSpace G]
    {K : Type v} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    (D : Subgroup G) [D.Normal] (a : G →* Kˣ)

/-- The space of continuous additive characters of a normal subgroup
which transform by a specified scalar under conjugation. -/
def normalCharacterSpace : Submodule K (D → K) where
  carrier := {f | Continuous f ∧ (∀ x y, f (x * y) = f x + f y) ∧
    ∀ g : G, ∀ x : D, f (MulAut.conjNormal g x) = (a g : K) * f x}
  zero_mem' := ⟨continuous_const, fun _ _ ↦ (add_zero _).symm, fun g _ ↦ (mul_zero (a g : K)).symm⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨hf.1.add hg.1, ?_, ?_⟩
    · intro x y
      simp only [Pi.add_apply, hf.2.1, hg.2.1]
      exact add_add_add_comm _ _ _ _
    · intro h x
      simp only [Pi.add_apply, hf.2.2, hg.2.2, mul_add]
  smul_mem' := by
    intro r f hf
    refine ⟨continuous_const.mul hf.1, ?_, ?_⟩
    · intro x y
      simp only [Pi.smul_apply, smul_eq_mul, hf.2.1, mul_add]
    · intro g x
      simp only [Pi.smul_apply, smul_eq_mul, hf.2.2, mul_left_comm r]

namespace normalCharacterSpace

variable {D a} (f : normalCharacterSpace D a)

/-- A character in the space is continuous. -/
theorem continuous : Continuous f.val := f.property.1

/-- A character takes products to sums. -/
theorem mul (x y : D) : f.val (x * y) = f.val x + f.val y := f.property.2.1 x y

/-- A character scales by the specified weight on every conjugate. -/
theorem conj (g : G) (x : D) : f.val (MulAut.conjNormal g x) = (a g : K) * f.val x :=
  f.property.2.2 g x

/-- A character takes the identity to zero. -/
theorem one : f.val 1 = 0 := by
  have h := mul f 1 1
  rw [one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- A character changes sign under inversion. -/
theorem inv (x : D) : f.val x⁻¹ = -f.val x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← mul, inv_mul_cancel, one]

end normalCharacterSpace

end ProCGroups.Abelian
