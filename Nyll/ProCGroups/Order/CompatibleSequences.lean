/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Congruence.Hom

/-!
# Compatible sequences of natural representatives

For a family of moduli d, we impose compatibility under divisibility.
Two such sequences represent the same class exactly when their i-th
entries agree modulo d i. Addition and multiplication are pointwise,
before or after passing to the quotient.
-/

@[expose] public section

namespace ProCGroups.ResidueSequences

universe u

variable {ι : Type u} (d : ι → ℕ)

/-- The semiring of compatible sequences of natural numbers. -/
def compatible : Subsemiring (ι → ℕ) where
  carrier := {a | ∀ i j, d i ∣ d j → a j ≡ a i [MOD d i]}
  zero_mem' := fun _ _ _ ↦ Nat.ModEq.refl _
  one_mem' := fun _ _ _ ↦ Nat.ModEq.refl _
  add_mem' ha hb := fun i j h ↦ (ha i j h).add (hb i j h)
  mul_mem' ha hb := fun i j h ↦ (ha i j h).mul (hb i j h)

/-- Reduction of the i-th entry of a representative. -/
def project (i : ι) : compatible d →+* ZMod (d i) where
  toFun a := (a.val i : ZMod (d i))
  map_zero' := Nat.cast_zero
  map_one' := Nat.cast_one
  map_add' a b := Nat.cast_add (a.val i) (b.val i)
  map_mul' a b := Nat.cast_mul (a.val i) (b.val i)

/-- Reduction at a finer modulus gives the same coarser residue. -/
theorem project_transition {i j : ι} (h : d i ∣ d j) (a : compatible d) :
    ZMod.castHom h (ZMod (d i)) (project d j a) = project d i a := by
  change ZMod.castHom h _ (a.val j : ZMod (d j)) = (a.val i : ZMod (d i))
  rw [map_natCast, ZMod.natCast_eq_natCast_iff]
  exact a.property i j h

/-- Equivalence of representatives means termwise congruence at the
corresponding moduli. -/
def congruence : RingCon (compatible d) where
  r a b := ∀ i, a.val i ≡ b.val i [MOD d i]
  iseqv := ⟨fun _ _ ↦ Nat.ModEq.refl _, fun h i ↦ (h i).symm,
    fun h k i ↦ (h i).trans (k i)⟩
  add' ha hb := fun i ↦ (ha i).add (hb i)
  mul' ha hb := fun i ↦ (ha i).mul (hb i)

/-- Passage from sequences to their classes. -/
def classOf : compatible d →+* (congruence d).Quotient :=
  (congruence d).mk'

/-- Equality of classes is precisely the intended equivalence relation. -/
theorem classOf_eq_iff (a b : compatible d) :
    classOf d a = classOf d b ↔ ∀ i, a.val i ≡ b.val i [MOD d i] :=
  (congruence d).eq

/-- Addition is performed by adding the entries. -/
theorem classOf_add (a b : compatible d) :
    classOf d (a + b) = classOf d a + classOf d b :=
  map_add _ _ _

/-- Multiplication is performed by multiplying the entries. -/
theorem classOf_mul (a b : compatible d) :
    classOf d (a * b) = classOf d a * classOf d b :=
  map_mul _ _ _

/-- Natural numbers have constant representatives. -/
def constant (n : ℕ) : compatible d :=
  ⟨fun _ ↦ n, fun _ _ _ ↦ Nat.ModEq.refl _⟩

end ProCGroups.ResidueSequences
