/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.GeneralLinearReduction

/-!
# Counting entries in a congruence kernel

Subtracting the identity is a bijection of sets from the kernel of
reduction to the matrices with entries in the kernel of the ring map.
It is not asserted to respect the group operations.
-/

@[expose] public section

namespace ProCGroups.GeneralLinear

open Matrix

variable {R S : Type*} [CommRing R] [CommRing S]
  (n : Type*) [DecidableEq n] [Fintype n] (f : R →+* S) [IsLocalHom f]

/-- Subtraction of the identity, with inverse given by adding the
identity to an arbitrary matrix in the kernel. -/
noncomputable def kernelEquivEntries :
    (GeneralLinearGroup.map (n := n) f).ker ≃ (n → n → f.toAddMonoidHom.ker) := by
  let F : (GeneralLinearGroup.map (n := n) f).ker → (n → n → f.toAddMonoidHom.ker) :=
    fun A i j ↦ ⟨A.val.val i j - (1 : Matrix n n R) i j,
      (mem_ker_iff f A.val).mp A.property i j⟩
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro A B he
    apply Subtype.ext
    apply Units.ext
    exact Matrix.ext fun i j ↦ sub_left_inj.mp (congrArg Subtype.val (congrFun (congrFun he i) j))
  · intro b
    let B : Matrix n n R := Matrix.of fun i j ↦ (b i j).val
    have hb : f.mapMatrix B = 0 := Matrix.ext fun i j ↦ (b i j).property
    have he : f.mapMatrix (B + 1) = 1 := by rw [map_add, hb, map_one, zero_add]
    have hu : IsUnit (B + 1).det := by
      apply isUnit_of_map_unit f
      rw [RingHom.map_det, he, det_one]
      exact isUnit_one
    refine ⟨⟨GeneralLinearGroup.mk'' (B + 1) hu, Units.ext he⟩, ?_⟩
    funext i j
    exact Subtype.ext (add_sub_cancel_right (b i j).val ((1 : Matrix n n R) i j))

/-- The congruence kernel has order the size of the additive kernel
raised to the square of the matrix dimension. -/
theorem card_kernel :
    Nat.card (GeneralLinearGroup.map (n := n) f).ker =
      Nat.card f.toAddMonoidHom.ker ^ (Fintype.card n ^ 2) := by
  rw [Nat.card_congr (kernelEquivEntries n f), Nat.card_fun, Nat.card_fun, ← pow_mul,
    show Nat.card n = Fintype.card n from Nat.card_eq_fintype_card, sq]

/-- A surjective local ring map gives the exact multiplicative
formula for the orders of the two general linear groups. -/
theorem card_of_local_surjection (hf : Function.Surjective f) :
    Nat.card (GL n R) =
      Nat.card f.toAddMonoidHom.ker ^ (Fintype.card n ^ 2) * Nat.card (GL n S) := by
  rw [← card_kernel n f, Subgroup.card_ker_mul_card_of_surjective (map_surjective n f hf)]

end ProCGroups.GeneralLinear
