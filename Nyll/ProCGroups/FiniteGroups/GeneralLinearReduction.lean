/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.GroupTheory.Index

/-!
# Reduction of invertible matrices

A local ring map reflects invertibility of matrices. For a surjective
local map this lifts all invertible matrices, and the kernel consists
exactly of the matrices congruent to the identity.
-/

@[expose] public section

namespace ProCGroups.GeneralLinear

open Matrix

variable {R S : Type*} [CommRing R] [CommRing S]
  (n : Type*) [DecidableEq n] [Fintype n] (f : R →+* S)

/-- Reduction along a surjective local ring map is surjective on GL. -/
theorem map_surjective [IsLocalHom f] (hf : Function.Surjective f) :
    Function.Surjective (GeneralLinearGroup.map (n := n) f) := by
  intro B
  choose a ha using fun i j ↦ hf (B.val i j)
  let A := Matrix.of a
  have hA : f.mapMatrix A = B.val := Matrix.ext fun i j ↦ ha i j
  have hu : IsUnit A.det := by
    apply isUnit_of_map_unit f
    rw [RingHom.map_det, hA]
    exact (isUnit_iff_isUnit_det _).mp B.isUnit
  exact ⟨GeneralLinearGroup.mk'' A hu, Units.ext hA⟩

variable {n}

/-- Membership in the congruence kernel is an entrywise condition. -/
theorem mem_ker_iff (A : GL n R) : A ∈ (GeneralLinearGroup.map f).ker ↔
    ∀ i j, f (A.val i j - (1 : Matrix n n R) i j) = 0 := by
  have he : A ∈ (GeneralLinearGroup.map f).ker ↔
      f.mapMatrix (A.val - (1 : Matrix n n R)) = 0 := by
    rw [map_sub, map_one, sub_eq_zero, MonoidHom.mem_ker]
    exact ⟨fun h ↦ congrArg Units.val h, fun h ↦ Units.ext h⟩
  rw [he]
  exact ⟨fun h i j ↦ congrFun (congrFun h i) j, fun h ↦ Matrix.ext h⟩

end ProCGroups.GeneralLinear
