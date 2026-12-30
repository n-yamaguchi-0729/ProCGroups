/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Colimit.DirectLimit
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.DiscreteSubmodules

/-!
# Finite data in direct limits of modules

Representatives for finitely many elements may be taken at one common
stage. If finitely many elements of a stage vanish in the direct limit,
they vanish simultaneously at some later stage. The transition maps need
not be injective.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace ModuleDirectLimit

variable {R I : Type*} [Ring R] [Preorder I] [IsDirectedOrder I] [Nonempty I]
  {B : I → Type*} [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]
  (g : ∀ i j : I, i ≤ j → B i →ₗ[R] B j) [DirectedSystem B (g · · ·)]

/-- Linear structure map of a stage into the direct limit. -/
abbrev stage (i : I) : B i →ₗ[R] DirectLimit B g := DirectLimit.Module.of R I B g i

/-- The structure map is compatible with the transition maps. -/
theorem stage_transition {i j : I} (h : i ≤ j) (x : B i) :
    stage g j (g i j h x) = stage g i x :=
  DirectLimit.Module.of_f

/-- Every element of a direct limit is represented at a stage. -/
theorem exists_representative (x : DirectLimit B g) : ∃ i, ∃ y : B i, stage g i y = x :=
  DirectLimit.induction g (fun i y ↦ ⟨i, y, rfl⟩) x

/-- A finite family of elements has representatives at one stage. -/
theorem exists_common_representatives {X : Type*} [Finite X] (f : X → DirectLimit B g) :
    ∃ i, ∃ s : X → B i, ∀ x, stage g i (s x) = f x := by
  choose j y hy using fun x ↦ exists_representative g (f x)
  obtain ⟨i, hi⟩ := (Set.finite_range j).bddAbove
  have hj (x : X) : j x ≤ i := hi (Set.mem_range_self x)
  exact ⟨i, fun x ↦ g (j x) i (hj x) (y x),
    fun x ↦ (stage_transition g (hj x) (y x)).trans (hy x)⟩

/-- Vanishing of an element of one stage means vanishing after some transition. -/
theorem stage_eq_zero_iff {i : I} (x : B i) :
    stage g i x = 0 ↔ ∃ j, ∃ h : i ≤ j, g i j h x = 0 :=
  DirectLimit.exists_eq_zero ⟨i, x⟩

/-- A finite subset of a kernel is killed by a single transition. -/
theorem exists_transition_killing {i : I} {s : Set (B i)} (hs : s.Finite)
    (hz : ∀ x ∈ s, stage g i x = 0) :
    ∃ j, ∃ h : i ≤ j, ∀ x ∈ s, g i j h x = 0 := by
  have : Finite s := hs
  choose k hk he using fun x : s ↦ (stage_eq_zero_iff g x.val).mp (hz _ x.property)
  obtain ⟨l, hl⟩ := (Set.finite_range k).bddAbove
  obtain ⟨j, hij, hlj⟩ := exists_ge_ge i l
  refine ⟨j, hij, fun x hx ↦ ?_⟩
  let y : s := ⟨x, hx⟩
  have hkj : k y ≤ j := (hl (Set.mem_range_self y)).trans hlj
  change g i j hij y.val = 0
  rw [← DirectedSystem.map_map' g (hk y) hkj, he, map_zero]

/-- On a finite submodule, all relations in the direct limit already hold
at a common later stage. -/
theorem exists_transition_respecting {i : I} (D : Submodule R (B i)) [Finite D] :
    ∃ j, ∃ h : i ≤ j, ∀ x ∈ D, ∀ y ∈ D, stage g i x = stage g i y →
      g i j h x = g i j h y := by
  let s : Set (B i) := {x | x ∈ D ∧ stage g i x = 0}
  have hs : s.Finite := (Set.toFinite (D : Set (B i))).subset fun _ hx ↦ hx.1
  obtain ⟨j, h, he⟩ := exists_transition_killing g hs (fun _ hx ↦ hx.2)
  refine ⟨j, h, fun x hx y hy hxy ↦ sub_eq_zero.mp ?_⟩
  rw [← map_sub]
  exact he _ ⟨D.sub_mem hx hy, (map_sub _ x y).trans (sub_eq_zero.mpr hxy)⟩

end ModuleDirectLimit

end CompletedGroupAlgebra
