/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.InverseSystems.CompatibilityAndSurjectivity
public import Mathlib.Order.Bounds.Basic

/-!
# Stabilization of projected finite spaces

The image at a finite stage of an inverse limit of finite discrete spaces
is already the image of a transition from one later stage. This permits
the free module construction to use arbitrary presentations, including
ones with nonsurjective transitions.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace FreeModule

open ProCGroups.InverseSystems

variable {I : Type*} [Preorder I] [IsDirectedOrder I] (S : InverseSystem (I := I))
  [∀ i, Finite (S.X i)] [∀ i, DiscreteTopology (S.X i)]

/-- A stage element is attained by a compatible family precisely when it can
be lifted to every later stage separately. -/
theorem mem_projection_range_iff (i : I) (y : S.X i) :
    y ∈ Set.range (S.projection i) ↔ ∀ j, ∀ h : i ≤ j, y ∈ Set.range (S.map h) := by
  constructor
  · rintro ⟨x, rfl⟩ j h
    exact ⟨S.projection j x, S.projection_compatible x i j h⟩
  intro hy
  let T : InverseSystem (I := I) := {
    X j := {x : S.X j // ∀ h : i ≤ j, S.map h x = y}
    topologicalSpace _ := inferInstance
    map h x := ⟨S.map h x.val, fun k ↦
      (S.map_comp_apply k h x.val).trans (x.property (k.trans h))⟩
    continuous_map _ := continuous_of_discreteTopology
    map_id j := funext fun x ↦ Subtype.ext (S.map_id_apply j x.val)
    map_comp h k := funext fun x ↦ Subtype.ext (S.map_comp_apply h k x.val) }
  have : ∀ j, Nonempty (T.X j) := by
    intro j
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    obtain ⟨x, hx⟩ := hy k hik
    exact ⟨⟨S.map hjk x, fun h ↦ (S.map_comp_apply h hjk x).trans hx⟩⟩
  have : ∀ j, Finite (T.X j) := fun _ ↦ inferInstance
  have : ∀ j, DiscreteTopology (T.X j) := fun _ ↦ inferInstance
  obtain ⟨x⟩ := T.nonempty_inverseLimit_of_finite (fun j k ↦ exists_ge_ge j k)
  refine ⟨⟨fun j ↦ (x.val j).val, fun j k h ↦ congrArg Subtype.val (x.property j k h)⟩, ?_⟩
  exact (S.map_id_apply i (x.val i).val).symm.trans ((x.val i).property le_rfl)

/-- At a finite stage all obstructions to lifting are visible simultaneously
at one later stage. -/
theorem exists_stage_range_eq (i : I) :
    ∃ j, ∃ h : i ≤ j, Set.range (S.map h) = Set.range (S.projection i) := by
  let Y := {y : S.X i // y ∉ Set.range (S.projection i)}
  have hp (y : Y) : ∃ k, ∃ h : i ≤ k, y.val ∉ Set.range (S.map h) := by
    by_contra he
    exact y.property ((mem_projection_range_iff S i y.val).mpr
      fun k h ↦ of_not_not fun hn ↦ he ⟨k, h, hn⟩)
  choose k hk he using hp
  have : Nonempty I := ⟨i⟩
  obtain ⟨l, hl⟩ := (Set.finite_range k).bddAbove
  obtain ⟨j, hij, hlj⟩ := exists_ge_ge i l
  refine ⟨j, hij, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩
    by_contra h
    let y : Y := ⟨S.map hij x, h⟩
    have hkj : k y ≤ j := (hl (Set.mem_range_self y)).trans hlj
    exact he y ⟨S.map hkj x, S.map_comp_apply (hk y) hkj x⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨S.projection j x, S.projection_compatible x i j hij⟩

end FreeModule

end CompletedGroupAlgebra
