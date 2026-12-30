/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.InverseSystems.CompatibilityAndSurjectivity

/-!
# Eventual images in compact inverse systems

A neighborhood of the image of the limit in one stage contains the
entire image of a sufficiently late transition. We do not assume
surjectivity of the transitions.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace TensorLimit

open ProCGroups.InverseSystems

variable {I : Type*} [Preorder I] [IsDirectedOrder I] (S : InverseSystem (I := I))
variable [∀ i, CompactSpace (S.X i)] [∀ i, T2Space (S.X i)]

/-- Eventual containment of transition images in an open neighborhood
of the range of the projection. -/
theorem eventually_range_subset {i : I} {U : Set (S.X i)} (ho : IsOpen U)
    (hs : Set.range (S.projection i) ⊆ U) :
    ∃ j, ∃ h : i ≤ j, Set.range (S.map h) ⊆ U := by
  by_contra hn
  let Y (j : I) := {x : S.X j | ∀ h : i ≤ j, S.map h x ∉ U}
  have hc (j : I) : IsClosed (Y j) := by
    simp only [Y, Set.ofPred_forall]
    exact isClosed_iInter fun h ↦ ho.isClosed_compl.preimage (S.continuous_map h)
  have he (j : I) : Nonempty (Y j) := by
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    have hn' : ¬Set.range (S.map hik) ⊆ U := fun h ↦ hn ⟨k, hik, h⟩
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Set.not_subset.mp hn'
    refine ⟨⟨S.map hjk x, fun h ↦ ?_⟩⟩
    rw [S.map_comp_apply]
    exact hx
  let T : InverseSystem (I := I) :=
    { X j := Y j
      topologicalSpace _ := inferInstance
      map h x := ⟨S.map h x.val, fun h' ↦ by
        rw [S.map_comp_apply]
        exact x.property (h'.trans h)⟩
      continuous_map h := ((S.continuous_map h).comp continuous_subtypeVal).subtype_mk _
      map_id i := funext fun x ↦ Subtype.ext (S.map_id_apply i x.val)
      map_comp h k := funext fun x ↦ Subtype.ext (S.map_comp_apply h k x.val) }
  have : ∀ j, Nonempty (T.X j) := he
  have : ∀ j, CompactSpace (T.X j) := fun j ↦ isCompact_iff_compactSpace.mp (hc j).isCompact
  have : ∀ j, T2Space (T.X j) := fun j ↦ inferInstanceAs (T2Space (Y j))
  obtain ⟨x⟩ := T.nonempty_inverseLimit (fun i j ↦ exists_ge_ge i j)
  let y : S.inverseLimit := ⟨fun j ↦ (x.val j).val, fun j k h ↦
    congrArg Subtype.val (T.projection_compatible x j k h)⟩
  have hbad : S.map (le_refl i) (S.projection i y) ∉ U := (x.val i).property _
  rw [S.map_id_apply] at hbad
  exact hbad (hs ⟨y, rfl⟩)

end TensorLimit

end CompletedGroupAlgebra
