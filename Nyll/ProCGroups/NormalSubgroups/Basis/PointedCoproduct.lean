/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.Maps.Basic

/-!
# Coproducts of pointed subspaces

A pair of subspaces meeting at one point gives the pointed coproduct
precisely when the topology is final for the two inclusions. For a
Hausdorff space it suffices to check that both pieces are closed.
-/

@[expose] public section

namespace ProCGroups

open Set

variable {Z : Type*} [TopologicalSpace Z]

/-- **Ribes–Zalesskii, Definition 8.1.1.** A pointed coproduct inside an
ambient space, expressed using the induced topologies on the summands. -/
structure IsPointedCoproduct (X Y : Set Z) (z : Z) : Prop where
  /-- The summands cover the space. -/
  cover : X ∪ Y = univ
  /-- The two basepoints are the only identification. -/
  meet : X ∩ Y = {z}
  /-- Openness is detected on both summands. -/
  isOpen_iff : ∀ s : Set Z, IsOpen s ↔
    IsOpen ((Subtype.val : X → Z) ⁻¹' s) ∧ IsOpen ((Subtype.val : Y → Z) ⁻¹' s)

namespace IsPointedCoproduct

variable {X Y : Set Z} {z : Z}

/-- A closed cover with singleton intersection has the coproduct topology. -/
theorem of_closed (hu : X ∪ Y = univ) (hi : X ∩ Y = {z}) (hx : IsClosed X) (hy : IsClosed Y) :
    IsPointedCoproduct X Y z := by
  refine ⟨hu, hi, fun s ↦ ⟨fun h ↦ ⟨h.preimage continuous_subtypeVal,
    h.preimage continuous_subtypeVal⟩, ?_⟩⟩
  rintro ⟨hs, ht⟩
  have h := (hx.isClosedEmbedding_subtypeVal.isClosedMap _ hs.isClosed_compl).union
    (hy.isClosedEmbedding_subtypeVal.isClosedMap _ ht.isClosed_compl)
  rw [← preimage_compl, ← preimage_compl, image_preimage_eq_inter_range,
    image_preimage_eq_inter_range, Subtype.range_coe, Subtype.range_coe,
    ← inter_union_distrib_left, hu, inter_univ] at h
  exact isClosed_compl_iff.mp h

variable (h : IsPointedCoproduct X Y z)

include h

/-- The order of the summands is immaterial. -/
theorem symm : IsPointedCoproduct Y X z :=
  ⟨(union_comm _ _).trans h.cover, (inter_comm _ _).trans h.meet,
    fun s ↦ (h.isOpen_iff s).trans and_comm⟩

/-- The basepoint belongs to the first piece. -/
theorem left : z ∈ X :=
  (show z ∈ X ∩ Y from h.meet.symm ▸ mem_singleton z).1

/-- The basepoint belongs to the second piece. -/
theorem right : z ∈ Y := h.symm.left

/-- For a space with closed points, the coproduct topology already
forces each summand to be closed in the ambient space. -/
theorem isClosed_left [T1Space Z] : IsClosed X := by
  rw [← isOpen_compl_iff, h.isOpen_iff, preimage_compl, preimage_compl]
  have he : (Subtype.val : X → Z) ⁻¹' X = univ := eq_univ_of_forall Subtype.property
  have hm : (Subtype.val : Y → Z) ⁻¹' X = (Subtype.val : Y → Z) ⁻¹' {z} := by
    ext y
    exact ⟨fun hy ↦ h.meet ▸ (show y.val ∈ X ∩ Y from ⟨hy, y.property⟩),
      fun hy ↦ show y.val ∈ X from (show y.val = z from hy).symm ▸ h.left⟩
  rw [he, hm, compl_univ]
  exact ⟨isOpen_empty, (isClosed_singleton.preimage continuous_subtypeVal).isOpen_compl⟩

/-- Pointed maps on the two pieces glue without further compatibility. -/
theorem exists_glue {T : Type*} [TopologicalSpace T] (f : X → T) (g : Y → T)
    (hf : Continuous f) (hg : Continuous g) (hb : f ⟨z, h.left⟩ = g ⟨z, h.right⟩) :
    ∃ φ : Z → T, Continuous φ ∧ (∀ x : X, φ x = f x) ∧ ∀ y : Y, φ y = g y := by
  classical
  have hr (a : Z) (ha : a ∉ X) : a ∈ Y :=
    (show a ∈ X ∪ Y from h.cover.symm ▸ mem_univ _).resolve_left ha
  let φ (a : Z) := if ha : a ∈ X then f ⟨a, ha⟩ else g ⟨a, hr a ha⟩
  have hl (x : X) : φ x = f x := dite_eq_left x.property
  have ht (y : Y) : φ y = g y := by
    by_cases hy : y.val ∈ X
    · have e : y.val = z := eq_of_mem_singleton
        (h.meet ▸ (show y.val ∈ X ∩ Y from ⟨hy, y.property⟩))
      rw [show y = ⟨z, h.right⟩ from Subtype.ext e]
      exact (hl ⟨z, h.left⟩).trans hb
    · exact dite_eq_right hy
  refine ⟨φ, continuous_def.mpr fun s hs ↦ (h.isOpen_iff _).mpr ?_, hl, ht⟩
  rw [← preimage_comp, ← preimage_comp, show φ ∘ (Subtype.val : X → Z) = f from funext hl,
    show φ ∘ (Subtype.val : Y → Z) = g from funext ht]
  exact ⟨hs.preimage hf, hs.preimage hg⟩

end IsPointedCoproduct

end ProCGroups
