/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Joint continuity of additive actions

A family of additive transformations of a profinite abelian group acts
continuously if each orbit map is continuous and the family sends a
single neighborhood of zero into each prescribed open subgroup.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

variable {M : Type*} [AddCommGroup M] [TopologicalSpace M]
variable [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M] [TotallyDisconnectedSpace M]

/-- A useful criterion for the joint continuity of additive transformations
of a profinite group. The indexing space need not be compact. -/
theorem continuous_additive_family {A : Type*} [TopologicalSpace A] (f : A → M → M)
    (hc : ∀ x : M, Continuous (fun a ↦ f a x))
    (hsub : ∀ a x y, f a (x - y) = f a x - f a y)
    (hu : ∀ U : OpenAddSubgroup M, ∃ V : Set M, IsOpen V ∧ 0 ∈ V ∧
      ∀ a : A, ∀ x ∈ V, f a x ∈ U) :
    Continuous (fun p : A × M ↦ f p.1 p.2) := by
  apply continuous_def.mpr
  intro S hs
  apply isOpen_iff_forall_mem_open.mpr
  rintro ⟨a, x⟩ hx
  have hzero : 0 ∈ (fun y : M ↦ y + f a x) ⁻¹' S := by
    change 0 + f a x ∈ S
    rw [zero_add]
    exact hx
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalAddSubgroup_sub_open_nhds_of_zero
    (hs.preimage (continuous_id.add continuous_const)) hzero
  obtain ⟨V, hv, hv0, hV⟩ := hu U.toOpenAddSubgroup
  let W := (fun b : A ↦ f b x - f a x) ⁻¹' (U : Set M)
  let T := (fun y : M ↦ y - x) ⁻¹' V
  have hw : IsOpen W := U.isOpen.preimage ((hc x).sub continuous_const)
  have ht : IsOpen T := hv.preimage (continuous_id.sub continuous_const)
  refine ⟨W ×ˢ T, ?_, hw.prod ht, ?_⟩
  · rintro ⟨b, y⟩ ⟨hb, hy⟩
    have h₁ : f b (y - x) ∈ U := hV b _ hy
    have h₂ : f b x - f a x ∈ U := hb
    rw [hsub] at h₁
    have h₃ := U.add_mem h₁ h₂
    rw [sub_add_sub_cancel] at h₃
    have h₄ : f b y - f a x + f a x ∈ S := hU h₃
    rw [sub_add_cancel] at h₄
    exact h₄
  · change f a x - f a x ∈ U ∧ x - x ∈ V
    rw [sub_self, sub_self]
    exact ⟨U.zero_mem, hv0⟩

end CompletedGroupAlgebra
