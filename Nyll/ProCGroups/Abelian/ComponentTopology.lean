/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Separation.Regular

/-! # Open subgroups modulo the identity component

Kerz–Schmidt, Proposition 6.1. No separation axiom on the original
locally compact abelian group is needed.
-/

public section

open Topology Set Filter

namespace ProCGroups.Abelian

variable (A : Type*) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]

/-- A quotient by the identity component is totally disconnected, since the
fibres of the open quotient map are translates of that component. -/
theorem totallyDisconnected_componentQuotient :
    TotallyDisconnectedSpace (A ⧸ AddSubgroup.connectedComponentOfZero A) := by
  let D := AddSubgroup.connectedComponentOfZero A
  let q := QuotientAddGroup.mk' D
  have hf : ∀ y, IsConnected (q ⁻¹' {y}) := by
    intro y
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective D y
    have h : q ⁻¹' {q a} = (fun x ↦ a + x) '' connectedComponent (0 : A) := by
      ext b
      change (b : A ⧸ D) = (a : A ⧸ D) ↔ _
      rw [eq_comm, QuotientAddGroup.eq]
      constructor
      · exact fun hb ↦ ⟨-a + b, hb, add_neg_cancel_left a b⟩
      · rintro ⟨x, hx, rfl⟩
        rw [neg_add_cancel_left]
        exact hx
    rw [h]
    exact isConnected_connectedComponent.image _ (continuous_const.add continuous_id).continuousOn
  have hq : IsQuotientMap q := QuotientAddGroup.isQuotientMap_mk D
  apply totallyDisconnectedSpace_iff_connectedComponent_zero.mpr
  rw [← map_zero q, ← hq.image_connectedComponent hf]
  apply Set.Subset.antisymm
  · rintro _ ⟨a, ha, rfl⟩
    exact ((QuotientAddGroup.eq_zero_iff a).mpr ha).trans (map_zero q).symm
  · exact singleton_subset_iff.mpr ⟨0, mem_connectedComponent, rfl⟩

/-- In a totally disconnected locally compact Hausdorff abelian group,
the stabilizer of a compact open neighbourhood gives an open subgroup
inside it. -/
theorem nonarchimedean_of_totallyDisconnected [LocallyCompactSpace A] [T2Space A]
    [TotallyDisconnectedSpace A] : NonarchimedeanAddGroup A := by
  constructor
  intro U hU
  obtain ⟨K, hK, h0, hKU⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hU)
  obtain ⟨W, hW, hz, hw⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp
    (isOpen_interior.mem_nhds h0)
  have hcl : IsClopen W := hW
  have hc := hK.of_isClosed_subset hcl.isClosed (hw.trans interior_subset)
  obtain ⟨V, T, ho, _, hv, ht, hh⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : A))) hc (hcl.isOpen.preimage continuous_add)
    (by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      change x = 0 at hx
      change x + y ∈ W
      rw [hx, zero_add]
      exact hy)
  let H : AddSubgroup A := {
    carrier := {x | ∀ y, x + y ∈ W ↔ y ∈ W}
    zero_mem' := by simp only [mem_ofPred_eq, zero_add, implies_true]
    add_mem' := by
      intro a b ha hb y
      rw [add_assoc]
      exact (ha _).trans (hb _)
    neg_mem' := by
      intro a ha y
      simpa only [add_neg_cancel_left] using (ha (-a + y)).symm }
  have hV := ho.mem_nhds (hv (mem_singleton 0))
  have hopen : IsOpen (H : Set A) := by
    apply H.isOpen_of_mem_nhds (g := 0)
    refine mem_of_superset (inter_mem hV (continuous_neg.continuousAt.preimage_mem_nhds
      (by simpa using hV))) ?_
    intro x hx y
    constructor
    · intro hy
      have h : -x + (x + y) ∈ W := hh (mk_mem_prod (show -x ∈ V from hx.2) (ht hy))
      rwa [neg_add_cancel_left] at h
    · exact fun hy ↦ hh (mk_mem_prod hx.1 (ht hy))
  refine ⟨⟨H, hopen⟩, fun x hx ↦ interior_subset (hKU (interior_subset (hw ?_)))⟩
  simpa only [add_zero] using (hx 0).mpr hz

/-- Kerz–Schmidt 6.1. The Hausdorff quotient by the identity component
of a locally compact abelian group has a basis of open subgroups. -/
theorem nonarchimedean_componentQuotient [LocallyCompactSpace A] :
    NonarchimedeanAddGroup (A ⧸ AddSubgroup.connectedComponentOfZero A) := by
  have : IsClosed (AddSubgroup.connectedComponentOfZero A : Set A) :=
    isClosed_connectedComponent
  have := totallyDisconnected_componentQuotient A
  exact nonarchimedean_of_totallyDisconnected _

end ProCGroups.Abelian
