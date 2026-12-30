/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.DirectSumTopology
import Mathlib.Topology.Algebra.FilterBasis
import Mathlib.Topology.Algebra.Group.Neighborhood
import Mathlib.Topology.Algebra.Group.Pointwise

/-! # Compact coordinate neighbourhoods in the direct sum

A box neighbourhood constrains every coordinate. For arbitrary index
sets these boxes are neighbourhoods in the coproduct. For countable
families they form a basis, with compact coordinates when the summands
are locally compact (Kerz–Schmidt 6.4).
-/

public section

open Topology Filter Set
open scoped Pointwise

namespace ProCGroups.Abelian

attribute [local instance] sumSpace sumGroup

variable {ι : Type*} [DecidableEq ι] (G : ι → Type*) [∀ i, AddCommGroup (G i)]
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalAddGroup (G i)]

@[instance_reducible] private def boxes : AddGroupFilterBasis (DirectSum ι G) := by
  apply addGroupFilterBasisOfComm
    {S | ∃ V : ∀ i, Set (G i), (∀ i, V i ∈ 𝓝 0) ∧ S = {x | ∀ i, x i ∈ V i}}
  · exact ⟨_, fun _ ↦ Set.univ, fun _ ↦ univ_mem, rfl⟩
  · rintro _ _ ⟨V, hv, rfl⟩ ⟨W, hw, rfl⟩
    exact ⟨_, ⟨fun i ↦ V i ∩ W i, fun i ↦ inter_mem (hv i) (hw i), rfl⟩,
      fun _ h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
  · rintro _ ⟨V, hv, rfl⟩
    exact fun i ↦ mem_of_mem_nhds (hv i)
  · rintro _ ⟨V, hv, rfl⟩
    choose W ho hz hw using fun i ↦ exists_open_nhds_zero_add_subset (hv i)
    refine ⟨_, ⟨W, fun i ↦ (ho i).mem_nhds (hz i), rfl⟩, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact fun i ↦ hw i (add_mem_add (hx i) (hy i))
  · rintro _ ⟨V, hv, rfl⟩
    refine ⟨_, ⟨fun i ↦ Neg.neg ⁻¹' V i, ?_, rfl⟩, fun _ h ↦ h⟩
    intro i
    exact continuous_neg.continuousAt.preimage_mem_nhds (by rw [neg_zero]; exact hv i)

/-- Every simultaneous coordinate restriction by neighbourhoods of zero
is a neighbourhood in the direct sum topology. -/
theorem directSum_box_mem_nhds (V : ∀ i, Set (G i)) (hv : ∀ i, V i ∈ 𝓝 0) :
    {x : DirectSum ι G | ∀ i, x i ∈ V i} ∈ 𝓝 0 := by
  let B := boxes G
  let t : AddGroupTopology (DirectSum ι G) := ⟨B.topology, B.isTopologicalAddGroup⟩
  have hle : directSumTopology G ≤ t := by
    apply sInf_le
    apply continuous_iff_coinduced_le.mp
    let : TopologicalSpace (DirectSum ι G) := B.topology
    have := B.isTopologicalAddGroup
    apply continuous_sigma_iff.mpr
    intro i
    apply continuous_of_continuousAt_zero (DirectSum.of G i)
    rw [ContinuousAt, map_zero, B.nhds_zero_hasBasis.tendsto_right_iff]
    rintro _ ⟨W, hw, rfl⟩
    filter_upwards [hw i] with a ha
    intro j
    by_cases h : j = i
    · subst j
      rwa [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ h]
      exact mem_of_mem_nhds (hw j)
  exact nhds_mono (AddGroupTopology.toTopologicalSpace_le.mpr hle)
    (B.mem_nhds_zero ⟨V, hv, rfl⟩)

/-- Kerz–Schmidt 6.4. Each coordinate can be taken compact. The box
itself need not be compact. -/
theorem directSum_compact_box [Countable ι] [∀ i, LocallyCompactSpace (G i)]
    {U : Set (DirectSum ι G)} (hU : U ∈ 𝓝 0) :
    ∃ V : ∀ i, Set (G i), (∀ i, IsCompact (V i) ∧ V i ∈ 𝓝 0) ∧
      {x : DirectSum ι G | ∀ i, x i ∈ V i} ∈ 𝓝 0 ∧
      {x : DirectSum ι G | ∀ i, x i ∈ V i} ⊆ U := by
  classical
  obtain ⟨W, hw, hs⟩ := exists_nhds_sum_subset ι hU
  have h (i : ι) : DirectSum.of G i ⁻¹' W i ∈ 𝓝 0 :=
    (continuous_directSum_of G i).continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hw i)
  choose V hc hz hv using fun i ↦
    exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr (h i))
  have hn (i : ι) := mem_interior_iff_mem_nhds.mp (hz i)
  refine ⟨V, fun i ↦ ⟨hc i, hn i⟩, directSum_box_mem_nhds G V hn, ?_⟩
  intro x hx
  have he := hs (fun i ↦ DirectSum.of G i (x i))
    (fun i ↦ show x i ∈ DirectSum.of G i ⁻¹' W i from interior_subset (hv i (hx i))) x.support
  rwa [DirectSum.sum_support_of] at he

end ProCGroups.Abelian
