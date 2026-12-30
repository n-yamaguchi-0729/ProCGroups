/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.LocalWeight.SeparatingFamilies
public import Nyll.ProCGroups.LocalWeight.MetrizabilityAndQuotients

/-!
# Local weights of groups and coset spaces

The point used to define local weight of a coset space is immaterial.
For infinite profinite groups every neighborhood basis consisting of
open subgroups has the same cardinality. In the finite case local
weight is one.
-/

@[expose] public section

namespace ProCGroups.LocalWeight

open Set
open scoped Cardinal

universe u

/-- Homeomorphisms preserve local weight at corresponding points. -/
theorem localWeightAt_homeomorph {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : localWeightAt Y (e x) = localWeightAt X x := by
  refine le_antisymm (localWeightAt_image_le_of_continuous_open e.continuous e.isOpenMap) ?_
  have h := localWeightAt_image_le_of_continuous_open
    (x := e x) e.symm.continuous e.symm.isOpenMap
  rwa [e.symm_apply_apply] at h

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The local weight of a group is always at least one. -/
theorem one_le_localWeight (G : Type*) [Group G] [TopologicalSpace G] :
    1 ≤ localWeight G :=
  one_le_localWeightAt 1

/-- A finite Hausdorff group has local weight one. -/
theorem localWeight_of_finite [T2Space G] [Finite G] : localWeight G = 1 := by
  have : DiscreteTopology G := Finite.instDiscreteTopology
  exact localWeightAt_eq_one_of_isOpen_singleton (isOpen_discrete _)

variable [IsTopologicalGroup G]

/-- Left translation identifies the local weights at all points of a coset
space. The subgroup need not be normal. -/
theorem localWeightAt_coset (H : Subgroup G) (y : G ⧸ H) :
    localWeightAt (G ⧸ H) y = quotientLocalWeight G H := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  let e : (G ⧸ H) ≃ₜ (G ⧸ H) := Homeomorph.smul g
  have he : e (QuotientGroup.mk (1 : G)) = QuotientGroup.mk g := by
    change QuotientGroup.mk (g * 1) = _
    rw [mul_one]
  rw [← he]
  exact localWeightAt_homeomorph e _

omit [IsTopologicalGroup G] in
/-- Local weight cannot increase under passage to an arbitrary subgroup. -/
theorem localWeight_subgroup_le (H : Subgroup G) : localWeight H ≤ localWeight G := by
  obtain ⟨B, hb, hc⟩ := exists_neighborhoodBasisAt_cardinal_le_of_localWeightAt_le
    (x := (1 : G)) le_rfl
  let U : B → Set H := fun V ↦ H.subtype ⁻¹' V.val
  have hu : IsNeighborhoodBasisAt H 1 (range U) := by
    constructor
    · rintro _ ⟨V, rfl⟩
      obtain ⟨ho, hv⟩ := hb.1 V.val V.property
      exact ⟨ho.preimage continuous_subtypeVal, hv⟩
    · intro V ho hv
      obtain ⟨W, hw, he⟩ := isOpen_induced_iff.mp ho
      rw [← he] at hv ⊢
      obtain ⟨D, hd, hle⟩ := hb.2 W hw hv
      exact ⟨U ⟨D, hd⟩, mem_range_self _, preimage_mono hle⟩
  exact (localWeightAt_le_familyCardinal_of_basis H hu).trans
    (Cardinal.mk_range_le.trans hc)

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- Finite local weight characterizes finite profinite groups. -/
theorem localWeight_lt_aleph0_iff : localWeight G < ℵ₀ ↔ Finite G := by
  constructor
  · intro h
    by_contra hf
    have : Infinite G := not_finite_iff_infinite.mp hf
    exact h.not_ge (aleph0_le_localWeight_of_infinite_profiniteGroup G)
  · intro hf
    rw [localWeight_of_finite]
    exact Cardinal.one_lt_aleph0

/-- Every clopen neighborhood basis of an infinite profinite group has
cardinality equal to its local weight. -/
theorem familyCardinal_eq_localWeight [Infinite G] {B : Set (Set G)}
    (hb : IsNeighborhoodBasisAt G 1 B) (hc : ∀ U ∈ B, IsClopen U) :
    familyCardinal G B = localWeight G := by
  obtain ⟨he, hr⟩ := localWeight_eq_weight_and_weight_eq_rho_of_infinite_profiniteGroup G
  refine le_antisymm ?_ (localWeightAt_le_familyCardinal_of_basis G hb)
  rw [he, hr]
  exact familyCardinal_le_rho_of_clopenFamily G hc

end ProCGroups.LocalWeight
