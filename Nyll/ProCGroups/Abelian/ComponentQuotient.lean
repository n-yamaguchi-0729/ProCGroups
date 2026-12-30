/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.CountableSumTopology

/-! # Identity components after an open quotient

The source need only have a subgroup topology modulo its component.
Neither the source nor the target has to be Hausdorff.
-/

public section

open Topology

namespace ProCGroups.Abelian

variable {A B : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    [NonarchimedeanAddGroup (A ⧸ AddSubgroup.connectedComponentOfZero A)]
    (f : A →+ B) (hc : Continuous f) (ho : IsOpenMap f)

local notation "D" => AddSubgroup.connectedComponentOfZero A
local notation "E" => AddSubgroup.connectedComponentOfZero B

include hc ho

/-- A continuous open homomorphism that kills the component carries
the subgroup topology to its target. -/
theorem nonarchimedean_of_component_le_ker (h : D ≤ f.ker) : NonarchimedeanAddGroup B := by
  let g := QuotientAddGroup.lift D f h
  have hgc : Continuous g := continuous_coinduced_dom.2 hc
  have hgo : IsOpenMap g := IsOpenMap.of_comp (f := QuotientAddGroup.mk' D)
    QuotientAddGroup.continuous_mk (QuotientAddGroup.mk'_surjective _) ho
  refine { is_nonarchimedean := ?_ }
  intro U hU
  have hu : g ⁻¹' U ∈ 𝓝 (0 : A ⧸ D) :=
    hgc.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hU)
  obtain ⟨V, hv⟩ := NonarchimedeanAddGroup.is_nonarchimedean _ hu
  refine ⟨⟨V.toAddSubgroup.map g, hgo _ V.isOpen⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact hv ha

/-- The inverse image of the component is the closed sum of the
kernel and the component of the source. -/
theorem comap_component_of_open :
    (E).comap f = (f.ker ⊔ D).topologicalClosure := by
  let H := (f.ker ⊔ D).topologicalClosure
  have hs : f.ker ⊔ D ≤ (E).comap f := by
    apply sup_le ((E).ker_le_comap f)
    intro a ha
    have h := hc.mapsTo_connectedComponent 0 ha
    rw [map_zero] at h
    exact h
  refine le_antisymm ?_ (AddSubgroup.topologicalClosure_minimal _ hs
    (isClosed_connectedComponent.preimage hc))
  have : NonarchimedeanAddGroup (A ⧸ H) := by
    apply nonarchimedean_of_component_le_ker (QuotientAddGroup.mk' H)
      QuotientAddGroup.continuous_mk QuotientAddGroup.isOpenMap_coe
    rw [QuotientAddGroup.ker_mk']
    exact le_sup_right.trans (AddSubgroup.le_topologicalClosure _)
  have : IsClosed (H : Set A) := AddSubgroup.isClosed_topologicalClosure _
  intro a ha
  by_contra hn
  let q := QuotientAddGroup.mk' H
  have he : q a ≠ 0 := mt (QuotientAddGroup.eq_zero_iff a).mp hn
  obtain ⟨V, hv⟩ := NonarchimedeanAddGroup.is_nonarchimedean ({q a}ᶜ : Set (A ⧸ H))
    (isClosed_singleton.isOpen_compl.mem_nhds he.symm)
  let U : OpenAddSubgroup A :=
    ⟨V.toAddSubgroup.comap q, V.isOpen.preimage QuotientAddGroup.continuous_mk⟩
  have hl : f.ker ≤ U.toAddSubgroup := by
    apply le_trans _ (V.toAddSubgroup.ker_le_comap q)
    rw [QuotientAddGroup.ker_mk']
    exact le_sup_left.trans (AddSubgroup.le_topologicalClosure _)
  have ho' : IsOpen ((U.toAddSubgroup.map f) : Set B) := ho _ U.isOpen
  have hcl : IsClopen ((U.toAddSubgroup.map f) : Set B) :=
    ⟨AddSubgroup.isClosed_of_isOpen _ ho', ho'⟩
  have h : a ∈ (U.toAddSubgroup.map f).comap f :=
    hcl.connectedComponent_subset (AddSubgroup.zero_mem _) ha
  rw [AddSubgroup.comap_map_eq, sup_eq_left.mpr hl] at h
  exact hv (a := q a) h rfl

end ProCGroups.Abelian
