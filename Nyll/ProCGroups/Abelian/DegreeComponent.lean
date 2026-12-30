/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.ComponentReciprocity
public import Nyll.ProCGroups.Abelian.DegreeOpenSubgroups

/-! # Component quotients of degree-zero groups -/

public section

open Filter Topology

namespace ProCGroups.Abelian

variable {A B : Type*} [AddCommGroup A] [TopologicalSpace A] [NonarchimedeanAddGroup A]
    [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    (K : AddSubgroup A)

/-- The subgroup topology passes to arbitrary subquotients, including
non-Hausdorff ones. -/
theorem nonarchimedean_subquotient (D : AddSubgroup K) :
    NonarchimedeanAddGroup (K ⧸ D) where
  is_nonarchimedean := by
    intro U hU
    let q := QuotientAddGroup.mk' D
    have hq : Continuous q := QuotientAddGroup.continuous_mk
    have h : q ⁻¹' U ∈ 𝓝 (0 : K) := hq.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hU)
    rw [nhds_subtype] at h
    obtain ⟨V, hv, hle⟩ := mem_comap.mp h
    obtain ⟨L, hl⟩ := NonarchimedeanAddGroup.is_nonarchimedean V hv
    let H := OpenAddSubgroup.comap K.subtype continuous_subtypeVal L
    have ho : IsOpenMap q := QuotientAddGroup.isOpenMap_coe
    refine ⟨⟨H.toAddSubgroup.map q, ho _ H.isOpen⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hle (hl (a := x.val) hx)

variable (r : K →+ B) (hc : Continuous r)
    (he : ∀ H : OpenAddSubgroup K, Corresponds r H.toAddSubgroup)
    (V : OpenAddSubgroup B) (hv : V.toAddSubgroup ≤ r.range)

include hc he hv in
omit [NonarchimedeanAddGroup A] in
/-- Uniqueness of the correspondence turns an open subgroup in the image
into surjectivity. -/
theorem surjective_of_corresponds : Function.Surjective r := by
  let f := (⟨r, hc⟩ : K →ₜ+ B)
  exact surjective_of_open_range_of_unique f (he ⊤).1 V hv

include hc he hv in
/-- The map on degree-zero parts modulo the identity component with its
quotient topology. In particular, it is compact if the target is compact. -/
theorem exists_equiv_of_corresponds [TotallyDisconnectedSpace B] :
    ∃ e : (K ⧸ AddSubgroup.connectedComponentOfZero K) ≃ₜ+ B, ∀ x : K,
      e (QuotientAddGroup.mk x) = r x := by
  have := nonarchimedean_subquotient K (AddSubgroup.connectedComponentOfZero K)
  let f := (⟨r, hc⟩ : K →ₜ+ B)
  exact exists_component_equiv f (fun H ↦ (he H).1.exists)
    (surjective_of_corresponds K r hc he V hv)

end ProCGroups.Abelian
