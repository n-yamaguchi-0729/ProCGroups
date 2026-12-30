/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.DegreeComponent

/-! # The connected component of a quotient with a basis of open subgroups -/

public section

open Filter Topology

namespace ProCGroups.Abelian

variable {A B : Type*} [AddCommGroup A] [TopologicalSpace A] [NonarchimedeanAddGroup A]
    [AddCommGroup B] [TopologicalSpace B]

/-- The subgroup being divided out need not be closed. -/
theorem nonarchimedean_quotient (D : AddSubgroup A) :
    NonarchimedeanAddGroup (A ⧸ D) where
  is_nonarchimedean := by
    intro U hU
    let q := QuotientAddGroup.mk' D
    have hq : Continuous q := QuotientAddGroup.continuous_mk
    have h : q ⁻¹' U ∈ 𝓝 (0 : A) := hq.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hU)
    obtain ⟨L, hl⟩ := NonarchimedeanAddGroup.is_nonarchimedean _ h
    have ho : IsOpenMap q := QuotientAddGroup.isOpenMap_coe
    refine ⟨⟨L.toAddSubgroup.map q, ho _ L.isOpen⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hl hx

/-- An open correspondence away from degree zero detects the kernel
on a group with a basis of open subgroups. -/
theorem ker_eq_component_of_degree_corresponds [TotallyDisconnectedSpace B]
    (ρ : A →+ B) (d : A →+ ℤ) (hρ : Continuous ρ) (hd : Continuous d)
    {t : A} (ht : 0 < d t) (hk : ρ.ker ≤ d.ker)
    (he : ∀ H : OpenAddSubgroup A, H.toAddSubgroup.map d ≠ ⊥ → Corresponds ρ H.toAddSubgroup) :
    ρ.ker = AddSubgroup.connectedComponentOfZero A := by
  have := nonarchimedean_quotient (AddSubgroup.connectedComponentOfZero A)
  apply le_antisymm
  · refine le_trans ?_ (iInf_openAddSubgroup_le _ isClosed_connectedComponent)
    exact le_iInf (ker_le_open_of_correspondence ρ d he hd ht hk)
  · intro x hx
    have hm := hρ.mapsTo_connectedComponent 0 hx
    rw [map_zero, connectedComponent_eq_singleton, Set.mem_singleton_iff] at hm
    exact hm

end ProCGroups.Abelian
