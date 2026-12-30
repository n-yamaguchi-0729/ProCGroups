/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.CountableSumTopology
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Algebra.Group.Neighborhood

/-! # From open subgroups to a topological isomorphism

The group-theoretic step of Kerz–Schmidt 8.8–8.9. A curve contributing
an open subgroup of the target suffices. One can prove surjectivity
before proving compactness of the component quotient.
-/

public section

open Filter Topology

namespace ProCGroups.Abelian

variable {A B : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    (ρ : A →ₜ+ B)

local notation "D" => AddSubgroup.connectedComponentOfZero A
local notation "r" => ρ.toAddMonoidHom

omit [IsTopologicalAddGroup A] in
/-- When the range contains one open subgroup, uniqueness over the
whole source already implies surjectivity. -/
theorem surjective_of_open_range_of_unique
    (hu : ∃! V : OpenAddSubgroup B, V.toAddSubgroup.comap r = ⊤)
    (L : OpenAddSubgroup B) (hl : L.toAddSubgroup ≤ (r).range) :
    Function.Surjective ρ := by
  let V : OpenAddSubgroup B := ⟨(r).range, AddSubgroup.isOpen_mono hl L.isOpen⟩
  have he : V = ⊤ := hu.unique (eq_top_iff.mpr fun x _ ↦ ⟨x, rfl⟩) rfl
  intro b
  change b ∈ V
  rw [he]
  exact trivial

variable [NonarchimedeanAddGroup (A ⧸ AddSubgroup.connectedComponentOfZero A)]
    (ho : ∀ H : OpenAddSubgroup A, ∃ V : OpenAddSubgroup B, V.toAddSubgroup.comap ρ.toAddMonoidHom =
      H.toAddSubgroup)

include ho in
omit [IsTopologicalAddGroup B] in
/-- Existence in the open subgroup correspondence identifies the kernel,
without requiring compactness or surjectivity. -/
theorem ker_eq_component_of_openSubgroups [TotallyDisconnectedSpace B] :
    (r).ker = D := by
  apply le_antisymm
  · refine le_trans ?_ (iInf_openAddSubgroup_le D isClosed_connectedComponent)
    refine le_iInf fun H ↦ ?_
    obtain ⟨V, hV⟩ := ho H
    rw [← hV]
    exact fun x hx ↦ show r x ∈ V from (show r x = 0 from hx) ▸ V.zero_mem
  · intro x hx
    have he := (show Continuous ρ from ρ.continuous).mapsTo_connectedComponent 0 hx
    rw [connectedComponent_eq_singleton, map_zero] at he
    exact he

include ho in
/-- Existence controls the inverse topology too. The result records
the action on representatives, so that it can be used in norm diagrams. -/
theorem exists_component_equiv [TotallyDisconnectedSpace B] (hs : Function.Surjective ρ) :
    ∃ e : (A ⧸ D) ≃ₜ+ B, ∀ a : A, e (QuotientAddGroup.mk a) = ρ a := by
  let q := QuotientAddGroup.mk' D
  have hq : IsQuotientMap q := QuotientAddGroup.isQuotientMap_mk D
  let e := (QuotientAddGroup.quotientAddEquivOfEq
    (ker_eq_component_of_openSubgroups ρ ho).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective r hs)
  have he (a : A) : e (q a) = ρ a := rfl
  have hc : Continuous e := hq.continuous_iff.mpr ρ.continuous
  have hi : Continuous e.symm := by
    apply continuous_of_continuousAt_zero e.symm
    rw [ContinuousAt, map_zero]
    intro U hU
    obtain ⟨K, hK⟩ := NonarchimedeanAddGroup.is_nonarchimedean U hU
    let H : OpenAddSubgroup A :=
      ⟨K.toAddSubgroup.comap q, K.isOpen.preimage hq.continuous⟩
    obtain ⟨V, hV⟩ := ho H
    apply mem_of_superset (V.isOpen.mem_nhds V.zero_mem)
    intro b hb
    obtain ⟨a, rfl⟩ := hs b
    change e.symm (ρ a) ∈ U
    rw [← he, AddEquiv.symm_apply_apply]
    apply hK
    change a ∈ H.toAddSubgroup
    rw [← hV]
    exact hb
  exact ⟨⟨e, hc, hi⟩, he⟩

end ProCGroups.Abelian
