/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Transport of topological quotients between presentations -/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

variable {A B : Type*} [AddCommGroup A] [TopologicalSpace A]
    [AddCommGroup B] [TopologicalSpace B]
    (e : A ≃ₜ+ B) (H : AddSubgroup A) (K : AddSubgroup B)
    (h : ∀ a : A, e a ∈ K ↔ a ∈ H)

/-- A topological isomorphism preserving subgroup membership identifies
the quotient topologies even when the subgroups are not closed. -/
def quotientTransport (h : ∀ a : A, e a ∈ K ↔ a ∈ H) : (A ⧸ H) ≃ₜ+ (B ⧸ K) := by
  have he : H.map e.toAddEquiv.toAddMonoidHom = K := by
    ext b
    obtain ⟨a, rfl⟩ := e.surjective b
    exact (AddSubgroup.mem_map_iff_mem e.injective).trans (h a).symm
  exact ⟨QuotientAddGroup.congr H K e.toAddEquiv he,
    continuous_coinduced_dom.2 (QuotientAddGroup.continuous_mk.comp e.continuous),
    continuous_coinduced_dom.2 (QuotientAddGroup.continuous_mk.comp e.symm.continuous)⟩

@[simp]
theorem quotientTransport_mk (a : A) :
    quotientTransport e H K h (QuotientAddGroup.mk a) = QuotientAddGroup.mk (e a) := rfl

@[simp]
theorem quotientTransport_symm_mk (b : B) :
    (quotientTransport e H K h).symm (QuotientAddGroup.mk b) =
      QuotientAddGroup.mk (e.symm b) := rfl

variable [IsTopologicalAddGroup A] [IsTopologicalAddGroup B]

local notation "D" => AddSubgroup.connectedComponentOfZero

/-- Change of coordinates on component groups. -/
def componentTransport : (A ⧸ D A) ≃ₜ+ (B ⧸ D B) :=
  quotientTransport e _ _ fun a => by
    constructor
    · intro ha
      have hc : Continuous e.symm := e.symm.continuous
      have hm := hc.mapsTo_connectedComponent 0 ha
      rw [map_zero, e.symm_apply_apply] at hm
      exact hm
    · intro ha
      have hc : Continuous e := e.continuous
      have hm := hc.mapsTo_connectedComponent 0 ha
      rw [map_zero] at hm
      exact hm

@[simp]
theorem componentTransport_mk (a : A) :
    componentTransport e (QuotientAddGroup.mk a) = QuotientAddGroup.mk (e a) := rfl

end ProCGroups.Abelian
