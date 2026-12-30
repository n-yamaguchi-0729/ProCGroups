/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Algebra.Group.Compact

/-! # Open images of composites of compact abelian groups -/

public section

namespace ProCGroups.Abelian

variable {A B C : Type*} [CommGroup A] [TopologicalSpace A] [CompactSpace A]
    [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B] [CompactSpace B]
    [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C] [T2Space C] [CompactSpace C]
    (f : A →ₜ* B) (g : B →ₜ* C)

theorem isOpen_range_iff_index_ne_zero :
    IsOpen (Set.range f) ↔ f.toMonoidHom.range.index ≠ 0 := by
  constructor
  · intro ho
    have := Subgroup.quotient_finite_of_isOpen f.toMonoidHom.range ho
    exact Subgroup.index_ne_zero_of_finite
  · intro h
    have : f.toMonoidHom.range.FiniteIndex := ⟨h⟩
    exact Subgroup.isOpen_of_isClosed_of_finiteIndex f.toMonoidHom.range
      (isCompact_range f.continuous).isClosed

omit [TopologicalSpace A] [CompactSpace A] [TopologicalSpace B] [IsTopologicalGroup B]
    [T2Space B] [CompactSpace B] [TopologicalSpace C] [IsTopologicalGroup C] [T2Space C]
    [CompactSpace C] in
theorem range_index_comp (u : A →* B) (v : B →* C) :
    u.range.index * v.range.index = u.range.relIndex v.ker * (v.comp u).range.index := by
  rw [MonoidHom.range_comp, Subgroup.index_map, ← mul_assoc,
    ← Subgroup.relIndex_sup_left v.ker u.range, Subgroup.relIndex_mul_index le_sup_left]

theorem isOpen_range_comp (hf : IsOpen (Set.range f)) (hg : IsOpen (Set.range g)) :
    IsOpen (Set.range (g.comp f)) := by
  apply (isOpen_range_iff_index_ne_zero _).mpr
  have h := mul_ne_zero ((isOpen_range_iff_index_ne_zero f).mp hf)
    ((isOpen_range_iff_index_ne_zero g).mp hg)
  rw [range_index_comp] at h
  exact (mul_ne_zero_iff.mp h).2

/-- If the projection has finite kernel, a subgroup with open projected
image is itself open. -/
theorem isOpen_range_of_comp (hk : Finite g.toMonoidHom.ker)
    (ho : IsOpen (Set.range (g.comp f))) : IsOpen (Set.range f) := by
  have hu : f.toMonoidHom.range.relIndex g.toMonoidHom.ker ≠ 0 :=
    Subgroup.index_ne_zero_of_finite
  have ht := (isOpen_range_iff_index_ne_zero (g.comp f)).mp ho
  have h : f.toMonoidHom.range.index * g.toMonoidHom.range.index ≠ 0 := by
    rw [range_index_comp]
    exact mul_ne_zero hu ht
  exact (isOpen_range_iff_index_ne_zero f).mpr (mul_ne_zero_iff.mp h).1

end ProCGroups.Abelian
