/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Restricting open homomorphisms to saturated subgroups -/

@[expose] public section

open Topology

namespace ProCGroups

variable {G H : Type*} [Group G] [Group H] (q : G →* H) (S : Subgroup G)

/-- Restriction to a subgroup, with codomain its image. -/
def restrictToImage : S →* S.map q :=
  (q.comp S.subtype).codRestrict _ fun s => ⟨s, s.property, rfl⟩

theorem surjective_restrictToImage : Function.Surjective (restrictToImage q S) := by
  rintro ⟨y, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

variable [TopologicalSpace G] [TopologicalSpace H]

theorem isOpenMap_restrictToImage (ho : IsOpenMap q) (hk : q.ker ≤ S) :
    IsOpenMap (restrictToImage q S) := by
  intro U hU
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  refine isOpen_induced_iff.mpr ⟨q '' V, ho V hV, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, he⟩
    have hx' : x ∈ (S.map q).comap q := show q x ∈ S.map q from he.symm ▸ y.property
    rw [Subgroup.comap_map_eq_self hk] at hx'
    exact ⟨⟨x, hx'⟩, hx, Subtype.ext he⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

theorem isQuotientMap_restrictToImage (hc : Continuous q) (ho : IsOpenMap q)
    (hk : q.ker ≤ S) : IsQuotientMap (restrictToImage q S) :=
  (isOpenMap_restrictToImage q S ho hk).isQuotientMap
    ((hc.comp continuous_subtypeVal).subtype_mk _) (surjective_restrictToImage q S)

end ProCGroups
