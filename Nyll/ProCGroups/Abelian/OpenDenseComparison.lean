/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Topologies.DenseSubgroupPullback
public import Mathlib.Algebra.Group.TypeTags.Hom

/-! # Comparing open subgroups along a dense map -/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [TopologicalSpace A]
    [TopologicalSpace B] [IsTopologicalAddGroup B]
    (f : A →+ B) (hc : Continuous f) (hd : DenseRange f)

include hd in
/-- Both inclusion and equality of open subgroups are detected on the
dense image. No separation or compactness assumption is needed. -/
theorem comap_le_iff_of_dense (U V : OpenAddSubgroup B) :
    OpenAddSubgroup.comap f hc U ≤ OpenAddSubgroup.comap f hc V ↔ U ≤ V := by
  let m : Multiplicative A →* Multiplicative B := f.toMultiplicative
  let W (H : OpenAddSubgroup B) : OpenSubgroup (Multiplicative B) :=
    ⟨H.toAddSubgroup.toSubgroup, H.isOpen⟩
  exact ProCGroups.openSubgroup_comap_le_comap_iff m hd (W U) (W V)

/-- If every open subgroup is induced, pullback identifies the ordered
sets of open subgroups. The inverse is uniquely determined. -/
def openOrderIsoOfDense (hd : DenseRange f)
    (he : ∀ U : OpenAddSubgroup A, ∃ V : OpenAddSubgroup B,
      V.toAddSubgroup.comap f = U.toAddSubgroup) :
    OpenAddSubgroup B ≃o OpenAddSubgroup A := by
  have hi : Function.Injective (OpenAddSubgroup.comap f hc) := by
    intro U V h
    exact le_antisymm ((comap_le_iff_of_dense f hc hd U V).mp h.le)
      ((comap_le_iff_of_dense f hc hd V U).mp h.ge)
  have hs : Function.Surjective (OpenAddSubgroup.comap f hc) := by
    intro U
    obtain ⟨V, h⟩ := he U
    exact ⟨V, OpenAddSubgroup.ext fun a => SetLike.ext_iff.mp h a⟩
  exact ⟨Equiv.ofBijective _ ⟨hi, hs⟩, comap_le_iff_of_dense f hc hd _ _⟩

end ProCGroups.Abelian
