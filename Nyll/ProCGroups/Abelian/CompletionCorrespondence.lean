/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Completion.TopologicalCriteria
public import Nyll.ProCGroups.Abelian.DegreeOpenSubgroups
public import Mathlib.Algebra.Group.TypeTags.Hom

/-! # Reciprocity on the profinite completion from the open correspondence -/

@[expose] public section

noncomputable section

open LocalClassFieldTheory

namespace ProCGroups.Abelian

variable {A G : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G]
    (r : A →+ Additive G) (hc : Continuous r) (hd : DenseRange r)
    (he : ∀ H : OpenAddSubgroup A, Finite (A ⧸ H.toAddSubgroup) → Corresponds r H.toAddSubgroup)

/-- An open correspondence for finite-index subgroups suffices. This
includes the degree-restricted correspondence over a finite field. -/
def completionEquivOfCorrespondence (hc : Continuous r) (hd : DenseRange r)
    (he : ∀ H : OpenAddSubgroup A, Finite (A ⧸ H.toAddSubgroup) → Corresponds r H.toAddSubgroup) :
    TopologicalProfiniteCompletion (Multiplicative A) ≃ₜ* G := by
  let P := ProfiniteGrp.of G
  let f : Multiplicative A →ₜ* P := ⟨r.toMultiplicativeLeft, hc⟩
  let F := topologicalProfiniteCompletionLift P f
  have hs : Function.Surjective F :=
    topologicalProfiniteCompletionLift_surjective_of_denseRange P f hd
  have hi : Function.Injective F := by
    apply topologicalProfiniteCompletionLift_injective_of_preimage_cofinal P f
    intro H
    let K : OpenAddSubgroup A :=
      ⟨H.toOpenNormalSubgroup.toSubgroup.toAddSubgroup, H.toOpenNormalSubgroup.isOpen⟩
    have : K.toAddSubgroup.FiniteIndex :=
      Subgroup.finiteIndex_toAddSubgroup_iff.mpr H.finiteIndex'
    obtain ⟨U, hU, -⟩ := (he K inferInstance).1
    let N : OpenNormalSubgroup G :=
      ⟨⟨U.toAddSubgroup.toSubgroup, U.isOpen⟩, inferInstance⟩
    refine ⟨N, fun a ha => ?_⟩
    change a.toAdd ∈ K.toAddSubgroup
    rw [← hU]
    exact ha
  exact { Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hi, hs⟩)
    F.continuous with map_mul' := F.map_mul }

@[simp]
theorem completionEquivOfCorrespondence_map (a : A) :
    completionEquivOfCorrespondence r hc hd he
      (topologicalProfiniteCompletionMap (Multiplicative A) (Multiplicative.ofAdd a)) =
        (r a).toMul :=
  topologicalProfiniteCompletionLift_map (ProfiniteGrp.of G)
    ⟨r.toMultiplicativeLeft, hc⟩ (Multiplicative.ofAdd a)

end ProCGroups.Abelian
