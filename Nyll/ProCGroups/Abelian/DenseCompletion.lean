/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Completion.TopologicalCriteria
public import Nyll.ProCGroups.Topologies.DenseOpenQuotient
public import Mathlib.Algebra.Group.TypeTags.Hom

/-! # Completion along a dense homomorphism inducing all open subgroups -/

@[expose] public section

noncomputable section

open LocalClassFieldTheory

namespace ProCGroups.Abelian

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [TopologicalSpace A]
    [TopologicalSpace B] [IsTopologicalAddGroup A] [IsTopologicalAddGroup B]
    (f : A →+ B) (hc : Continuous f) (hd : DenseRange f)
    (he : ∀ U : OpenAddSubgroup A, ∃ V : OpenAddSubgroup B,
      V.toAddSubgroup.comap f = U.toAddSubgroup)

/-- Restricting to a dense group that sees precisely the same open
subgroups does not change the profinite completion. -/
def completionEquivOfDense (hc : Continuous f) (hd : DenseRange f)
    (he : ∀ U : OpenAddSubgroup A, ∃ V : OpenAddSubgroup B,
      V.toAddSubgroup.comap f = U.toAddSubgroup) :
    TopologicalProfiniteCompletion (Multiplicative A) ≃ₜ*
      TopologicalProfiniteCompletion (Multiplicative B) := by
  let P := TopologicalProfiniteCompletion (Multiplicative B)
  let u : Multiplicative A →ₜ* Multiplicative B := ⟨f.toMultiplicative, hc⟩
  let r := (topologicalProfiniteCompletionMap _).comp u
  let F := topologicalProfiniteCompletionMapHom u
  have hs : Function.Surjective F := topologicalProfiniteCompletionLift_surjective_of_denseRange
    P r ((topologicalProfiniteCompletionMap_denseRange _).comp
      (show DenseRange u from hd) (topologicalProfiniteCompletionMap _).continuous)
  have hi : Function.Injective F := by
    apply topologicalProfiniteCompletionLift_injective_of_preimage_cofinal P r
    intro H
    let K : OpenAddSubgroup A :=
      ⟨H.toOpenNormalSubgroup.toSubgroup.toAddSubgroup, H.toOpenNormalSubgroup.isOpen⟩
    have : K.toAddSubgroup.FiniteIndex :=
      Subgroup.finiteIndex_toAddSubgroup_iff.mpr H.finiteIndex'
    obtain ⟨V, hv⟩ := he K
    have e := denseOpenQuotientAddEquiv f hc hd K.toAddSubgroup V hv
    have : Finite (B ⧸ V.toAddSubgroup) := Finite.of_surjective _ e.surjective
    let N : OpenFiniteIndexNormalSubgroup (Multiplicative B) :=
      ⟨⟨⟨V.toAddSubgroup.toSubgroup, V.isOpen⟩, inferInstance⟩,
        (AddSubgroup.finiteIndex_toSubgroup_iff _).mpr
          AddSubgroup.finiteIndex_of_finite_quotient⟩
    let q := topologicalProfiniteCompletionProjection _ N
    have : DiscreteTopology (openFiniteQuotient (Multiplicative B) N) := ⟨rfl⟩
    let L : OpenNormalSubgroup P :=
      ⟨⟨q.toMonoidHom.ker, (isOpen_discrete {1}).preimage q.continuous⟩, inferInstance⟩
    refine ⟨L, fun a ha => ?_⟩
    change a.toAdd ∈ K.toAddSubgroup
    rw [← hv]
    exact (QuotientGroup.eq_one_iff (N := N.toOpenNormalSubgroup.toSubgroup) (u a)).mp ha
  exact { Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hi, hs⟩)
    F.continuous with map_mul' := F.map_mul }

@[simp]
theorem completionEquivOfDense_map (a : A) :
    completionEquivOfDense f hc hd he
      (topologicalProfiniteCompletionMap (Multiplicative A) (Multiplicative.ofAdd a)) =
        topologicalProfiniteCompletionMap (Multiplicative B) (Multiplicative.ofAdd (f a)) :=
  topologicalProfiniteCompletionMapHom_map ⟨f.toMultiplicative, hc⟩ (Multiplicative.ofAdd a)

end ProCGroups.Abelian
