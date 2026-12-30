/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Topologies.DenseSubgroupPullback
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Order

/-!
# Open subgroups under a dense homomorphism

Cosets of open subgroups meet the dense source, regardless of normality.
The resulting bijection respects multiplication in the normal case.
-/

@[expose] public section

namespace ProCGroups.Completion

variable {A B : Type*} [Group A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (f : A →* B) (hf : DenseRange f) {U V : Subgroup B}

include hf

/-- Pullback followed by closure of the image recovers any open subgroup. -/
theorem closure_map_comap (hu : IsOpen (U : Set B)) :
    ((U.comap f).map f).topologicalClosure = U :=
  le_antisymm (Subgroup.topologicalClosure_minimal _ (Subgroup.map_comap_le f U)
    (U.isClosed_of_isOpen hu)) (hf.subset_closure_image_preimage_of_isOpen hu)

omit [IsTopologicalGroup B] in
/-- Restricting a dense homomorphism to the preimage of an open subgroup
gives a dense homomorphism into that subgroup. -/
theorem denseRange_subgroupComap (hu : IsOpen (U : Set B)) : DenseRange (f.subgroupComap U) := by
  apply Topology.IsInducing.subtypeVal.dense_iff.mpr
  intro y
  refine closure_mono ?_ (hf.subset_closure_image_preimage_of_isOpen hu y.property)
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨f.subgroupComap U ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, rfl⟩

/-- A normal subgroup of a dense source has normal image closure in
the target. -/
theorem normal_closure_map (N : Subgroup A) [N.Normal] : (N.map f).topologicalClosure.Normal := by
  constructor
  intro b hb y
  apply hf.induction_on (p := fun y ↦ y * b * y⁻¹ ∈ (N.map f).topologicalClosure) y
  · exact (N.map f).isClosed_topologicalClosure.preimage
      ((continuous_id.mul continuous_const).mul continuous_inv)
  intro a
  have h : Set.MapsTo (fun z ↦ f a * z * (f a)⁻¹) (N.map f : Set B) (N.map f : Set B) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨a * x * a⁻¹, Subgroup.Normal.conj_mem _ hx _,
      by rw [map_mul, map_mul, map_inv]⟩
  exact h.closure ((continuous_const.mul continuous_id).mul continuous_const) hb

/-- Normality of an open subgroup can be checked in a dense source. -/
theorem normal_comap_iff (hu : IsOpen (U : Set B)) : (U.comap f).Normal ↔ U.Normal := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comap f⟩
  have hh := normal_closure_map f hf (U.comap f)
  rwa [closure_map_comap f hf hu] at hh

/-- The canonical map of left coset spaces for an open subgroup is bijective. -/
noncomputable def cosetEquiv (hu : IsOpen (U : Set B)) : (A ⧸ U.comap f) ≃ (B ⧸ U) := by
  have : DiscreteTopology (B ⧸ U) := QuotientGroup.discreteTopology hu
  have he (x y : A) : x⁻¹ * y ∈ U.comap f ↔ (f x)⁻¹ * f y ∈ U := by
    rw [Subgroup.mem_comap, map_mul, map_inv]
  let q : (A ⧸ U.comap f) → B ⧸ U := Quotient.map' f fun x y h ↦
    QuotientGroup.leftRel_apply.mpr ((he x y).mp (QuotientGroup.leftRel_apply.mp h))
  refine Equiv.ofBijective q ⟨?_, ?_⟩
  · intro x y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    exact fun h ↦ QuotientGroup.eq.mpr ((he a b).mpr (QuotientGroup.eq.mp h))
  · have hs : Function.Surjective ((QuotientGroup.mk : B → B ⧸ U) ∘ f) :=
      denseRange_discrete.mp (QuotientGroup.mk_surjective.denseRange.comp hf
        QuotientGroup.continuous_mk)
    intro y
    obtain ⟨a, rfl⟩ := hs y
    exact ⟨QuotientGroup.mk a, rfl⟩

/-- The coset equivalence is induced by the dense homomorphism. -/
theorem cosetEquiv_mk (hu : IsOpen (U : Set B)) (a : A) :
    cosetEquiv f hf hu (QuotientGroup.mk a) = QuotientGroup.mk (f a) := rfl

/-- In the normal case the coset equivalence is an isomorphism of groups. -/
noncomputable def quotientEquiv [U.Normal] (hu : IsOpen (U : Set B)) :
    (A ⧸ U.comap f) ≃* (B ⧸ U) where
  toEquiv := cosetEquiv f hf hu
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    exact congrArg QuotientGroup.mk (map_mul f a b)

/-- Pullback along a dense map preserves the index of an open subgroup. -/
theorem index_comap (hu : IsOpen (U : Set B)) : (U.comap f).index = U.index := by
  rw [Subgroup.index_eq_card, Subgroup.index_eq_card]
  exact Nat.card_congr (cosetEquiv f hf hu)

/-- Relative indices of open subgroups are preserved as well. -/
theorem relIndex_comap (hu : IsOpen (U : Set B)) (hv : IsOpen (V : Set B)) :
    (U.comap f).relIndex (V.comap f) = U.relIndex V :=
  index_comap (U := U.subgroupOf V) (f.subgroupComap V) (denseRange_subgroupComap f hf hv)
    (show IsOpen (U.subgroupOf V : Set V) from hu.preimage continuous_subtypeVal)

end ProCGroups.Completion
