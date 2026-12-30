/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Separation
public import Nyll.ProCGroups.FiniteGroups.Actions.CyclicStabilizerRecognition
public import Nyll.ProCGroups.FiniteGroups.Actions.FixedPointRecognition

/-!
# Recognizing finite families of closed inertia subgroups

Existing fixed-point recognition supplies the finite-action argument. Finite intersections
of separating quotients then recover a finite family of actual closed subgroups. No
compatibility of the finite-level bijections is required.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.ProC

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

omit [T2Space G] in
/-- Two different closed subgroups have different images in a finite quotient. -/
theorem exists_quotient_image_ne_of_closedSubgroup_ne
    (H K : ClosedSubgroup G) (hne : H ≠ K) :
    ∃ U : OpenNormalSubgroup G,
      (H : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)) ≠
        (K : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)) := by
  by_contra! h
  apply hne
  apply le_antisymm
  · intro g hg
    apply (ProCGroups.mem_closed_iff_forall_openNormal_quotient K.isClosed').mpr
    intro U
    have hm : QuotientGroup.mk' (U : Subgroup G) g ∈
        (K : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)) := by
      rw [← h U]
      exact ⟨g, hg, rfl⟩
    exact hm
  · intro g hg
    apply (ProCGroups.mem_closed_iff_forall_openNormal_quotient H.isClosed').mpr
    intro U
    have hm : QuotientGroup.mk' (U : Subgroup G) g ∈
        (H : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)) := by
      rw [h U]
      exact ⟨g, hg, rfl⟩
    exact hm

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- Equality of subgroup images descends to every coarser finite quotient. -/
theorem quotient_image_eq_of_le {U V : OpenNormalSubgroup G} (hVU : V ≤ U)
    (H K : Subgroup G)
    (heq : H.map (QuotientGroup.mk' (V : Subgroup G)) =
      K.map (QuotientGroup.mk' (V : Subgroup G))) :
    H.map (QuotientGroup.mk' (U : Subgroup G)) =
      K.map (QuotientGroup.mk' (U : Subgroup G)) := by
  let f : (G ⧸ (V : Subgroup G)) →* (G ⧸ (U : Subgroup G)) :=
    QuotientGroup.map _ _ (MonoidHom.id G) hVU
  have hf : f.comp (QuotientGroup.mk' (V : Subgroup G)) =
      QuotientGroup.mk' (U : Subgroup G) := rfl
  have h := congrArg (fun S : Subgroup (G ⧸ (V : Subgroup G)) => S.map f) heq
  rw [Subgroup.map_map, Subgroup.map_map, hf] at h
  exact h

omit [T2Space G] in
/-- Membership in a finite family of closed subgroups is detected on finite quotient images. -/
theorem exists_eq_of_finite_quotient_images
    {ι : Type v} [Finite ι] (H : ClosedSubgroup G) (K : ι → ClosedSubgroup G)
    (himages : ∀ U : OpenNormalSubgroup G, ∃ i,
      (H : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)) =
        (K i : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))) :
    ∃ i, H = K i := by
  classical
  by_contra! hne
  choose U hU using fun i => exists_quotient_image_ne_of_closedSubgroup_ne H (K i) (hne i)
  let : Fintype ι := Fintype.ofFinite ι
  have hfinite (s : Finset ι) : ∃ V : OpenNormalSubgroup G, ∀ i ∈ s, V ≤ U i := by
    induction s using Finset.induction_on with
    | empty =>
        exact ⟨⊤, fun i hi => (Finset.notMem_empty i hi).elim⟩
    | @insert i s hi ih =>
        obtain ⟨V, hV⟩ := ih
        refine ⟨U i ⊓ V, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact fun _ hx => hx.1
        · exact fun _ hx => hV j hj hx.2
  obtain ⟨V, hV⟩ := hfinite Finset.univ
  obtain ⟨i, hi⟩ := himages V
  exact hU i (quotient_image_eq_of_le (hV i (Finset.mem_univ i))
    (H : Subgroup G) (K i : Subgroup G) hi)

omit [T2Space G] in
/-- Equality of the image sets in all finite quotients recovers the original finite families. -/
theorem range_closedSubgroup_eq_of_finite_quotient_images
    {ι κ : Type v} [Finite ι] [Finite κ]
    (H : ι → ClosedSubgroup G) (K : κ → ClosedSubgroup G)
    (himages : ∀ U : OpenNormalSubgroup G,
      Set.range (fun i => (H i : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))) =
        Set.range (fun j => (K j : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) :
    Set.range H = Set.range K := by
  ext S
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := exists_eq_of_finite_quotient_images (H i) K (by
      intro U
      have hm := (himages U) ▸ Set.mem_range_self
        (f := fun i => (H i : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))) i
      obtain ⟨j, hj⟩ := hm
      exact ⟨j, hj.symm⟩)
    exact ⟨j, hj.symm⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := exists_eq_of_finite_quotient_images (K j) H (by
      intro U
      have hm := (himages U).symm ▸ Set.mem_range_self
        (f := fun j => (K j : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))) j
      obtain ⟨i, hi⟩ := hm
      exact ⟨i, hi.symm⟩)
    exact ⟨i, hi.symm⟩

end ProCGroups.ProC

namespace MulAction

/-- For cyclic stabilizers, the existing finite-action recognition identifies the actual
sets of stabilizers, without choosing compatible point labels at different levels. -/
theorem range_stabilizer_eq_of_subgroup_orbit_counts
    {A X Y : Type*} [Group A] [Finite A]
    [MulAction A X] [MulAction A Y] [Finite X] [Finite Y]
    (hX : ∀ x : X, IsCyclic (stabilizer A x))
    (hY : ∀ y : Y, IsCyclic (stabilizer A y))
    (horbits : ∀ H : Subgroup A,
      Nat.card (orbitRel.Quotient H X) = Nat.card (orbitRel.Quotient H Y)) :
    Set.range (stabilizer A : X → Subgroup A) =
      Set.range (stabilizer A : Y → Subgroup A) := by
  obtain ⟨e, he⟩ := exists_equiv_of_card_fixedPoints_eq
    (card_fixedPoints_eq_of_card_orbits_eq_of_cyclic_stabilizers hX hY horbits)
  have hs (x : X) : stabilizer A x = stabilizer A (e x) := by
    ext a
    change a • x = x ↔ a • e x = e x
    rw [← he a x, e.injective.eq_iff]
  ext S
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨e x, (hs x).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨e.symm y, (hs (e.symm y)).trans (congrArg (stabilizer A) (e.apply_symm_apply y))⟩

end MulAction
