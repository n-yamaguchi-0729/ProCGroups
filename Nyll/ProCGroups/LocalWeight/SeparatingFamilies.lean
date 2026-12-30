/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.LocalWeight.CardinalInvariantsAndLocalWeight

/-!
# Local weight from separating clopen neighborhoods

For a continuous open map from a compact space, a family of clopen
neighborhoods separating a point from all other fibers bounds the local
weight at the image. The index type can live in a larger universe, as it
does for an ordinal segment.
-/

@[expose] public section

namespace ProCGroups.LocalWeight

open Set
open scoped Cardinal

universe u v

variable {Y : Type u} [TopologicalSpace Y]

/-- Every neighborhood basis contains a member, so local weight is positive. -/
theorem one_le_localWeightAt (y : Y) : 1 ≤ localWeightAt Y y := by
  obtain ⟨B, hb, hc⟩ := exists_neighborhoodBasisAt_cardinal_le_of_localWeightAt_le
    (x := y) le_rfl
  obtain ⟨U, hu, _⟩ := hb.2 univ isOpen_univ (mem_univ y)
  exact (Cardinal.one_le_iff_ne_zero.mpr fun h ↦
    (Cardinal.mk_eq_zero_iff.mp h).false (⟨U, hu⟩ : B)).trans hc

/-- Each isolated point has local weight one. -/
theorem localWeightAt_eq_one_of_isOpen_singleton {y : Y} (h : IsOpen ({y} : Set Y)) :
    localWeightAt Y y = 1 :=
  le_antisymm (localWeightAt_le_one_of_isOpen_singleton Y h) (one_le_localWeightAt y)

/-- A continuous open map transports a separating family of clopen
neighborhoods to an upper bound for local weight. For a finite family
the image point is isolated. -/
theorem localWeightAt_le_of_separating_clopens
    {X : Type*} [TopologicalSpace X] [CompactSpace X] {f : X → Y}
    (hf : Continuous f) (ho : IsOpenMap f) (x : X) {ι : Type v} (U : ι → Set X)
    (hc : ∀ i, IsClopen (U i)) (hx : ∀ i, x ∈ U i)
    (hsep : ∀ z, (∀ i, z ∈ U i) → f z = f x)
    {κ : Cardinal.{u}} (hpos : 1 ≤ κ)
    (hcard : Cardinal.lift.{u} #ι ≤ Cardinal.lift.{v} κ) :
    localWeightAt Y (f x) ≤ κ := by
  cases finite_or_infinite ι with
  | inl _ =>
    have he : f '' (⋂ i, U i) = {f x} := by
      refine eq_singleton_iff_unique_mem.mpr ⟨⟨x, mem_iInter.mpr hx, rfl⟩, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact hsep z (mem_iInter.mp hz)
    refine (localWeightAt_le_one_of_isOpen_singleton Y ?_).trans hpos
    rw [← he]
    exact ho _ (isOpen_iInter_of_finite fun i ↦ (hc i).isOpen)
  | inr _ =>
    let B : Finset ι → Set Y := fun s ↦ f '' (⋂ i ∈ s, U i)
    have hb : IsNeighborhoodBasisAt Y (f x) (range B) := by
      constructor
      · rintro _ ⟨s, rfl⟩
        exact ⟨ho _ (isOpen_biInter_finset fun i _ ↦ (hc i).isOpen),
          x, mem_iInter₂.mpr (fun i _ ↦ hx i), rfl⟩
      · intro V hv hy
        have hk : IsCompact (f ⁻¹' V)ᶜ := (hv.preimage hf).isClosed_compl.isCompact
        have ha : Disjoint (f ⁻¹' V)ᶜ (⋂ i, U i) := by
          refine Set.disjoint_left.mpr fun z hn hz ↦ hn ?_
          change f z ∈ V
          rwa [hsep z (mem_iInter.mp hz)]
        obtain ⟨s, hs⟩ := hk.elim_finite_subfamily_closed U (fun i ↦ (hc i).isClosed) ha
        refine ⟨B s, mem_range_self s, image_subset_iff.mpr (fun z hz ↦ ?_)⟩
        exact of_not_not (fun hn ↦ Set.disjoint_left.mp hs hn hz)
    refine (localWeightAt_le_familyCardinal_of_basis Y hb).trans ?_
    apply Cardinal.lift_le.{v}.mp
    refine (Cardinal.mk_range_le_lift (f := B)).trans ?_
    rwa [Cardinal.mk_finset_of_infinite]

end ProCGroups.LocalWeight
