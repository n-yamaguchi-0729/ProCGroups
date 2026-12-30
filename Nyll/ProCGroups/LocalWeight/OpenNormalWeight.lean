/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.LocalWeight.CosetWeight

/-!
# Open normal tests for relative local weight

A family of ambient open normal subgroups bounds the local weight of
a subquotient whenever its intersection in the numerator lies in the
denominator. Conversely one can choose such a family of size bounded
by local weight.
-/

@[expose] public section

namespace ProCGroups.LocalWeight

open ProC Set
open scoped Cardinal

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type v} {κ : Cardinal.{u}}

/-- A separating family of open normal subgroups bounds local weight. -/
theorem localWeight_le_of_separating_openNormal [CompactSpace G]
    (U : ι → OpenNormalSubgroup G)
    (hsep : ∀ x : G, (∀ i, x ∈ U i) → x = 1) (hpos : 1 ≤ κ)
    (hcard : Cardinal.lift.{u} #ι ≤ Cardinal.lift.{v} κ) :
    localWeight G ≤ κ :=
  localWeightAt_le_of_separating_clopens continuous_id IsOpenMap.id (1 : G)
    (fun i ↦ ((U i : Subgroup G) : Set G))
    (fun i ↦ ⟨openNormalSubgroup_isClosed (U i), openNormalSubgroup_isOpen (U i)⟩)
    (fun i ↦ (U i).one_mem) hsep hpos hcard

/-- To bound the local weight of a quotient, it suffices to cut out a
subgroup contained in the kernel. -/
theorem quotientLocalWeight_le_of_separating_openNormal [CompactSpace G]
    (K : Subgroup G) [K.Normal] (U : ι → OpenNormalSubgroup G)
    (hsep : ∀ x : G, (∀ i, x ∈ U i) → x ∈ K) (hpos : 1 ≤ κ)
    (hcard : Cardinal.lift.{u} #ι ≤ Cardinal.lift.{v} κ) :
    quotientLocalWeight G K ≤ κ := by
  refine localWeightAt_le_of_separating_clopens
    (f := QuotientGroup.mk (s := K)) QuotientGroup.continuous_mk
    QuotientGroup.isOpenMap_coe (1 : G) (fun i ↦ ((U i : Subgroup G) : Set G))
    (fun i ↦ ⟨openNormalSubgroup_isClosed (U i), openNormalSubgroup_isOpen (U i)⟩)
    (fun i ↦ (U i).one_mem) ?_ hpos hcard
  intro x hx
  rw [QuotientGroup.mk_one, QuotientGroup.eq_one_iff]
  exact hsep x hx

/-- The separating family for a subquotient may be chosen in the ambient
group. This avoids changing the indexing universe for ordinal chains. -/
theorem relativeWeight_le_of_separating_openNormal (H K : Subgroup G)
    [CompactSpace H] [K.Normal] (U : ι → OpenNormalSubgroup G)
    (hsep : ∀ x : G, x ∈ H → (∀ i, x ∈ U i) → x ∈ K) (hpos : 1 ≤ κ)
    (hcard : Cardinal.lift.{u} #ι ≤ Cardinal.lift.{v} κ) :
    quotientLocalWeight H (K.subgroupOf H) ≤ κ :=
  quotientLocalWeight_le_of_separating_openNormal (K.subgroupOf H)
    (fun i ↦ OpenNormalSubgroup.comap H.subtype continuous_subtypeVal (U i))
    (fun x hx ↦ hsep x.val x.property hx) hpos hcard

/-- A basis of a subquotient gives ambient open normal tests. Membership
in all tests for an element of the numerator implies membership in the
denominator. -/
theorem exists_separating_openNormal [CompactSpace G] [TotallyDisconnectedSpace G]
    (H K : Subgroup G) [K.Normal] (hc : IsClosed (K : Set G)) :
    ∃ (ι : Type u) (U : ι → OpenNormalSubgroup G), Nonempty ι ∧
      (∀ x : G, x ∈ H → (∀ i, x ∈ U i) → x ∈ K) ∧
      #ι ≤ quotientLocalWeight H (K.subgroupOf H) := by
  let L := K.subgroupOf H
  have : IsClosed (L : Set H) := hc.preimage continuous_subtypeVal
  let q := QuotientGroup.mk' L
  obtain ⟨B, hb, hcard⟩ := exists_neighborhoodBasisAt_cardinal_le_of_localWeightAt_le
    (x := q 1) le_rfl
  have h (V : B) : ∃ U : OpenNormalSubgroup G, ∀ x : H, x.val ∈ U → q x ∈ V.val := by
    obtain ⟨ho, hv⟩ := hb.1 _ V.property
    have hopen : IsOpen (q ⁻¹' V.val) := ho.preimage QuotientGroup.continuous_mk
    obtain ⟨O, hO, he⟩ := isOpen_induced_iff.mp hopen
    have hm : (1 : H) ∈ ((↑) : H → G) ⁻¹' O := he.symm ▸ (show (1 : H) ∈ q ⁻¹' V.val from hv)
    obtain ⟨U, hu⟩ := exists_openNormalSubgroup_sub_open_nhds_of_one hO hm
    refine ⟨U, fun x hx ↦ ?_⟩
    exact (show x ∈ q ⁻¹' V.val from he ▸ (show x ∈ ((↑) : H → G) ⁻¹' O from hu hx))
  choose U hu using h
  obtain ⟨W, hw, _⟩ := hb.2 univ isOpen_univ (mem_univ _)
  refine ⟨B, U, ⟨⟨W, hw⟩⟩, ?_, hcard⟩
  intro x hx hxU
  let y : H := ⟨x, hx⟩
  suffices he : q y = q 1 by
    rw [map_one] at he
    exact (QuotientGroup.eq_one_iff (N := L) y).mp he
  by_contra hn
  obtain ⟨V, hv, hs⟩ := hb.2 {q y}ᶜ isClosed_singleton.isOpen_compl (Ne.symm hn)
  exact hs (hu ⟨V, hv⟩ y (hxU ⟨V, hv⟩)) rfl

end ProCGroups.LocalWeight
