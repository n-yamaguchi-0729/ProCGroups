/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.FrattiniSubgroups
public import Nyll.ProCGroups.Profinite.Conjugacy
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.FilteredFamilies

/-!
# Filtered intersections of pro-p groups

In each fixed finite quotient a filtered family of closed subgroups
attains its smallest image. Compactness identifies that image with the
image of the intersection. In the pro-p case this also determines the
image of its Frattini subgroup.
-/

@[expose] public section

namespace ProCGroups

open ProC ProC.OpenNormalSubgroup

variable {ι : Type*} [Nonempty ι] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {H : ι → Subgroup G}

/-- A filtered intersection of closed subgroups has the same image as
some member of the family in any prescribed finite quotient. -/
theorem exists_map_eq_map_iInf (hc : ∀ i, IsClosed (H i : Set G))
    (hd : Directed (· ≥ ·) H) (U : OpenNormalSubgroup G) :
    ∃ i, (H i).map (quotientProj U).toMonoidHom = (iInf H).map (quotientProj U).toMonoidHom := by
  let f := quotientProj U
  let A (i : ι) := (H i).map f.toMonoidHom
  have hfin : (Set.range A).Finite := Set.toFinite _
  obtain ⟨_, ⟨i, rfl⟩, hmin⟩ := hfin.exists_minimal (Set.range_nonempty A)
  have hle (j : ι) : A i ≤ A j := by
    obtain ⟨k, hik, hjk⟩ := hd i j
    exact (hmin (show A k ∈ Set.range A from ⟨k, rfl⟩) (Subgroup.map_mono hik)).trans
      (Subgroup.map_mono hjk)
  have hd' : Directed (· ⊇ ·) (fun i ↦ (H i : Set G)) := hd
  refine ⟨i, le_antisymm ?_ (Subgroup.map_mono (iInf_le H i))⟩
  change (A i : Set (G ⧸ (U : Subgroup G))) ⊆
    f '' (↑(iInf H) : Set G)
  rw [Subgroup.coe_iInf,
    continuous_surjective_image_iInter_eq_iInter_image f f.continuous
      (quotientProj_surjective U) (fun i ↦ (H i : Set G)) hc hd']
  exact Set.subset_iInter fun j ↦ hle j

/-- **Ribes–Zalesskii, Proposition 2.8.9.** In a pro-`p` group, taking
Frattini subgroups commutes with nonempty downward filtered intersections
of closed subgroups. Both sides are subgroups of the original group. -/
theorem Frattini.within_iInf [T2Space G] [TotallyDisconnectedSpace G] {p : ℕ} [Fact p.Prime]
    (hG : HasPGroupOpenNormalBasis p G)
    (hc : ∀ i, IsClosed (H i : Set G)) (hd : Directed (· ≥ ·) H) :
    within (iInf H) = ⨅ i, within (H i) := by
  have hclosed : IsClosed (↑(iInf H) : Set G) := by
    rw [Subgroup.coe_iInf]
    exact isClosed_iInter hc
  refine le_antisymm (le_iInf fun i ↦ within_mono hG hclosed (hc i) (iInf_le _ _)) ?_
  apply subgroup_le_of_quotient_images (isClosed_within hclosed)
  intro U
  obtain ⟨i, hi⟩ := exists_map_eq_map_iInf hc hd U
  refine (Subgroup.map_mono (iInf_le (fun i ↦ within (H i)) i)).trans ?_
  rw [map_within hG _ (hc i), map_within hG _ hclosed, hi]

end ProCGroups
