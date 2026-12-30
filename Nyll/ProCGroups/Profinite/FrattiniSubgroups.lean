/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.FrattiniHomomorphisms
public import Nyll.ProCGroups.ProC.Subgroups.Closed
public import Nyll.ProCGroups.FiniteGroups.PGroupFormation

/-!
# The profinite Frattini subgroup in an ambient group

The image of the profinite Frattini subgroup under the inclusion of
a closed subgroup need not be the image of its abstract Frattini subgroup.
Here we keep all intersections and maps in the ambient subgroup lattice.
-/

@[expose] public section

namespace ProCGroups.Frattini

open ClassFieldTower.ProP ProC FiniteGroupClass

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] {K L : Subgroup G}

/-- The profinite Frattini subgroup of `K`, viewed as a subgroup of `G`. -/
def within (K : Subgroup G) : Subgroup G :=
  (profiniteFrattini K).map K.subtype

/-- The profinite Frattini operator is decreasing on subgroups. -/
theorem within_le (K : Subgroup G) : within K ≤ K :=
  Subgroup.map_subtype_le _

/-- Test membership on an element of the subgroup itself. -/
theorem mem_within {x : K} : (x : G) ∈ within K ↔ x ∈ profiniteFrattini K := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact (Subtype.ext he : y = x) ▸ hy
  · exact fun hx ↦ ⟨x, hx, rfl⟩

variable [IsTopologicalGroup G] [CompactSpace G]

/-- The Frattini operator preserves closed subgroups. -/
theorem isClosed_within [T2Space G] (hc : IsClosed (K : Set G)) :
    IsClosed (within K : Set G) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc.isCompact
  exact (isClosed_profiniteFrattini.isCompact.image
    (continuous_subtypeVal : Continuous (Subtype.val : K → G))).isClosed

/-- Applied to the whole group the operator recovers the original subgroup. -/
theorem within_top [T2Space G] : within (⊤ : Subgroup G) = profiniteFrattini G := by
  have : CompactSpace (⊤ : Subgroup G) := isCompact_iff_compactSpace.mp isCompact_univ
  apply map_eq_of_ker_le (ContinuousMonoidHom.subtype (⊤ : Subgroup G))
    (fun g ↦ ⟨⟨g, Subgroup.mem_top _⟩, rfl⟩)
  intro a ha
  have he : a = 1 := Subtype.ext ha
  rw [he]
  exact Subgroup.one_mem _

/-- Under a continuous homomorphism, the image of the Frattini subgroup
of a closed subgroup lies in the Frattini subgroup of the image. -/
theorem map_within_le {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] (f : G →ₜ* H) (hc : IsClosed (K : Set G)) :
    (within K).map f.toMonoidHom ≤ within (K.map f.toMonoidHom) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc.isCompact
  have : CompactSpace (K.map f.toMonoidHom) :=
    isCompact_iff_compactSpace.mp (hc.isCompact.image f.continuous)
  let q : K →ₜ* K.map f.toMonoidHom :=
    ⟨f.toMonoidHom.subgroupMap K, (f.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  have h := Subgroup.map_mono (f := (K.map f.toMonoidHom).subtype)
    (map_le_of_surjective q (f.toMonoidHom.subgroupMap_surjective K))
  rw [Subgroup.map_map] at h
  rw [within, Subgroup.map_map]
  exact h

variable [T2Space G] [TotallyDisconnectedSpace G] {p : ℕ} [Fact p.Prime]

/-- In a pro-`p` group the Frattini operator on closed subgroups is monotone. -/
theorem within_mono (hG : HasPGroupOpenNormalBasis p G) (hc : IsClosed (K : Set G))
    (hd : IsClosed (L : Set G)) (h : K ≤ L) : within K ≤ within L := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc.isCompact
  have : CompactSpace L := isCompact_iff_compactSpace.mp hd.isCompact
  have hk := HasOpenNormalBasisInClass.of_isClosed_subgroup_of_fullFormation
    (pGroup_fullFormation p) hG K hc
  have hl := HasOpenNormalBasisInClass.of_isClosed_subgroup_of_fullFormation
    (pGroup_fullFormation p) hG L hd
  let i : K →ₜ* L := ⟨Subgroup.inclusion h, continuous_subtypeVal.subtype_mk _⟩
  have hi := Subgroup.map_mono (f := L.subtype) (map_le_of_pro_p hk hl i)
  rw [Subgroup.map_map] at hi
  exact hi

/-- For a closed subgroup of a pro-`p` group the Frattini operator
commutes with taking images. -/
theorem map_within {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [TotallyDisconnectedSpace H] (hG : HasPGroupOpenNormalBasis p G)
    (f : G →ₜ* H) (hc : IsClosed (K : Set G)) :
    (within K).map f.toMonoidHom = within (K.map f.toMonoidHom) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc.isCompact
  have : CompactSpace (K.map f.toMonoidHom) :=
    isCompact_iff_compactSpace.mp (hc.isCompact.image f.continuous)
  let q : K →ₜ* K.map f.toMonoidHom :=
    ⟨f.toMonoidHom.subgroupMap K, (f.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  have hq : Function.Surjective q := f.toMonoidHom.subgroupMap_surjective K
  have hk := HasOpenNormalBasisInClass.of_isClosed_subgroup_of_fullFormation
    (pGroup_fullFormation p) hG K hc
  have hl := HasOpenNormalBasisInClass.of_surjective (pGroup_formation p) hk q hq
  rw [within, within, ← map_eq_of_pro_p hk hl q hq, Subgroup.map_map, Subgroup.map_map]
  rfl

end ProCGroups.Frattini
