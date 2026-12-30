/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.HallSubgroups
public import Nyll.ProCGroups.Profinite.Sylow

/-!
# Conjugating pro-p subgroups into a given Sylow subgroup

The conjugator can be chosen in any prescribed closed intermediate
subgroup, or in the kernel of a homomorphism when the projected
inclusion holds.
-/

@[expose] public section

namespace ProCGroups

open _root_.Subgroup FiniteGroupClass ProC ProC.OpenNormalSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {S T L : Subgroup G} {p : ℕ} [Fact p.Prime]

omit [T2Space G] in
/-- A subgroup of a pro-p subgroup is pro-p with its subspace topology. -/
theorem proP_of_le {D : Subgroup G} (hd : HasOpenNormalBasisInClass (pGroup p) D)
    (ht : T ≤ D) : HasOpenNormalBasisInClass (pGroup p) T := by
  apply (hasOpenNormalBasisInClass_subgroup_iff (pGroup_formation p)).mpr
  intro U
  have he := ((hasOpenNormalBasisInClass_subgroup_iff (pGroup_formation p)).mp hd U).2
  exact ⟨inferInstance, he.of_injective (inclusion (map_mono ht))
    (inclusion_injective _)⟩

/-- Sylow conjugacy inside a closed intermediate subgroup. -/
theorem IsProfiniteSylow.exists_conjugate_le (hs : IsProfiniteSylow p S)
    (ht : HasOpenNormalBasisInClass (pGroup p) T) (hl : IsClosed (L : Set G))
    (hsl : S ≤ L) (htl : T ≤ L) :
    ∃ g ∈ L, T.map (MulAut.conj g).toMonoidHom ≤ S := by
  have : CompactSpace L := isCompact_iff_compactSpace.mp hl.isCompact
  have h : HasOpenNormalBasisInClass (pGroup p) (T.subgroupOf L) := by
    apply (hasOpenNormalBasisInClass_subgroup_iff (pGroup_formation p)).mpr
    intro V
    obtain ⟨U, f, -, he⟩ := exists_ambient_quotient_factor hl V
    rw [← he, ← map_map, map_subgroupOf_subgroupMap _ htl]
    have hu := ((hasOpenNormalBasisInClass_subgroup_iff (pGroup_formation p)).mp ht U).2
    exact ⟨inferInstance, (hu.of_equiv (subgroupOfEquivOfLe (map_mono htl)).symm).map f⟩
  obtain ⟨P, hp, hP⟩ := exists_profiniteSylow_ge h
  obtain ⟨g, hg⟩ := hP.conjugate (hs.subgroupOf hl hsl)
  have hle := map_mono (f := L.subtype)
    ((map_mono (f := (MulAut.conj g).toMonoidHom) hp).trans hg.le)
  rw [map_conjugate, map_subgroupOf_eq_of_le htl, map_subgroupOf_eq_of_le hsl] at hle
  exact ⟨g.val, g.property, hle⟩

/-- Lift an inclusion in the image by conjugating the pro-p subgroup
by an element of the kernel. The map need not be surjective. -/
theorem IsProfiniteSylow.exists_conjugate_le_of_map_le {Q : Type*} [Group Q]
    [TopologicalSpace Q] [T2Space Q] (hs : IsProfiniteSylow p S)
    (ht : HasOpenNormalBasisInClass (pGroup p) T) (f : G →ₜ* Q)
    (hle : T.map f.toMonoidHom ≤ S.map f.toMonoidHom) :
    ∃ k : G, f k = 1 ∧ T.map (MulAut.conj k).toMonoidHom ≤ S := by
  have hc : IsClosed (S.map f.toMonoidHom : Set Q) :=
    (hs.isClosed.isCompact.image f.continuous).isClosed
  obtain ⟨g, hg, hgs⟩ := hs.exists_conjugate_le ht
    (L := (S.map f.toMonoidHom).comap f.toMonoidHom) (hc.preimage f.continuous)
    (map_le_iff_le_comap.mp le_rfl) (map_le_iff_le_comap.mp hle)
  obtain ⟨s, hs', he⟩ := (show f g ∈ S.map f.toMonoidHom from hg)
  refine ⟨s⁻¹ * g, ?_, ?_⟩
  · change f s = f g at he
    rw [map_mul, map_inv, he, inv_mul_cancel]
  · rw [← map_conjugate_mul]
    exact (map_mono hgs).trans
      (mem_normalizer_iff_map_conj_eq.mp (le_normalizer (S.inv_mem hs'))).le

end ProCGroups
