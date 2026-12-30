/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.IsolatedHall
public import Nyll.ProCGroups.Profinite.SylowConjugation
public import Nyll.ProCGroups.ProC.Subgroups.Closed

/-!
# Conjugacy of elements in an isolated Hall subgroup

If a conjugate of an isolated Hall subgroup meets a closed overgroup
nontrivially, the conjugator belongs to that overgroup. One nontrivial
Sylow subgroup of the intersection suffices.
-/

@[expose] public section

namespace ProCGroups

open _root_.Subgroup FiniteGroupClass ProC ProC.OpenNormalSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] {σ : Set ℕ}
  {H D L : Subgroup G} {g : G}

/-- The subspace topology of any subgroup of a pro-σ subgroup
of a profinite group is pro-σ. -/
theorem proSigma_of_le (hh : HasOpenNormalBasisInClass (sigmaGroup σ) H) (hd : D ≤ H) :
    HasOpenNormalBasisInClass (sigmaGroup σ) D := by
  apply (hasOpenNormalBasisInClass_subgroup_iff (sigmaGroup_formation σ)).mpr
  intro U
  have hu := ((hasOpenNormalBasisInClass_subgroup_iff (sigmaGroup_formation σ)).mp hh U).2
  exact ⟨inferInstance, hu.of_dvd (card_dvd_of_le (map_mono hd))⟩

variable [T2Space G]

/-- A nontrivial pro-σ subgroup of a closed overgroup has a nontrivial
intersection with some conjugate of its Hall subgroup in that overgroup. -/
theorem IsProfiniteHall.exists_conjugate_inter (hh : IsProfiniteHall σ H)
    (hl : IsClosed (L : Set G)) (hle : H ≤ L) (hd : IsClosed (D : Set G)) (hdle : D ≤ L)
    (hD : HasOpenNormalBasisInClass (sigmaGroup σ) D) (hne : D ≠ ⊥) :
    ∃ a ∈ L, ∃ x ∈ D, x ≠ 1 ∧ a * x * a⁻¹ ∈ H := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hh.isClosed.isCompact
  have : CompactSpace D := isCompact_iff_compactSpace.mp hd.isCompact
  have : Nontrivial D := D.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨p, hp, hpr, P, hP, hpne⟩ := exists_nontrivial_sylow hD
  have : Fact p.Prime := ⟨hpr⟩
  obtain ⟨S, hS⟩ := exists_profiniteSylow H p
  have hs : IsProfiniteSylow p (S.map H.subtype) :=
    hh.trans hS (Set.singleton_subset_iff.mpr hp)
  have : CompactSpace P := isCompact_iff_compactSpace.mp hP.isClosed.isCompact
  let f : P →ₜ* P.map D.subtype :=
    ⟨D.subtype.subgroupMap P, (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩
  have ht := HasOpenNormalBasisInClass.of_surjective (pGroup_formation p) hP.proP f
    (MonoidHom.subgroupMap_surjective _ _)
  obtain ⟨a, ha, hm⟩ := hs.exists_conjugate_le ht hl
    ((map_subtype_le _).trans hle) ((map_subtype_le _).trans hdle)
  obtain ⟨x, hx⟩ := ne_bot_iff_exists_ne_one.mp hpne
  exact ⟨a, ha, x.val.val, x.val.property, fun he ↦ hx (Subtype.ext (Subtype.ext he)),
    map_subtype_le _ (hm (mem_map_of_mem _ (mem_map_of_mem _ x.property)))⟩

/-- The overgroup test for conjugation into a closed intermediate subgroup. -/
theorem IsIsolatedSubgroup.mem_of_not_disjoint_map (h : IsIsolatedSubgroup H)
    (hh : IsProfiniteHall σ H) (hl : IsClosed (L : Set G)) (hle : H ≤ L)
    (hd : ¬Disjoint (H.map (MulAut.conj g).toMonoidHom) L) : g ∈ L := by
  let c : G →ₜ* G := ⟨(MulAut.conj g).toMonoidHom, IsTopologicalGroup.continuous_conj g⟩
  have hc := hh.map c (MulAut.conj g).surjective
  let D := H.map c.toMonoidHom ⊓ L
  obtain ⟨a, ha, _, ⟨⟨x, hx, rfl⟩, _⟩, hne, he⟩ := hh.exists_conjugate_inter
    hl hle (D := D) (hc.isClosed.inter hl) inf_le_right
    (proSigma_of_le hc.proSigma inf_le_left) (fun hb ↦ hd (disjoint_iff.mpr hb))
  have hx' : x ≠ 1 := fun h' ↦ hne (h'.symm ▸ map_one c.toMonoidHom)
  have hag : a * g ∈ H := h.conjugator hx hx' (by
    change a * (g * x * g⁻¹) * a⁻¹ ∈ H at he
    rw [mul_inv_rev]
    simpa only [mul_assoc] using he)
  exact (L.mul_mem_cancel_left ha).mp (hle hag)

end ProCGroups
