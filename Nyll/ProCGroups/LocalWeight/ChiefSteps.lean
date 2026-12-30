/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.LocalWeight.ClosedNormalDataAndTransfiniteSeries
public import Nyll.ProCGroups.ProC.Subgroups.Normal

/-!
# Finite chief steps inside a closed normal subgroup

For an open normal subgroup `U`, the intermediate subgroups between
`H ⊓ U` and `H` are recovered from their images in the finite group
`G / U`. A maximal proper ambient-normal subgroup in this interval
provides a chief step that strictly decreases the finite image.
-/

@[expose] public section

namespace ProCGroups.LocalWeight

open ProC Set

universe u

variable {G : Type u} [Group G]

/-- The lower subgroup is maximal among proper subgroups of the upper
one that are normal in the ambient group. -/
def IsChiefStep (H K : Subgroup G) : Prop :=
  K.Normal ∧ K < H ∧ ∀ L : Subgroup G, L.Normal → K ≤ L → L < H → L = K

/-- On the indicated interval the image under a homomorphism determines
the subgroup. -/
theorem eq_inf_comap_map_of_inf_ker_le {Q : Type*} [Group Q]
    (f : G →* Q) {H K : Subgroup G} (hle : K ≤ H) (hk : H ⊓ f.ker ≤ K) :
    K = H ⊓ (K.map f).comap f := by
  refine le_antisymm (le_inf hle (Subgroup.le_comap_map _ _)) ?_
  rintro x ⟨hx, hy⟩
  obtain ⟨y, hy, he⟩ := Subgroup.mem_map.mp hy
  have hmem : y⁻¹ * x ∈ K := by
    refine hk ⟨H.mul_mem (H.inv_mem (hle hy)) hx, ?_⟩
    change f (y⁻¹ * x) = 1
    rw [map_mul, map_inv, he, inv_mul_cancel]
  have := K.mul_mem hy hmem
  rwa [mul_inv_cancel_left] at this

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Finitely many subgroups lie between a subgroup and its intersection
with an open normal subgroup. -/
theorem finite_subgroups_over_inf_openNormal (H : Subgroup G) (U : OpenNormalSubgroup G) :
    (Icc (H ⊓ (U : Subgroup G)) H).Finite := by
  let q := QuotientGroup.mk' (U : Subgroup G)
  have hk : q.ker = (U : Subgroup G) := QuotientGroup.ker_mk' _
  have he (K : Subgroup G) (hK : K ∈ Icc (H ⊓ (U : Subgroup G)) H) :
      K = H ⊓ (K.map q).comap q :=
    eq_inf_comap_map_of_inf_ker_le q hK.2 (hk.symm ▸ hK.1)
  have : Finite (Subgroup (G ⧸ (U : Subgroup G))) :=
    Finite.of_injective SetLike.coe SetLike.coe_injective
  refine Set.Finite.of_finite_image (f := Subgroup.map q) (Set.toFinite _) ?_
  intro K hK L hL h
  exact (he K hK).trans ((congrArg (fun R ↦ H ⊓ R.comap q) h).trans (he L hL).symm)

/-- If a closed normal subgroup has nontrivial image in a finite quotient,
a chief step can be taken that strictly decreases that image. -/
theorem exists_chief_step (H : ClosedNormalSubgroupData G) (U : OpenNormalSubgroup G)
    (hne : ¬H.toSubgroup ≤ (U : Subgroup G)) :
    ∃ K : ClosedNormalSubgroupData G, H.toSubgroup ⊓ (U : Subgroup G) ≤ K.toSubgroup ∧
      IsChiefStep H.toSubgroup K.toSubgroup ∧
      K.toSubgroup.map (QuotientGroup.mk' (U : Subgroup G)) <
      H.toSubgroup.map (QuotientGroup.mk' (U : Subgroup G)) := by
  let S := {L : Subgroup G | L.Normal ∧ H.toSubgroup ⊓ (U : Subgroup G) ≤ L ∧ L < H.toSubgroup}
  have hs : S.Finite := (finite_subgroups_over_inf_openNormal H.toSubgroup U).subset
    (fun _ h ↦ ⟨h.2.1, h.2.2.le⟩)
  have hlt : H.toSubgroup ⊓ (U : Subgroup G) < H.toSubgroup :=
    lt_of_le_of_ne inf_le_left (fun he ↦ hne (he.ge.trans inf_le_right))
  obtain ⟨K, ⟨hn, hle, hk⟩, hmax⟩ :=
    hs.exists_maximal ⟨_, inferInstance, le_rfl, hlt⟩
  let q := QuotientGroup.mk' (U : Subgroup G)
  have hker : q.ker = (U : Subgroup G) := QuotientGroup.ker_mk' _
  have he := eq_inf_comap_map_of_inf_ker_le q hk.le (hker.symm ▸ hle)
  have hc : IsClosed (K : Set G) := by
    rw [he, Subgroup.coe_inf, Subgroup.coe_comap]
    exact H.isClosed.inter ((isClosed_discrete _).preimage QuotientGroup.continuous_mk)
  refine ⟨⟨⟨K, hc⟩, hn⟩, hle, ⟨hn, hk, fun L hL hkl hl ↦ ?_⟩, ?_⟩
  · exact le_antisymm (hmax ⟨hL, hle.trans hkl, hl⟩ hkl) hkl
  · refine lt_of_le_of_ne (Subgroup.map_mono hk.le) (fun h ↦ hk.not_ge ?_)
    rw [he, show K.map q = H.toSubgroup.map q from h]
    exact le_inf le_rfl (Subgroup.le_comap_map _ _)

end ProCGroups.LocalWeight
