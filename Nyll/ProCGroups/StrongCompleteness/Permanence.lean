/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.StrongCompleteness.AutomaticContinuity

/-!
# Permanence of strong completeness

Strong completeness can be tested on an open subgroup. It passes to
quotients and is stable under extensions (Ribes–Zalesskii, Exercise
4.2.14). For the extension step, localize to an open subgroup where
intersection with the kernel is already controlled.
-/

@[expose] public section

namespace ProCGroups.IsStronglyComplete

open ProC

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {A : Type v} [Group A] [TopologicalSpace A]

omit [CompactSpace G] in
/-- A strongly complete open subgroup suffices. -/
theorem of_openSubgroup {U : Subgroup G} (hu : IsOpen (U : Set G))
    (h : IsStronglyComplete U) : IsStronglyComplete G := by
  intro H _
  exact Subgroup.isOpen_mono (show (H.subgroupOf U).map U.subtype ≤ H by
    rw [Subgroup.subgroupOf_map_subtype]
    exact inf_le_left) (hu.isOpenMap_subtypeVal _ (h (H.subgroupOf U)))

/-- Strong completeness is inherited by open subgroups. -/
theorem openSubgroup (h : IsStronglyComplete G) {U : Subgroup G} (hu : IsOpen (U : Set G)) :
    IsStronglyComplete U := by
  intro V _
  have := U.quotient_finite_of_isOpen hu
  have : (V.map U.subtype).FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, Subgroup.index_map_subtype]
    exact mul_ne_zero V.index_ne_zero Subgroup.index_ne_zero_of_finite
  have he : (V.map U.subtype).comap U.subtype = V := by
    rw [Subgroup.comap_map_eq, (MonoidHom.ker_eq_bot_iff _).mpr U.subtype_injective, sup_bot_eq]
  exact he ▸ (show IsOpen ((V.map U.subtype).comap U.subtype : Set U) from
    (h (V.map U.subtype)).preimage continuous_subtypeVal)

omit [IsTopologicalGroup G] in
/-- Strong completeness descends under continuous surjections from
compact to Hausdorff groups. -/
theorem of_surjective_continuous [T2Space A] (h : IsStronglyComplete G)
    (f : G →ₜ* A) (hf : Function.Surjective f) : IsStronglyComplete A := by
  intro H _
  have hq := f.continuous.isClosedMap.isQuotientMap f.continuous hf
  exact hq.isOpen_preimage.mp (h (H.comap f.toMonoidHom))

/-- An extension with strongly complete kernel and quotient is
strongly complete. -/
theorem of_extension [TotallyDisconnectedSpace G] (f : G →ₜ* A)
    (hf : Function.Surjective f) (hk : IsStronglyComplete f.toMonoidHom.ker)
    (ha : IsStronglyComplete A) : IsStronglyComplete G := by
  intro H _
  let K := f.toMonoidHom.ker
  obtain ⟨W, hw, he⟩ := isOpen_induced_iff.mp (hk (H.subgroupOf K))
  have hw1 : (1 : G) ∈ W := show (1 : K) ∈ K.subtype ⁻¹' W from
    he.symm ▸ (H.subgroupOf K).one_mem
  obtain ⟨V, hv⟩ := exists_openNormalSubgroup_sub_open_nhds_of_one hw hw1
  let U : Subgroup G := V
  have ho : IsOpen (U : Set G) := openNormalSubgroup_isOpen V
  have := U.quotient_finite_of_isOpen ho
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let M := (H ⊓ U).map f.toMonoidHom
  have : M.FiniteIndex := Subgroup.FiniteIndex.map_of_surjective _ hf
  apply Subgroup.isOpen_mono _ (show IsOpen (↑(U ⊓ M.comap f.toMonoidHom) : Set G) from
    ho.inter ((ha M).preimage f.continuous))
  rintro g ⟨hg, x, hx, heq⟩
  have hem : x⁻¹ * g ∈ K := by
    change f.toMonoidHom _ = 1
    rw [map_mul, map_inv, heq, inv_mul_cancel]
  have hin : (⟨x⁻¹ * g, hem⟩ : K) ∈ H.subgroupOf K := by
    rw [← SetLike.mem_coe, ← he]
    exact hv (U.mul_mem (U.inv_mem hx.2) hg)
  simpa only [mul_inv_cancel_left] using H.mul_mem hx.1 (show x⁻¹ * g ∈ H from hin)

end ProCGroups.IsStronglyComplete
