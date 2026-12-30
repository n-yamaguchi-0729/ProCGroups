/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.CofinalSubgroupSelection
public import Nyll.ProCGroups.Profinite.FiniteFrobeniusImages

/-!
# Stabilization of Frobenius complements in finite quotients

Pass to a quotient below which no Frobenius complement can surject
onto the chosen stage. Every finer transition then maps Frobenius
complements to Frobenius complements.
-/

@[expose] public section

namespace ProCGroups

open ProC.OpenNormalSubgroup _root_.Subgroup

/-- Every finite quotient of a profinite group is dominated by a finite
Frobenius quotient. -/
def HasCofinalFrobeniusQuotients (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ W : OpenNormalSubgroup G, ∃ V ≤ W, ∃ H : Subgroup (G ⧸ (V : Subgroup G)),
    IsIsolatedSubgroup H

namespace HasCofinalFrobeniusQuotients

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- Below a fixed finite stage, complements never surject onto that stage. -/
theorem exists_stage (h : HasCofinalFrobeniusQuotients G) :
    ∃ U : OpenNormalSubgroup G, ∀ (V : OpenNormalSubgroup G) (hvu : V ≤ U)
      (H : Subgroup (G ⧸ (V : Subgroup G))), IsIsolatedSubgroup H →
        H.map (transition (U := V) (V := U) hvu).toMonoidHom ≠ ⊤ := by
  obtain ⟨W, _, L, hl⟩ := h ⊤
  by_cases he : ∃ U : OpenNormalSubgroup G, ∃ huw : U ≤ W,
      ∃ K : Subgroup (G ⧸ (U : Subgroup G)), IsIsolatedSubgroup K ∧
        K.map (transition (U := U) (V := W) huw).toMonoidHom = ⊤
  · obtain ⟨U, huw, K, hk, he⟩ := he
    exact ⟨U, fun _ _ _ hi ↦ hi.not_surjective_twice hk hl _ _ he⟩
  · exact ⟨W, fun V hv H hi ht ↦ he ⟨V, hv, H, hi, ht⟩⟩

/-- A compatible closed complement can be chosen simultaneously for
every sufficiently fine finite quotient. -/
theorem exists_isolated_images (h : HasCofinalFrobeniusQuotients G) :
    ∃ (H : Subgroup G) (U₀ : OpenNormalSubgroup G), IsClosed (H : Set G) ∧
      ∀ U ≤ U₀, IsIsolatedSubgroup (H.map (quotientProj U).toMonoidHom) := by
  obtain ⟨U₀, h₀⟩ := h.exists_stage
  let P (U : OpenNormalSubgroup G) (H : Subgroup (G ⧸ (U : Subgroup G))) :=
    IsIsolatedSubgroup H
  have hm {V U : OpenNormalSubgroup G} (hv : V ≤ U) (hu : U ≤ U₀)
      {H : Subgroup (G ⧸ (V : Subgroup G))} (hi : P V H) :
      P U (H.map (transition (U := V) (V := U) hv).toMonoidHom) := by
    change IsIsolatedSubgroup H at hi
    apply hi.map_of_ne_top hi.isFiniteHall.profinite _ (transition_surjective hv)
    intro he
    apply h₀ V (hv.trans hu) H hi
    rw [← transition_comp hv hu, ← H.map_map, he,
      map_top_of_surjective _ (transition_surjective hu)]
  obtain ⟨H, hc, hi⟩ := exists_closed_subgroup_of_cofinal_images P U₀ h hm
  exact ⟨H, U₀, hc, hi⟩

end HasCofinalFrobeniusQuotients

end ProCGroups
