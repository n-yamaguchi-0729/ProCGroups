/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.SubgroupSelection

/-!
# Choosing a subgroup on a cofinal family of finite quotients

It suffices to have solutions arbitrarily far along the system. If
transition maps preserve solutions below a fixed open normal subgroup,
one closed subgroup realizes them on that whole tail.
-/

@[expose] public section

namespace ProCGroups

open ProC.OpenNormalSubgroup _root_.Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Successive quotient transition homomorphisms compose. -/
theorem ProC.OpenNormalSubgroup.transition_comp
    {V U W : OpenNormalSubgroup G} (h : V ≤ U) (k : U ≤ W) :
    (transition (U := U) (V := W) k).toMonoidHom.comp
        (transition (U := V) (V := U) h).toMonoidHom =
      (transition (U := V) (V := W) (h.trans k)).toMonoidHom := by
  apply MonoidHom.ext
  intro x
  obtain ⟨g, rfl⟩ := quotientProj_surjective V x
  rfl

/-- A version of closed subgroup selection that only requires stability
and availability on a cofinal family of finite quotients. -/
theorem exists_closed_subgroup_of_cofinal_images [IsTopologicalGroup G] [CompactSpace G]
    (P : ∀ U : OpenNormalSubgroup G, Subgroup (G ⧸ (U : Subgroup G)) → Prop)
    (U₀ : OpenNormalSubgroup G)
    (hne : ∀ W : OpenNormalSubgroup G, ∃ V ≤ W, ∃ H, P V H)
    (hmap : ∀ {V U : OpenNormalSubgroup G} (h : V ≤ U), U ≤ U₀ → ∀ {H}, P V H →
      P U (H.map (transition (U := V) (V := U) h).toMonoidHom)) :
    ∃ H : Subgroup G, IsClosed (H : Set G) ∧
      ∀ U ≤ U₀, P U (H.map (quotientProj U).toMonoidHom) := by
  let Q (U : OpenNormalSubgroup G) (H : Subgroup (G ⧸ (U : Subgroup G))) :=
    ∃ V : OpenNormalSubgroup G, ∃ h : V ≤ U, ∃ K, P V K ∧
      K.map (transition (U := V) (V := U) h).toMonoidHom = H
  have hQ (U) : ∃ H, Q U H := by
    obtain ⟨V, hv, K, hk⟩ := hne U
    exact ⟨_, V, hv, K, hk, rfl⟩
  have hm {U W : OpenNormalSubgroup G} (k : U ≤ W) {H} (hh : Q U H) :
      Q W (H.map (transition (U := U) (V := W) k).toMonoidHom) := by
    obtain ⟨V, h, K, hk, rfl⟩ := hh
    exact ⟨V, h.trans k, K, hk, by rw [Subgroup.map_map, transition_comp h k]⟩
  obtain ⟨H, hc, hh⟩ := exists_closed_subgroup_of_finite_images Q hQ hm
  refine ⟨H, hc, fun U hu ↦ ?_⟩
  obtain ⟨V, hv, K, hk, he⟩ := hh U
  rw [← he]
  exact hmap hv hu hk

end ProCGroups
