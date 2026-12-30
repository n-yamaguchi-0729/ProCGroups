/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.CompositionClasses

/-!
# Simple quotients of finite groups

A maximal proper normal subgroup yields a simple quotient. In particular,
a nontrivial member of a Δ-class has a simple quotient belonging to Δ.
-/

@[expose] public section

namespace ProCGroups.FiniteGroupClass

universe u

variable {G : Type u} [Group G]

/-- The quotient by a maximal proper normal subgroup is simple. -/
theorem isSimpleGroup_quotient_of_maximal_normal (N : Subgroup G) [N.Normal]
    (hN : N ≠ ⊤) (hmax : ∀ K : Subgroup G, K.Normal → K ≠ ⊤ → N ≤ K → K ≤ N) :
    IsSimpleGroup (G ⧸ N) := by
  have := QuotientGroup.nontrivial_iff.mpr hN
  constructor
  intro H hH
  by_cases ht : H = ⊤
  · exact Or.inr ht
  left
  let q := QuotientGroup.mk' N
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
  have hle : N ≤ H.comap q := by
    have h := Subgroup.ker_le_comap (QuotientGroup.mk' N) H
    rwa [QuotientGroup.ker_mk'] at h
  have hmap := Subgroup.map_comap_eq_self_of_surjective hq H
  have hp : H.comap q ≠ ⊤ := by
    intro he
    rw [he, Subgroup.map_top, q.range_eq_top_of_surjective hq] at hmap
    exact ht hmap.symm
  have he : H.comap q = N := le_antisymm (hmax _ (Subgroup.normal_comap q) hp hle) hle
  rw [he] at hmap
  exact hmap.symm.trans (QuotientGroup.map_mk'_self N)

/-- Every nontrivial finite group has a simple quotient. -/
theorem exists_simple_quotient (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    ∃ (N : Subgroup G) (_ : N.Normal), N ≠ ⊤ ∧ IsSimpleGroup (G ⧸ N) := by
  have : Finite (Subgroup G) := Finite.of_injective (fun K : Subgroup G ↦ (K : Set G))
    SetLike.coe_injective
  let P := {N : Subgroup G | N.Normal ∧ N ≠ ⊤}
  obtain ⟨N, ⟨hn, ht⟩, hm⟩ := P.toFinite.exists_maximal ⟨⊥, inferInstance, bot_ne_top⟩
  exact ⟨N, hn, ht, isSimpleGroup_quotient_of_maximal_normal N ht
    (fun K hK hk h ↦ hm (show K ∈ P from ⟨hK, hk⟩) h)⟩

/-- The quotient can be chosen in the original class of allowed factors. -/
theorem exists_simple_quotient_mem {Δ : FiniteGroupClass.{u}} [Nontrivial G]
    (hG : compositionClass Δ G) :
    ∃ (N : Subgroup G) (_ : N.Normal), IsSimpleGroup (G ⧸ N) ∧ Δ (G ⧸ N) := by
  have := hG.1
  obtain ⟨N, hn, _, hs⟩ := exists_simple_quotient G
  exact ⟨N, hn, hs, hG.2 _ (HasSubnormalFactor.of_surjective (QuotientGroup.mk'_surjective N))⟩

end ProCGroups.FiniteGroupClass
