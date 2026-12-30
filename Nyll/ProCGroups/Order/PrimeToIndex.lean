/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.IndexTower

/-!
# Separating the finite p-part of an index

When the p-exponent of the index of a subgroup is finite, it is attained
on an open overgroup. The remaining index in the tower is prime to p.
-/

@[expose] public section

namespace ProCGroups

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Every finite prime exponent of an index is attained by an open overgroup. -/
theorem exists_open_overgroup_index_eq (H : Subgroup G) (p : Nat.Primes)
    (h : supernaturalIndex H p ≠ ⊤) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ H ≤ U ∧
      supernaturalIndex U p = supernaturalIndex H p := by
  have : Nonempty {K : Subgroup G // IsOpen (K : Set G) ∧ H ≤ K} :=
    ⟨⟨⊤, isOpen_univ, le_top⟩⟩
  rw [supernaturalIndex_eq_iSup_open H, iSup_apply] at h ⊢
  obtain ⟨⟨U, ho, hle⟩, he⟩ := ENat.exists_eq_iSup_of_lt_top (lt_top_iff_ne_top.mpr h)
  exact ⟨U, ho, hle, by rw [supernaturalIndex_of_isOpen ho]; exact he⟩

/-- The subgroup has index prime to p inside a suitable open overgroup. -/
theorem exists_open_overgroup_primeToIndex [TotallyDisconnectedSpace G]
    (H : Subgroup G) {p : ℕ} (hp : p.Prime) (h : supernaturalIndex H ⟨p, hp⟩ ≠ ⊤) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ H ≤ U ∧
      p ∉ (supernaturalIndex (H.subgroupOf U)).primeSupport := by
  obtain ⟨U, ho, hle, he⟩ := exists_open_overgroup_index_eq H ⟨p, hp⟩ h
  refine ⟨U, ho, hle, ?_⟩
  rintro ⟨_, hp'⟩
  have ht := (ENat.add_lt_add_iff_left (he ▸ h : supernaturalIndex U ⟨p, hp⟩ ≠ ⊤)).mpr
    (pos_iff_ne_zero.mpr hp')
  rw [add_zero] at ht
  rw [supernaturalIndex_tower hle] at he
  exact ht.ne he

end ProCGroups
