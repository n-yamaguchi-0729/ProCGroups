/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.Hall
public import Nyll.ProCGroups.FiniteGroups.SigmaMonotonicity

/-!
# Hall subgroups in towers and normal subgroups
-/

@[expose] public section

namespace ProCGroups

open _root_.Subgroup FiniteGroupClass

variable {G : Type*} [Group G] [Finite G] {H N : Subgroup G} {σ τ : Set ℕ}

/-- Relative index with respect to a finite normal subgroup divides
the ambient index. Here it is the second subgroup which is normal. -/
theorem relIndex_normal_dvd_index (H N : Subgroup G) [N.Normal] :
    H.relIndex N ∣ H.index := by
  apply Nat.dvd_of_mul_dvd_mul_right (show 0 < N.index from
    Nat.pos_of_ne_zero index_ne_zero_of_finite)
  rw [← index_inf, inf_comm, index_inf, mul_comm H.index]
  exact mul_dvd_mul (relIndex_dvd_index_of_normal N H) (dvd_refl _)

/-- A finite Hall subgroup intersects each normal subgroup in a Hall subgroup. -/
theorem IsFiniteHall.restrict_normal [N.Normal] (h : IsFiniteHall σ H) :
    IsFiniteHall σ (H.subgroupOf N) := by
  refine ⟨?_, h.2.of_dvd (relIndex_normal_dvd_index H N)⟩
  rw [← inf_subgroupOf_right, Nat.card_congr (subgroupOfEquivOfLe inf_le_right).toEquiv]
  exact h.1.of_dvd (card_dvd_of_le inf_le_left)

/-- Transitivity of the Hall condition for nested sets of primes. -/
theorem IsFiniteHall.trans (h : IsFiniteHall σ N) (hle : H ≤ N)
    (k : IsFiniteHall τ (H.subgroupOf N)) (hd : τ ⊆ σ) : IsFiniteHall τ H := by
  refine ⟨?_, ?_⟩
  · rw [← Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv]
    exact k.1
  · rw [← relIndex_mul_index hle]
    exact k.2.mul (h.2.mono (Set.compl_subset_compl.mpr hd))

/-- If one factor is a Hall subgroup and the other is normal,
taking their intersection commutes with surjective images. -/
theorem IsFiniteHall.map_inf_normal [hn : N.Normal] (h : IsFiniteHall σ H)
    {Q : Type*} [Group Q] [Finite Q] (f : G →* Q) (hf : Function.Surjective f) :
    (H ⊓ N).map f = H.map f ⊓ N.map f := by
  have := hn.map f hf
  have hs : IsFiniteHall σ (H.subgroupOf N) := h.restrict_normal
  have hm := hs.map (f.subgroupMap N) (MonoidHom.subgroupMap_surjective _ _)
  have ht : IsFiniteHall σ ((H.map f).subgroupOf (N.map f)) := (h.map f hf).restrict_normal
  have he : (H.subgroupOf N).map (f.subgroupMap N) = (H.map f).subgroupOf (N.map f) := by
    apply hm.eq_of_le ht.1
    rintro _ ⟨x, hx, rfl⟩
    exact mem_map_of_mem f hx
  have he' := congrArg (Subgroup.map (N.map f).subtype) he
  rw [map_map, subgroupOf_map_subtype] at he'
  change (H.subgroupOf N).map (f.comp N.subtype) = _ at he'
  rwa [← map_map, subgroupOf_map_subtype] at he'

end ProCGroups
