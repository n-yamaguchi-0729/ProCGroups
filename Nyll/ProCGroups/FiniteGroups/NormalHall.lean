/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.HallComplements
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Normal Hall subgroups and central extensions

A normal Hall subgroup contains all subgroups with the same prime
restriction. This gives characteristicity, which permits lifting
normal Hall subgroups across central extensions of coprime order.
-/

@[expose] public section

namespace ProCGroups

open Subgroup FiniteGroupClass

variable {G : Type*} [Group G] {A K L : Subgroup G}

/-- The complement to a central direct factor is normal. -/
theorem normal_of_central_complement (ha : A ≤ center G) (h : A.IsComplement' L) :
    L.Normal := by
  constructor
  intro x hx g
  obtain ⟨⟨a, b⟩, rfl⟩ := h.2 g
  change a.val * b.val * x * (a.val * b.val)⁻¹ ∈ L
  have he := mem_center_iff.mp (ha a.property) b.val
  rw [← he, mul_assoc b.val a.val x, ← mem_center_iff.mp (ha a.property) x,
    ← mul_assoc b.val x a.val,
    mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
  exact L.mul_mem (L.mul_mem b.property hx) (L.inv_mem b.property)

variable [Finite G] {σ : Set ℕ}

/-- A normal Hall subgroup contains every subgroup whose order is
supported on its set of primes. -/
theorem IsFiniteHall.le_of_normal [K.Normal] (hk : IsFiniteHall σ K)
    (hl : IsSigmaNumber σ (Nat.card L)) : L ≤ K := by
  let f := QuotientGroup.mk' K
  have hh := hl.coprime_compl hk.2
  have he : L.map f = ⊥ :=
    card_eq_one.mp (Nat.eq_one_of_dvd_coprimes hh (L.card_map_dvd f)
      (L.map f).card_subgroup_dvd_card)
  exact ((L.map_eq_bot_iff).mp he).trans (QuotientGroup.ker_mk' K).le

/-- A normal Hall subgroup is characteristic. -/
theorem IsFiniteHall.characteristic [K.Normal] (hk : IsFiniteHall σ K) : K.Characteristic := by
  apply characteristic_iff_le_comap.mpr
  intro e
  exact map_le_iff_le_comap.mp (hk.le_of_normal (hk.map _ e.surjective).1)

/-- A normal Hall subgroup in a normal subgroup is normal in the ambient group. -/
theorem IsFiniteHall.normal_map_subtype [K.Normal] {C : Subgroup K} [C.Normal]
    (hc : IsFiniteHall σ C) : (C.map K.subtype).Normal := by
  have := hc.characteristic
  infer_instance

variable {H : Type*} [Group H] [Finite H] {f : G →* H} {B : Subgroup H}

/-- A Hall subgroup lifts by full preimage when the kernel has the same
prime support restriction. -/
theorem IsFiniteHall.comap (hb : IsFiniteHall σ B) (hf : Function.Surjective f)
    (hk : IsSigmaNumber σ (Nat.card f.ker)) : IsFiniteHall σ (B.comap f) := by
  have hle : f.ker ≤ B.comap f := fun x hx ↦
    show f x ∈ B from (show f x = 1 from hx).symm ▸ B.one_mem
  constructor
  · rw [← f.ker.relIndex_mul_card (B.comap f), relIndex_ker, inf_eq_left.mpr hle,
      map_comap_eq_self_of_surjective hf]
    exact hb.1.mul hk
  · rw [index_comap_of_surjective _ hf]
    exact hb.2

/-- A normal Hall subgroup lifts to a normal Hall subgroup across an
epimorphism with central kernel of complementary prime support. -/
theorem IsFiniteHall.exists_normal_lift [B.Normal] (hb : IsFiniteHall σ B)
    (hf : Function.Surjective f) (hk : IsSigmaNumber σᶜ (Nat.card f.ker))
    (hz : f.ker ≤ center G) :
    ∃ L : Subgroup G, L.Normal ∧ IsFiniteHall σ L ∧ L.map f = B := by
  let D := B.comap f
  let A := f.ker.subgroupOf D
  have hle : f.ker ≤ D := fun x hx ↦
    show f x ∈ B from (show f x = 1 from hx).symm ▸ B.one_mem
  have ha : IsFiniteHall σᶜ A := by
    constructor
    · rw [show Nat.card A = Nat.card f.ker from
        Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv]
      exact hk
    · change IsSigmaNumber σᶜᶜ (f.ker.relIndex (B.comap f))
      rw [compl_compl, relIndex_ker, map_comap_eq_self_of_surjective hf]
      exact hb.1
  obtain ⟨C, hc⟩ := ha.exists_complementary_hall
  have hac := ha.isComplement hc
  rw [compl_compl] at hc
  have hza : A ≤ center D := by
    intro a ha'
    exact mem_center_iff.mpr fun d ↦ Subtype.ext (mem_center_iff.mp (hz ha') d.val)
  have := normal_of_central_complement hza hac
  refine ⟨C.map D.subtype, hc.normal_map_subtype, ⟨?_, ?_⟩, ?_⟩
  · rw [card_map_of_injective D.subtype_injective]
    exact hc.1
  · rw [index_map_subtype, show D.index = B.index from index_comap_of_surjective _ hf]
    exact hc.2.mul hb.2
  · apply le_antisymm ((map_mono (map_subtype_le C)).trans (map_comap_le _ _))
    intro y hy
    obtain ⟨x, rfl⟩ := hf y
    obtain ⟨⟨a, b⟩, he⟩ := hac.2 (⟨x, hy⟩ : D)
    have he' : a.val.val * b.val.val = x := congrArg Subtype.val he
    refine ⟨b.val.val, ⟨b.val, b.property, rfl⟩, ?_⟩
    rw [← he', map_mul, show f a.val.val = 1 from a.property, one_mul]

end ProCGroups
