/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.FrobeniusInvolutions

/-!
# Frobenius quotients of Frobenius complements

The Frattini argument replaces a characteristic Sylow subgroup in the
kernel by its normalizer. Thus the proof uses no nilpotency theorem for
Frobenius kernels.
-/

@[expose] public section

namespace ProCGroups.IsIsolatedSubgroup

open _root_.Subgroup

variable {G Q : Type*} [Group G] [Group Q] {H : Subgroup G} {L : Subgroup Q}

/-- A Frobenius group is nonabelian. -/
theorem not_isMulCommutative (h : IsIsolatedSubgroup H) : ¬ IsMulCommutative G := by
  intro hc
  obtain ⟨a, ha⟩ := ne_bot_iff_exists_ne_one.mp h.ne_bot
  exact h.ne_top (top_unique fun g _ ↦ h.mem_of_commute a.property
    (fun he ↦ ha (Subtype.ext he)) (mul_comm' g a.val))

/-- **Ribes–Zalesskii, Lemma 4.6.8.** If a finite Frobenius complement
surjects onto a Frobenius group then every Frobenius complement of
that image is cyclic. -/
theorem isCyclic_of_frobenius_quotient [Finite G] (h : IsIsolatedSubgroup H)
    (f : H →* Q) (hf : Function.Surjective f) (hl : IsIsolatedSubgroup L) : IsCyclic L := by
  have : Finite Q := Finite.of_surjective f hf
  have hk : hl.kernel ≠ ⊥ := by
    have hc := hl.kernel_isComplement
    intro he
    rw [he] at hc
    exact hl.ne_top (isComplement'_bot_left.mp hc)
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (mt card_eq_one.mp hk)
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p hl.kernel := default
  let S := P.toSubgroup.map hl.kernel.subtype
  have hs : S ≤ hl.kernel := Subgroup.map_subtype_le P.toSubgroup
  have hb : S ≠ ⊥ := (map_eq_bot_iff_of_injective _ hl.kernel.subtype_injective).not.mpr
    (P.ne_bot_of_dvd_card hd)
  have ht : normalizer (S : Set Q) ⊔ hl.kernel = ⊤ := P.normalizer_sup_eq_top
  have hpS : IsPGroup p S := P.isPGroup.map hl.kernel.subtype
  rcases h.pSubgroup_of_quotient f hf hpS with hc | ⟨rfl, B, hn, hc, hi⟩
  · exact hl.isCyclic_of_cyclic_normalized hs hb ht
  · have hu := hl.card_le_three_of_normalized_two_group hs hb hpS ht hi
    have : Nontrivial L := L.nontrivial_iff_ne_bot.mpr hl.ne_bot
    have hb' : 1 < Nat.card L := Finite.one_lt_card
    have : Fact (Nat.card L).Prime := ⟨by interval_cases (Nat.card L) <;> decide⟩
    exact isCyclic_of_prime_card rfl

end ProCGroups.IsIsolatedSubgroup
