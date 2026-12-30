/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.BurnsideSolvability
public import Nyll.ProCGroups.FiniteGroups.PrimeComplementInheritance
public import Nyll.ProCGroups.FiniteGroups.CharacteristicPrimeSubgroup

/-!
# Hall's solvability criterion for finite groups

A smaller complement is solvable by induction. Its characteristic
prime-power subgroup is contained in the core of a third complement.
If there is no third prime we use Burnside's two-prime theorem.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open _root_.Subgroup FiniteGroupClass

universe u

variable {G : Type u} [Group G] [Finite G] {p : ℕ} {H : Subgroup G}

private theorem proper_of_prime_complement (hp : p.Prime) (hd : p ∣ Nat.card G)
    (hH : IsFiniteHall {p}ᶜ H) : H ≠ ⊤ := by
  intro he
  apply hH.1 p hp (fun h ↦ h rfl)
  rwa [he, card_top]

private theorem solvable_or_normal_of_prime_complement (hp : p.Prime)
    (hH : IsFiniteHall {p}ᶜ H) [Group.IsSolvable H]
    (hall : ∀ q : ℕ, q.Prime → ∃ L : Subgroup G, IsFiniteHall {q}ᶜ L) :
    Group.IsSolvable G ∨ ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
  by_cases hb : H = ⊥
  · left
    have hi := hH.2
    rw [hb, index_bot, compl_compl] at hi
    exact solvable_of_two_primes hp hp (by rw [Set.pair_eq_singleton]; exact hi)
  have : Nontrivial H := H.nontrivial_iff_ne_bot.mpr hb
  obtain ⟨r, A, hr, ha, _, _, hA⟩ := exists_characteristic_abelian_pGroup H
  by_cases hs : IsSigmaNumber {p, r} (Nat.card G)
  · exact Or.inl (solvable_of_two_primes hp hr hs)
  unfold IsSigmaNumber at hs
  push Not at hs
  obtain ⟨q, hq, hne, hd⟩ := hs
  obtain ⟨K, hk⟩ := hall q hq
  have hpq : p ≠ q := fun he ↦ hne (Set.mem_insert_iff.mpr (Or.inl he.symm))
  have hrq : r ≠ q := fun he ↦ hne (Set.mem_insert_iff.mpr (Or.inr he.symm))
  have hl := hH.le_normalCore_of_prime_complement hk hpq hr hA hrq
  refine Or.inr ⟨K.normalCore, inferInstance, ?_,
    fun he ↦ proper_of_prime_complement hq hd hk (top_unique (he ▸ K.normalCore_le))⟩
  intro he
  refine ha (bot_unique fun x hx ↦ ?_)
  have hm : x.val ∈ K.normalCore := hl hx
  exact Subtype.ext (show x.val ∈ (⊥ : Subgroup G) from he ▸ hm)

/-- **P. Hall's solvability criterion.** Existence of a p-complement for
each prime suffices for solvability. -/
theorem solvable_of_prime_complements
    (hall : ∀ p : ℕ, p.Prime → ∃ H : Subgroup G, IsFiniteHall {p}ᶜ H) :
    Group.IsSolvable G := by
  generalize he : Nat.card G = n
  induction n using Nat.strongRecOn generalizing G with
  | ind n ih =>
    cases subsingleton_or_nontrivial G with
    | inl h => exact Group.isSolvable_of_comm fun _ _ ↦ Subsingleton.elim _ _
    | inr h =>
      have hlt {L : Subgroup G} (hl : L ≠ ⊤) : Nat.card L < n :=
        (card_lt_of_lt (lt_top_iff_ne_top.mpr hl)).trans_eq (card_top.trans he)
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := G)).ne'
      obtain ⟨H, hH⟩ := hall p hp
      have : Group.IsSolvable H := ih _ (hlt (proper_of_prime_complement hp hd hH))
        (hH.exists_prime_complements hall) rfl
      rcases solvable_or_normal_of_prime_complement hp hH hall with hs | ⟨N, hn, hb, ht⟩
      · exact hs
      have hq : Nat.card (G ⧸ N) < n := by
        rw [← he, ← N.index_eq_card, ← N.index_mul_card]
        exact lt_mul_of_one_lt_right index_pos (N.one_lt_card_iff_ne_bot.mpr hb)
      apply (Group.isSolvable_iff_subgroup_quotient N).mpr
      refine ⟨ih _ (hlt ht) ?_ rfl, ih _ hq ?_ rfl⟩
      · intro q hq'
        obtain ⟨K, hk⟩ := hall q hq'
        exact ⟨_, hk.restrict_normal⟩
      · intro q hq'
        obtain ⟨K, hk⟩ := hall q hq'
        exact ⟨_, hk.map _ (QuotientGroup.mk'_surjective N)⟩

end ProCGroups.FiniteGroups
