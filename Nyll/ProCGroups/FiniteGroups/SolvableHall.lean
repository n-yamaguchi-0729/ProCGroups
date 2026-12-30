/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.CharacteristicPrimeSubgroup
public import Nyll.ProCGroups.FiniteGroups.ConjugateImages
public import Nyll.ProCGroups.FiniteGroups.SolvableComplements

/-!
# P. Hall's theorem for finite solvable groups

Induct on the group order after factoring out a characteristic
prime-power subgroup. Inside the preimage of the smaller Hall subgroup
we either have a σ-group or split off a normal Hall subgroup. The fixed
point theorem for solvable subgroups gives containment up to conjugacy.
-/

@[expose] public section

namespace ProCGroups

open FiniteGroupClass FiniteGroups Subgroup

universe u

private theorem exists_hall_over_pGroup {σ : Set ℕ}
    {G : Type u} [Group G] [Finite G] [Group.IsSolvable G]
    {p : ℕ} [Fact p.Prime] {A : Subgroup G} [A.Normal] (hp : IsPGroup p A)
    (hi : IsSigmaNumber σ A.index) :
    ∃ C : Subgroup G, IsFiniteHall σ C ∧ ∀ H : Subgroup G,
      IsSigmaNumber σ (Nat.card H) → ∃ g : G, H ≤ C.map (MulAut.conj g).toMonoidHom := by
  obtain ⟨n, hn⟩ := hp.exists_card_eq
  by_cases he : p ∈ σ
  · refine ⟨⊤, ⟨?_, ?_⟩, fun H _ ↦ ⟨1, by rw [map_conjugate_one]; exact le_top⟩⟩
    · rw [card_top, ← A.card_mul_index, hn]
      exact (IsSigmaNumber.prime_pow_of_mem he Fact.out).mul hi
    · rw [index_top]
      exact fun q hq _ hd ↦ hq.ne_one (Nat.dvd_one.mp hd)
  · have ha : IsSigmaNumber σᶜ (Nat.card A) := by
      rw [hn]
      exact IsSigmaNumber.prime_pow_of_mem he Fact.out
    obtain ⟨C, hc⟩ := exists_right_complement'_of_coprime (N := A) (hi.coprime_compl ha).symm
    refine ⟨C, ?_, fun H hH ↦ ?_⟩
    · unfold IsFiniteHall
      rw [← hc.symm.index_eq_card, hc.index_eq_card]
      exact ⟨hi, ha⟩
    · obtain ⟨a, h⟩ := exists_le_conjugate_complement (H := H) hc (hH.coprime_compl ha)
      exact ⟨a, h⟩

private theorem exists_hall_containing_conjugates (σ : Set ℕ) (n : ℕ)
    (G : Type u) [Group G] [Finite G] [Group.IsSolvable G] (hG : Nat.card G = n) :
    ∃ C : Subgroup G, IsFiniteHall σ C ∧ ∀ H : Subgroup G,
      IsSigmaNumber σ (Nat.card H) → ∃ g : G, H ≤ C.map (MulAut.conj g).toMonoidHom := by
  induction n using Nat.strongRecOn generalizing G with
  | ind n ih =>
    cases subsingleton_or_nontrivial G with
    | inl hs =>
      refine ⟨⊤, ⟨?_, ?_⟩, fun _ _ ↦ ⟨1, by rw [map_conjugate_one]; exact le_top⟩⟩
      · rw [card_top, Nat.card_eq_one_iff_unique.mpr ⟨hs, inferInstance⟩]
        exact fun q hq _ hd ↦ hq.ne_one (Nat.dvd_one.mp hd)
      · rw [index_top]
        exact fun q hq _ hd ↦ hq.ne_one (Nat.dvd_one.mp hd)
    | inr hn =>
      obtain ⟨p, A, hp, ha, hc, _, hA⟩ := exists_characteristic_abelian_pGroup G
      have : Fact p.Prime := ⟨hp⟩
      have hlt : Nat.card (G ⧸ A) < n := by
        rw [← hG, ← A.index_eq_card, ← A.index_mul_card]
        exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero index_ne_zero_of_finite)
          (A.one_lt_card_iff_ne_bot.mpr ha)
      let f := QuotientGroup.mk' A
      have hf := QuotientGroup.mk'_surjective A
      obtain ⟨B, hb, hcover⟩ := ih _ hlt (G ⧸ A) rfl
      let L := B.comap f
      have hL : L.index = B.index := B.index_comap_of_surjective hf
      have hJ : IsPGroup p f.ker := by
        rw [show f.ker = A from QuotientGroup.ker_mk' A]
        exact hA
      have hidx : (f.ker.subgroupOf L).index = Nat.card B := by
        rw [← relIndex, relIndex_ker, show L.map f = B from
          map_comap_eq_self_of_surjective hf B]
      obtain ⟨C, hC, hconj⟩ := exists_hall_over_pGroup (A := f.ker.subgroupOf L)
        hJ.comap_subtype (hidx.symm ▸ hb.1)
      refine ⟨C.map L.subtype, ⟨hC.1.of_dvd (C.card_map_dvd _), ?_⟩, ?_⟩
      · rw [index_map_subtype, hL]
        exact hC.2.mul hb.2
      intro H hH
      obtain ⟨g', hg'⟩ := hcover (H.map f) (hH.of_dvd (H.card_map_dvd f))
      obtain ⟨g, rfl⟩ := hf g'
      let R := H.map (MulAut.conj g⁻¹).toMonoidHom
      have hr : R ≤ L := by
        apply map_le_iff_le_comap.mp
        unfold R
        rw [map_conjugate, map_inv, map_conjugate_le_iff, inv_inv]
        exact hg'
      have hs : IsSigmaNumber σ (Nat.card (R.subgroupOf L)) := by
        rw [Nat.card_congr (subgroupOfEquivOfLe hr).toEquiv]
        exact hH.of_dvd (H.card_map_dvd _)
      obtain ⟨z, hz⟩ := hconj _ hs
      have hm := Subgroup.map_mono (f := L.subtype) hz
      rw [map_subgroupOf_eq_of_le hr, map_conjugate] at hm
      unfold R at hm
      rw [map_conjugate_le_iff, inv_inv, map_conjugate_mul] at hm
      exact ⟨_, hm⟩

/-- **P. Hall's theorem.** Finite solvable groups have the existence,
containment and conjugacy properties for every set of primes. -/
theorem hasFiniteHallTheory_of_solvable (σ : Set ℕ)
    (G : Type u) [Group G] [Finite G] [Group.IsSolvable G] : HasFiniteHallTheory σ G := by
  obtain ⟨C, hC, h⟩ := exists_hall_containing_conjugates σ _ G rfl
  have hc (g : G) := hC.map (MulAut.conj g).toMonoidHom (MulAut.conj g).surjective
  constructor
  · intro H hH
    obtain ⟨g, hg⟩ := h H hH
    exact ⟨_, hg, hc g⟩
  · intro H K hH hK
    obtain ⟨g, hg⟩ := h H hH.1
    obtain ⟨k, hk⟩ := h K hK.1
    refine ⟨k * g⁻¹, ?_⟩
    rw [hH.eq_of_le (hc g).1 hg, hK.eq_of_le (hc k).1 hk, map_conjugate_mul,
      inv_mul_cancel_right]

end ProCGroups
