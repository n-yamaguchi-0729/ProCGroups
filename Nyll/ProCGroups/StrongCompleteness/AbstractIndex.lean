/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.StrongCompleteness.CoprimePowers

/-!
# Abstract finite quotients and supernatural order

To detect a prime power, successively refine an open subgroup. If its
index does not yet account for the whole prime power, its abstract
image still has order divisible by the prime.
-/

@[expose] public section

namespace ProCGroups

open ProC ProC.OpenNormalSubgroup Supernatural

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

variable {A : Type v} [Group A] [Finite A]

/-- A prime power dividing the order of an abstract finite image
divides the index of a single open subgroup. -/
theorem exists_prime_pow_dvd_openIndex (f : G →* A) (hf : Function.Surjective f)
    {p : ℕ} (hp : p.Prime) {n : ℕ} (hd : p ^ n ∣ Nat.card A) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ p ^ n ∣ U.index := by
  induction n with
  | zero =>
    exact ⟨⊤, isOpen_univ, by rw [pow_zero]; exact one_dvd _⟩
  | succ n ih =>
    obtain ⟨U, ho, hu⟩ := ih ((pow_dvd_pow p n.le_succ).trans hd)
    by_cases h : p ∣ Nat.card (U.map f)
    · have : CompactSpace U := isCompact_iff_compactSpace.mp (U.isClosed_of_isOpen ho).isCompact
      obtain ⟨V, hv⟩ := exists_prime_dvd_openIndex_of_surjective (f.subgroupMap U)
        (f.subgroupMap_surjective U) hp h
      refine ⟨(V : Subgroup U).map U.subtype, ho.isOpenMap_subtypeVal _
        (openNormalSubgroup_isOpen V), ?_⟩
      rw [Subgroup.index_map_subtype, pow_succ']
      exact Nat.mul_dvd_mul hv hu
    · rw [← (U.map f).index_mul_card] at hd
      exact ⟨U, ho, (((hp.coprime_iff_not_dvd.mpr h).pow_left _).dvd_of_dvd_mul_right hd).trans
        (U.index_map_dvd hf)⟩

/-- The order of any abstract finite image divides the supernatural
order of the profinite group. -/
theorem ofNat_card_le_supernaturalOrder_of_surjective (f : G →* A)
    (hf : Function.Surjective f) : ofNat (Nat.card A) ≤ supernaturalOrder G := by
  intro p
  obtain ⟨U, ho, hu⟩ := exists_prime_pow_dvd_openIndex f hf p.property
    (Nat.ordProj_dvd (Nat.card A) p.val)
  rw [ofNat_apply Nat.card_pos.ne', ← primePower_le_iff, ← ofNat_prime_pow]
  exact (ofNat_le_ofNat.mpr hu).trans (ofNat_index_le_supernaturalIndex ho bot_le)

/-- **Ribes–Zalesskii, Proposition 4.2.3.** Every finite abstract index
divides the supernatural order, without any closedness assumption. -/
theorem ofNat_index_le_supernaturalOrder (H : Subgroup G) [H.FiniteIndex] :
    ofNat H.index ≤ supernaturalOrder G := by
  refine (ofNat_le_ofNat.mpr (Subgroup.index_dvd_of_le H.normalCore_le)).trans ?_
  exact ofNat_card_le_supernaturalOrder_of_surjective (QuotientGroup.mk' H.normalCore)
    (QuotientGroup.mk'_surjective _)

end ProCGroups
