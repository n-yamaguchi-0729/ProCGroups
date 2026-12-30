/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.FiniteIndex
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Separation
public import Mathlib.GroupTheory.Sylow

/-!
# Roots in profinite groups at primes outside their order

Power maps commute with the finite projections even in nonabelian
groups. Compactness and separation lift bijectivity of the finite
power maps, which restricts the primes in abstract finite images.
-/

@[expose] public section

namespace ProCGroups

open ProC ProC.OpenNormalSubgroup Supernatural

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- Unique extraction of roots if the exponent is coprime to every
continuous finite quotient order. -/
theorem bijective_pow_of_coprime_quotients {n : ℕ}
    (hn : ∀ U : OpenNormalSubgroup G, (Nat.card (G ⧸ (U : Subgroup G))).Coprime n) :
    Function.Bijective (fun x : G ↦ x ^ n) := by
  constructor
  · intro x y h
    apply eq_of_forall_quotientProj_eq
    intro U
    exact (hn U).pow_left_bijective.1
      ((map_pow (quotientProj U) x n).symm.trans
        ((congrArg (quotientProj U) h).trans (map_pow (quotientProj U) y n)))
  · intro x
    have hc : IsClosed (Set.range (fun y : G ↦ y ^ n)) :=
      (isCompact_range (continuous_id.pow n)).isClosed
    apply (mem_closed_iff_forall_openNormal_quotient hc).mpr
    intro U
    let q := QuotientGroup.mk' (U : Subgroup G)
    obtain ⟨g, hg⟩ := (hn U).pow_left_bijective.2 (q x)
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (U : Subgroup G) g
    exact ⟨y ^ n, ⟨y, rfl⟩, (map_pow q y n).trans hg⟩

/-- If a prime divides the order of an abstract finite image, it
already divides the order of some continuous finite quotient. -/
theorem exists_prime_dvd_openIndex_of_surjective {A : Type v} [Group A] [Finite A]
    (f : G →* A) (hf : Function.Surjective f) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ Nat.card A) : ∃ U : OpenNormalSubgroup G, p ∣ (U : Subgroup G).index := by
  by_contra! h
  have hs := (bijective_pow_of_coprime_quotients (G := G) (n := p)
    fun U ↦ (hp.coprime_iff_not_dvd.mpr (h U)).symm).2
  have hi : Function.Injective (fun a : A ↦ a ^ p) := by
    apply Finite.injective_iff_surjective.mpr
    intro a
    obtain ⟨x, rfl⟩ := hf a
    obtain ⟨y, rfl⟩ := hs x
    exact ⟨f y, (map_pow f y p).symm⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' p hd
  have he : a ^ p = 1 ^ p := by rw [← ha, pow_orderOf_eq_one, one_pow]
  exact hp.ne_one (ha.symm.trans (orderOf_eq_one_iff.mpr (hi he)))

end ProCGroups
