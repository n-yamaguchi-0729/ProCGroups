/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.BurnsideClass
public import Nyll.ProCGroups.FiniteGroups.CompositionExamples
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Burnside's two-prime theorem

Take a nonidentity element in the center of a Sylow subgroup. Its
conjugacy class size has at most the other prime as divisor. The
conjugacy class theorem applies to every simple composition factor.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open FiniteGroupClass _root_.Subgroup

variable {G : Type*} [Group G] [Finite G] {p q : ℕ}

private theorem simple_two_primes [IsSimpleGroup G] (hp : p.Prime) (hq : q.Prime)
    (hd : p ∣ Nat.card G) (hs : IsSigmaNumber {p, q} (Nat.card G)) :
    IsMulCommutative G := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := default
  have : Nontrivial P := P.toSubgroup.nontrivial_iff_ne_bot.mpr (P.ne_bot_of_dvd_card hd)
  have : Nontrivial (center P) := P.isPGroup.center_nontrivial
  obtain ⟨x, hx⟩ := exists_ne (1 : center P)
  have hm : P.toSubgroup ≤ centralizer ({x.val.val} : Set G) := by
    intro y hy
    apply mem_centralizer_iff.mpr
    rintro _ rfl
    exact congrArg Subtype.val (mem_center_iff.mp x.property ⟨y, hy⟩).symm
  have he : ∃ n : ℕ, P.index ∣ q ^ n := by
    apply (Nat.exists_dvd_pow_iff index_ne_zero_of_finite hq.ne_zero).mpr
    intro r hr
    obtain ⟨hrp, hr', _⟩ := Nat.mem_primeFactors.mp hr
    have hv : r ∈ ({p, q} : Set ℕ) := by
      by_contra h
      exact hs r hrp h (hr'.trans P.index_dvd_card)
    rcases Set.mem_insert_iff.mp hv with rfl | h
    · exact (P.not_dvd_index hr').elim
    · exact Nat.mem_primeFactors.mpr ⟨hrp, (Set.mem_singleton_iff.mp h).dvd, hq.ne_zero⟩
  obtain ⟨n, hn⟩ := he
  exact commutative_of_prime_power_class hq
    (fun h ↦ hx (Subtype.ext (Subtype.ext h))) ((index_dvd_of_le hm).trans hn)

/-- **Burnside's pᵃqᵇ theorem.** A finite group supported on two
specified primes is solvable. The primes need not be distinct. -/
theorem solvable_of_two_primes (hp : p.Prime) (hq : q.Prime)
    (hs : IsSigmaNumber {p, q} (Nat.card G)) : Group.IsSolvable G := by
  suffices h : solvable G from h.2
  rw [solvable_eq_compositionClass_abelian]
  refine ⟨inferInstance, fun S _ _ hS ↦ ?_⟩
  have ht := (sigmaGroup_melnikovFormation {p, q}).of_subnormalFactor
    (show sigmaGroup {p, q} G from ⟨inferInstance, hs⟩) hS
  have := ht.1
  refine ⟨ht.1, isMulCommutative_iff.mp ?_⟩
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := S)).ne'
  have hr' : r ∈ ({p, q} : Set ℕ) := not_not.mp fun h ↦ ht.2 r hr h hd
  rcases Set.mem_insert_iff.mp hr' with rfl | h
  · exact simple_two_primes hp hq hd ht.2
  · have hq' : r = q := Set.mem_singleton_iff.mp h
    exact simple_two_primes hq hp (hq' ▸ hd) (by rw [Set.pair_comm]; exact ht.2)

end ProCGroups.FiniteGroups
