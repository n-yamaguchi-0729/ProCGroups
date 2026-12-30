/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.IndexTower
public import Nyll.ProCGroups.Order.PrimeSupport
public import Nyll.ProCGroups.Profinite.HallSolvability

/-!
# Supernatural indices of prime complements

For the index formulation preceding Ribes–Zalesskii, Proposition 2.3.10,
one must take care with an infinite prime exponent. In that case a
subgroup can have the full p-part as index and still have order
divisible by p.
-/

@[expose] public section

namespace ProCGroups

open ProC FiniteGroupClass Supernatural

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] {H : Subgroup G} {p : Nat.Primes}

/-- Exact numerical test for a p-complement, allowing an infinite exponent. -/
theorem isPrimeComplement_iff_order_index (hc : IsClosed (H : Set G)) :
    IsProfiniteHall {p.val}ᶜ H ↔ supernaturalOrder H p = 0 ∧
      supernaturalIndex H = primePower p (supernaturalOrder G p) := by
  rw [isProfiniteHall_iff_primeSupport hc, compl_compl]
  constructor
  · rintro ⟨hs, ht⟩
    have hz : supernaturalOrder H p = 0 := by
      by_contra hn
      exact hs (show p.val ∈ (supernaturalOrder H).primeSupport from ⟨p.property, hn⟩) rfl
    refine ⟨hz, ?_⟩
    funext q
    by_cases he : q = p
    · rw [he, primePower_self, supernaturalOrder_eq_index_add_order H, Pi.add_apply, hz,
        add_zero]
    · rw [primePower_of_ne he]
      by_contra hn
      exact he (Subtype.ext (ht (show q.val ∈ (supernaturalIndex H).primeSupport from
        ⟨q.property, hn⟩)))
  · rintro ⟨hz, ht⟩
    constructor
    · rintro _ ⟨_, hu⟩ rfl
      exact hu hz
    · rw [ht]
      rintro q ⟨hq, hu⟩
      by_contra hn
      have hne : (⟨q, hq⟩ : Nat.Primes) ≠ p := fun he ↦ hn (congrArg Subtype.val he)
      exact hu (primePower_of_ne hne _)

/-- The index test alone is equivalent when the p-exponent is finite. -/
theorem isPrimeComplement_iff_index_of_finite_exponent (hc : IsClosed (H : Set G))
    (hf : supernaturalOrder G p ≠ ⊤) :
    IsProfiniteHall {p.val}ᶜ H ↔
      supernaturalIndex H = primePower p (supernaturalOrder G p) := by
  rw [isPrimeComplement_iff_order_index hc]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  have he := congrFun (supernaturalOrder_eq_index_add_order H) p
  rw [Pi.add_apply, h, primePower_self] at he
  exact (WithTop.add_left_inj (α := ℕ) hf).mp (he.symm.trans (add_zero _).symm)

/-- The index-only formulation of the prosolvability criterion holds
if every prime occurs with finite exponent, even for infinite groups. -/
theorem prosolvable_iff_prime_indices [T2Space G]
    (hf : ∀ p : Nat.Primes, supernaturalOrder G p ≠ ⊤) :
    HasOpenNormalBasisInClass solvable G ↔
      ∀ p : Nat.Primes, ∃ H : Subgroup G, IsClosed (H : Set G) ∧
        supernaturalIndex H = primePower p (supernaturalOrder G p) := by
  rw [prosolvable_iff_prime_complements]
  constructor
  · intro h p
    obtain ⟨H, hh⟩ := h p.val p.property
    exact ⟨H, hh.isClosed, ((isPrimeComplement_iff_order_index hh.isClosed).mp hh).2⟩
  · intro h p hp
    obtain ⟨H, hc, he⟩ := h ⟨p, hp⟩
    exact ⟨H, (isPrimeComplement_iff_index_of_finite_exponent hc (hf ⟨p, hp⟩)).mpr he⟩

end ProCGroups
