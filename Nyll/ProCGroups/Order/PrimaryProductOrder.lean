/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.OrderProducts
public import Nyll.ProCGroups.Order.PadicResidues

/-!
# Supernatural order of a product of primary groups

For one prime power per prime, the supernatural product reproduces
the given exponent vector on the index set and vanishes outside.
-/

@[expose] public section

namespace ProCGroups

open Supernatural

/-- Multiplying prime powers over a subset of the primes restricts the
exponent vector to that subset. -/
theorem Supernatural.product_primePower (S : Set Nat.Primes) (n : Supernatural) :
    product (fun p : S ↦ primePower p.val (n p.val)) = S.indicator n := by
  classical
  funext q
  rw [product, iSup_apply]
  by_cases hq : q ∈ S
  · let r : S := ⟨q, hq⟩
    rw [Set.indicator_of_mem hq]
    refine le_antisymm (iSup_le fun s ↦ ?_) (le_iSup_of_le {r} ?_)
    · rw [Finset.sum_apply]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_insert r s) (fun _ _ _ ↦ zero_le)) ?_
      rw [Finset.sum_eq_single_of_mem r (Finset.mem_insert_self r s)]
      · exact (primePower_self q (n q)).le
      · intro p _ hp
        exact primePower_of_ne (fun h ↦ hp (Subtype.ext h.symm)) _
    · rw [Finset.sum_singleton]
      exact (primePower_self q (n q)).ge
  · rw [Set.indicator_of_notMem hq]
    refine le_antisymm (iSup_le fun s ↦ ?_) zero_le
    rw [Finset.sum_apply, Finset.sum_eq_zero]
    exact fun p _ ↦ primePower_of_ne (fun h : q = p.val ↦ hq (h.symm ▸ p.property)) _

/-- For a product of primary groups over different primes, each exponent
is read directly from the corresponding factor. -/
theorem supernaturalOrder_primaryProduct {S : Set Nat.Primes} (G : S → Type*)
    [∀ p, Group (G p)] [∀ p, TopologicalSpace (G p)] [∀ p, IsTopologicalGroup (G p)]
    [∀ p, CompactSpace (G p)] [∀ p, T2Space (G p)] [∀ p, TotallyDisconnectedSpace (G p)]
    (n : Supernatural) (h : ∀ p : S, supernaturalOrder (G p) = primePower p.val (n p.val)) :
    supernaturalOrder (∀ p, G p) = S.indicator n := by
  rw [supernaturalOrder_pi, funext h, product_primePower]

/-- A primary coordinate carries its own primality certificate. -/
local instance primaryCoordinatePrimeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- The order of a product of p-adic integer groups has infinite exponent
at the selected primes and zero exponent elsewhere. -/
theorem supernaturalOrder_padicProduct (S : Set Nat.Primes) :
    supernaturalOrder (∀ p : S, Multiplicative ℤ_[p.val.val]) =
      S.indicator (⊤ : Supernatural) :=
  supernaturalOrder_primaryProduct (fun p : S ↦ Multiplicative ℤ_[p.val.val]) ⊤
    (fun p ↦ supernaturalOrder_padicInt p.val.val)

/-- Subtracting an exponent vector from the universal multiple leaves
the universal multiple supported on precisely its finite coordinates. -/
theorem Supernatural.top_sub_eq_indicator (n : Supernatural) :
    ⊤ - n = {p | n p < ⊤}.indicator (⊤ : Supernatural) := by
  funext p
  rw [Pi.sub_apply, Pi.top_apply]
  cases h : n p using ENat.recTopCoe with
  | top =>
    have hp : p ∉ {q | n q < ⊤} := fun he ↦ (ne_of_lt he) h
    rw [Set.indicator_of_notMem hp, tsub_self]
  | coe e =>
    have hp : p ∈ {q | n q < ⊤} := h.le.trans_lt (ENat.natCast_lt_top e)
    rw [Set.indicator_of_mem hp, Pi.top_apply, ENat.top_sub_natCast]

end ProCGroups
