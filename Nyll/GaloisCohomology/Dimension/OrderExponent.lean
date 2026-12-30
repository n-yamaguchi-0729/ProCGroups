/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.ClosedEquality

/-!
# Positive finite dimension forces infinite p-exponent

If the p-part of the supernatural order is finite, the trivial subgroup
already has the same p-dimension as any finite-dimensional ambient group.
This gives the dichotomy for finite groups without a cyclic resolution.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

open ProCGroups

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable {p : ℕ} [Fact p.Prime]

/-- Ribes–Zalesskii, Corollary 7.3.4. The order is divisible by every power
of p when the p-dimension is positive and finite. -/
theorem supernaturalOrder_eq_top_of_pDimension
    (h₀ : pDimension G p ≠ 0) (hd : pDimension G p ≠ ⊤) :
    supernaturalOrder G ⟨p, Fact.out⟩ = ⊤ := by
  by_contra hi
  have hc : IsClosed ((⊥ : Subgroup G) : Set G) := isClosed_singleton
  have : CompactSpace (⊥ : Subgroup G) := hc.isClosedEmbedding_subtypeVal.compactSpace
  apply h₀
  rw [pDimension_eq_of_finite_index_exponent (Fact.out : p.Prime) ⊥ hc hi hd]
  apply le_antisymm _ zero_le
  apply (pDimension_le_iff _ p _).mpr
  rintro (_ | n) hn A _ _ _
  · exact (lt_irrefl _ hn).elim
  · exact primaryComponent_eq_bot_iff.mpr fun x _ ↦ eq_zero_of_subsingleton_group A n x

/-- For a finite group the p-dimension is infinite precisely at the prime divisors
of the order. -/
theorem pDimension_eq_top_iff_dvd_card [Finite G] :
    pDimension G p = ⊤ ↔ p ∣ Nat.card G := by
  have h : pDimension G p ≠ 0 ↔ p ∣ Nat.card G := by
    rw [Ne, pDimension_eq_zero_iff, not_not, supernaturalOrder_of_discrete,
      Supernatural.mem_primeSupport_ofNat]
    exact and_iff_right (Fact.out : p.Prime)
  refine ⟨fun ht ↦ h.mp (ht.trans_ne ENat.top_ne_zero), fun hd ↦ ?_⟩
  by_contra hf
  have he := supernaturalOrder_eq_top_of_pDimension (h.mpr hd) hf
  rw [supernaturalOrder_of_discrete] at he
  have hcard : Nat.card G ≠ 0 := Nat.card_pos.ne'
  exact ENat.natCast_ne_top _ ((Supernatural.ofNat_apply hcard ⟨p, Fact.out⟩).symm.trans he)

end ContinuousCohomology
