/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.TraceKernel
public import Nyll.GaloisCohomology.Dimension.StrictBounds

/-!
# Dimension of open subgroups in finite cohomological dimension

The possible top degree descends by the surjective coefficient trace.
Above that degree the trace kernel already has vanishing p-primary
cohomology. This works for arbitrary open index, including multiples of p.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem le_of_finite_of_lower_bound {d e : ℕ∞} (hd : d ≠ ⊤)
    (h : ∀ n : ℕ, e < ↑(n + 1) → d ≤ ↑(n + 1) → d ≤ n) : d ≤ e := by
  by_contra! he
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hd
  cases n with
  | zero =>
    rw [← hn, Nat.cast_zero] at he
    exact (not_lt_of_ge zero_le he).elim
  | succ n =>
    have hle := h n (he.trans_eq hn.symm) hn.ge
    exact (Nat.cast_lt.mpr n.lt_succ_self : (n : ℕ∞) < ↑(n + 1)).not_ge (hn.le.trans hle)

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

variable {p : ℕ} (hp : p.Prime) (H : Subgroup G) (hH : IsOpen (H : Set G))

include hp hH

/-- Ribes–Zalesskii, Theorem 7.3.1 (2), ordinary dimension for an open subgroup. -/
theorem pDimension_open_eq_of_finite (hd : pDimension G p ≠ ⊤) :
    pDimension G p = pDimension H p := by
  have := H.quotient_finite_of_isOpen hH
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine le_antisymm (le_of_finite_of_lower_bound hd ?_)
    (pDimension_closedSubgroup_le H (H.isClosed_of_isOpen hH) p)
  intro n he hg
  apply (pDimension_le_iff G p _).mpr
  rintro (_ | i) hi A _ hA ht
  · rw [Nat.cast_zero] at hi
    exact (not_lt_of_ge zero_le hi).elim
  · have hi' : n + 1 ≤ i + 1 := Nat.cast_lt.mp hi
    have : DiscreteTopology (res H.subtype A) := inferInstanceAs (DiscreteTopology A)
    have := coinducedRestriction_discrete H A
    apply primaryComponent_eq_bot_of_traceKernel H A hp hH hA i
    · exact (pDimension_le_iff H p _).mp le_rfl _ (he.trans_le (Nat.cast_le.mpr hi'))
        (res H.subtype A) (hA.comp (continuous_subtypeVal.prodMap continuous_id)) ht
    · have hk : pDimension G p < ↑(i + 2) :=
        hg.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_of_le hi'))
      exact (pDimension_le_iff G p _).mp le_rfl _ hk _
        (traceKernel_continuous H A) (traceKernel_isAddTorsion H A ht)

/-- Strict dimension also agrees on an open subgroup if ordinary dimension is finite. -/
theorem strictPDimension_open_eq_of_finite (hd : pDimension G p ≠ ⊤) :
    strictPDimension G p = strictPDimension H p := by
  have := H.quotient_finite_of_isOpen hH
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hd' : strictPDimension G p ≠ ⊤ :=
    ne_top_of_le_ne_top (by simpa only [ne_eq, ENat.add_eq_top, ENat.one_ne_top, or_false])
      (strictPDimension_le_pDimension_add_one G hp)
  refine le_antisymm (le_of_finite_of_lower_bound hd' ?_)
    (strictPDimension_closedSubgroup_le H (H.isClosed_of_isOpen hH) p)
  intro n he hg
  apply (strictPDimension_le_iff G p _).mpr
  rintro (_ | i) hi A _ hA
  · rw [Nat.cast_zero] at hi
    exact (not_lt_of_ge zero_le hi).elim
  · have hi' : n + 1 ≤ i + 1 := Nat.cast_lt.mp hi
    have : DiscreteTopology (res H.subtype A) := inferInstanceAs (DiscreteTopology A)
    have := coinducedRestriction_discrete H A
    apply primaryComponent_eq_bot_of_traceKernel H A hp hH hA i
    · exact (strictPDimension_le_iff H p _).mp le_rfl _ (he.trans_le (Nat.cast_le.mpr hi'))
        (res H.subtype A) (hA.comp (continuous_subtypeVal.prodMap continuous_id))
    · have hk : strictPDimension G p < ↑(i + 2) :=
        hg.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_of_le hi'))
      exact (strictPDimension_le_iff G p _).mp le_rfl _ hk _ (traceKernel_continuous H A)

end ContinuousCohomology
