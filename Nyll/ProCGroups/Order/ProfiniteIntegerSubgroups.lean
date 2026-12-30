/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.PadicProducts
public import Nyll.ProCGroups.Order.PrimaryProductOrder
public import Nyll.ProCGroups.Order.ProcyclicSubgroupOrder

/-!
# Closed subgroups of the profinite integers

Ribes–Zalesskii, Theorem 2.7.2(b). A closed subgroup of index `n` is the
product of one copy of the p-adic integers for each prime whose exponent
in `n` is finite.
-/

@[expose] public section

namespace ProCGroups

open Completion Supernatural

attribute [local instance] primaryCoordinatePrimeFact

/-- The profinite integers have a unique closed subgroup of every
supernatural index. -/
theorem existsUnique_closed_profiniteInteger_index (n : Supernatural) :
    ∃! H : Subgroup (Multiplicative ProfiniteInteger),
      IsClosed (H : Set (Multiplicative ProfiniteInteger)) ∧ supernaturalIndex H = n := by
  apply hasCyclicOpenNormalBasis_multiplicative_proCInteger_allFinite.existsUnique_closed_index
  rw [supernaturalOrder_profiniteInteger]
  exact le_top

/-- The order of a closed subgroup of the profinite integers is infinite
at every prime with finite index exponent and zero at the remaining primes. -/
theorem supernaturalOrder_profiniteInteger_subgroup
    {H : Subgroup (Multiplicative ProfiniteInteger)}
    (hc : IsClosed (H : Set (Multiplicative ProfiniteInteger))) :
    supernaturalOrder H =
      {p | supernaturalIndex H p < ⊤}.indicator (⊤ : Supernatural) := by
  have h := hasCyclicOpenNormalBasis_multiplicative_proCInteger_allFinite
  rw [h.subgroup_order_eq_sub_index hc, supernaturalOrder_profiniteInteger, top_sub_eq_indicator]

/-- **Ribes–Zalesskii, Theorem 2.7.2(b).** The unique closed subgroup
of index `n` is topologically isomorphic to the product of the p-adic
integers at all primes of finite exponent in `n`. -/
theorem profiniteInteger_subgroup_equiv_padicProduct
    {H : Subgroup (Multiplicative ProfiniteInteger)}
    (hc : IsClosed (H : Set (Multiplicative ProfiniteInteger)))
    {n : Supernatural} (hi : supernaturalIndex H = n) :
    Nonempty (H ≃ₜ* (∀ p : {p : Nat.Primes // n p < ⊤}, Multiplicative ℤ_[p.val.val])) := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hc.isCompact
  have h := hasCyclicOpenNormalBasis_multiplicative_proCInteger_allFinite.of_isClosed hc
  apply (h.equiv_iff_order_eq (hasCyclicOpenNormalBasis_padicProduct {p | n p < ⊤})).mpr
  rw [supernaturalOrder_profiniteInteger_subgroup hc, hi, supernaturalOrder_padicProduct]

end ProCGroups
