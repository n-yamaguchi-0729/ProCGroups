/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.BinaryProduct
public import Nyll.ProCGroups.Order.ProductGenerators

/-!
# Generators of a product of two p-adic integer groups

Ribes–Zalesskii, Example 2.4.2. A diagonal generator suffices at two
distinct primes. Two copies at the same prime have topological rank two.
-/

@[expose] public section

namespace ProCGroups

open Generation ProC Multiplicative

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

/-- The ordinary integer 1 is a topological generator of the additive p-adic integers. -/
theorem topologicallyGenerates_padicInt (p : ℕ) [Fact p.Prime] :
    TopologicallyGenerates {ofAdd (1 : ℤ_[p])} := by
  let f := (Int.castRingHom ℤ_[p]).toAddMonoidHom.toMultiplicative
  have hf : DenseRange f := PadicInt.denseRange_intCast
  have h : f (ofAdd (1 : ℤ)) = ofAdd (1 : ℤ_[p]) := congrArg ofAdd Int.cast_one
  rw [← h]
  exact topologicallyGenerates_singleton_of_denseRange_mint f hf

/-- The two coordinate vectors generate, with either equal or distinct primes. -/
theorem topologicallyGenerates_padicPair (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    TopologicallyGenerates
      ({(ofAdd (1 : ℤ_[p]), 1), (1, ofAdd (1 : ℤ_[q]))} :
        Set (Multiplicative ℤ_[p] × Multiplicative ℤ_[q])) :=
  (topologicallyGenerates_padicInt p).prod_pair (topologicallyGenerates_padicInt q)

/-- The diagonal integers are dense in a pair of distinct p-adic completions. -/
theorem denseRange_padicPair (hne : p ≠ q) :
    DenseRange fun z : ℤ ↦ ((z : ℤ_[p]), (z : ℤ_[q])) := by
  let P : Nat.Primes := ⟨p, Fact.out⟩
  let Q : Nat.Primes := ⟨q, Fact.out⟩
  have hPQ : P ≠ Q := fun he ↦ hne (congrArg Subtype.val he)
  let r : ClassFormation.ProfiniteIntegerPrimeProduct → ℤ_[p] × ℤ_[q] :=
    fun x ↦ (x P, x Q)
  have hs : Function.Surjective r := by
    rintro ⟨x, y⟩
    refine ⟨Function.update (Function.update (0 : ClassFormation.ProfiniteIntegerPrimeProduct)
      Q y) P x, ?_⟩
    apply Prod.ext
    · exact Function.update_self _ _ _
    · exact (Function.update_of_ne hPQ.symm _ _).trans (Function.update_self _ _ _)
  have hc : Continuous r := (continuous_apply P).prodMk (continuous_apply Q)
  exact hs.denseRange.comp ClassFormation.denseRange_intCast_profiniteIntegerPrimeProduct hc

/-- At distinct primes the diagonal generator (1,1) already suffices. -/
theorem topologicallyGenerates_padicDiagonal (hne : p ≠ q) :
    TopologicallyGenerates {(ofAdd (1 : ℤ_[p]), ofAdd (1 : ℤ_[q]))} := by
  let f := (Int.castRingHom ℤ_[p]).toAddMonoidHom.toMultiplicative.prod
    (Int.castRingHom ℤ_[q]).toAddMonoidHom.toMultiplicative
  have hf : DenseRange f := denseRange_padicPair hne
  have h : f (ofAdd (1 : ℤ)) = (ofAdd (1 : ℤ_[p]), ofAdd (1 : ℤ_[q])) :=
    Prod.ext (congrArg ofAdd Int.cast_one) (congrArg ofAdd Int.cast_one)
  rw [← h]
  exact topologicallyGenerates_singleton_of_denseRange_mint f hf

/-- Two copies at the same prime do not form a procyclic group. -/
theorem not_procyclic_padicSquare (p : ℕ) [Fact p.Prime] :
    ¬ HasCyclicOpenNormalBasis (Multiplicative ℤ_[p] × Multiplicative ℤ_[p]) :=
  not_procyclic_prod_of_primary (supernaturalOrder_padicInt p) (supernaturalOrder_padicInt p)

/-- **Ribes–Zalesskii, Example 2.4.2.** The pair is procyclic exactly
when the two primes differ. -/
theorem procyclic_padicPair_iff :
    HasCyclicOpenNormalBasis (Multiplicative ℤ_[p] × Multiplicative ℤ_[q]) ↔ p ≠ q := by
  constructor
  · rintro h rfl
    exact not_procyclic_padicSquare p h
  · exact fun h ↦ hasCyclicOpenNormalBasis_of_topologicallyGenerates_singleton
      (topologicallyGenerates_padicDiagonal h)

/-- Two generators are necessary and sufficient at a repeated prime. -/
theorem topologicalRank_padicSquare (p : ℕ) [Fact p.Prime] :
    topologicalRank (Multiplicative ℤ_[p] × Multiplicative ℤ_[p]) = 2 :=
  topologicalRank_eq_two_of_pair (topologicallyGenerates_padicPair p p)
    (not_procyclic_padicSquare p)

end ProCGroups
