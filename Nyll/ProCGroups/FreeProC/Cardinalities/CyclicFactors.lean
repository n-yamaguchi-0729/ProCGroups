/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Examples.ResidueCoordinates
public import Nyll.ProCGroups.FreeProC.Converging.Rank
public import Nyll.ProCGroups.LocalWeight.ConvergentGeneratorRank

/-!
# Converging generators of powers of finite cyclic groups
-/

@[expose] public section

namespace ProCGroups.FreeProC

open Generation FiniteGroupClass FiniteGeneration
open scoped Cardinal

universe u

/-- **Ribes–Zalesskii, Exercise 3.5.14(b).** A power of a nontrivial
finite cyclic group has a converging generating set of cardinality
equal to that of the index set. -/
theorem exists_generators_cyclic_power (X : Type u) (A : Type u)
    [Group A] [TopologicalSpace A] [Finite A] [DiscreteTopology A] [IsCyclic A] [Nontrivial A] :
    ∃ S : Set (X → A), GeneratesAndConvergesToOne S ∧ #S = #X := by
  classical
  let : CommGroup A := IsCyclic.commGroup
  have : IsTopologicalGroup A := isTopologicalGroup_of_discreteTopology
  have : NonarchimedeanGroup (X → A) := Duality.nonarchimedean_of_profinite
  obtain ⟨a, hn, hg⟩ := exists_nontrivial_singleton_topologicalGenerator (A := A)
  let s : X → X → A := fun x ↦ Pi.mulSingle x a
  have hi : Function.Injective s := by
    intro x y he
    by_contra hne
    have he' := congrFun he x
    unfold s at he'
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hne] at he'
    exact hn he'
  exact ⟨Set.range s, ⟨topologicallyGenerates_mulSingle hg,
    (converges_mulSingle a).to_alongOpenSubgroups.range.to_convergesToOne⟩,
    Cardinal.mk_range_eq s hi⟩

/-- For a nontrivial residue ring, the exhibited set has minimum
cardinality among generating sets converging to one. -/
theorem convergentGeneratorRank_zmod_power (X : Type u) (n : ℕ) [NeZero n] [Nontrivial (ZMod n)] :
    convergentGeneratorRank (X → Multiplicative (ZMod n)) = some (#X) := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    have ht : TopologicallyGenerates (∅ : Set (X → Multiplicative (ZMod n))) :=
      top_unique fun a _ ↦ by rw [Subsingleton.elim a 1]; exact Subgroup.one_mem _
    have hf : TopologicallyFinitelyGenerated (X → Multiplicative (ZMod n)) :=
      ⟨∅, by rw [Finset.coe_empty]; exact ht⟩
    rw [convergentGeneratorRank_of_finitelyGenerated hf, Cardinal.mk_eq_zero_iff.mpr h]
    exact congrArg some (bot_unique ((topologicalRank_le_mk_of_topologicallyGenerates ht).trans_eq
      (Cardinal.mk_eq_zero_iff.mpr inferInstance)))
  | inr h =>
    exact (isFree_product_zmod n X).convergentGeneratorRank_eq
      (variety_formation (abelianExponent_variety n) (abelianExponent n).isomClosed)

end ProCGroups.FreeProC
