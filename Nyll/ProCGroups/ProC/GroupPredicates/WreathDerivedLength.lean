/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.GroupPredicates.WreathDerived
public import Nyll.ProCGroups.ProC.GroupPredicates.DerivedSeriesBounds

/-!
# Derived length of regular wreath products with abelian acting group

The derived subgroup maps onto the coefficient group by evaluation.
Together the evaluation maps separate points. Thus the
derived length increases by exactly one when the acting group is
nontrivial and abelian.
-/

@[expose] public section

namespace ProCGroups.WreathProducts

universe u v

variable (A : Type u) (B : Type v) [Group A] [CommGroup B] [Nontrivial B]

/-- The regular wreath product by a nontrivial abelian group has
derived length at most n + 1 exactly when A has derived length at most n. -/
theorem derivedSeries_wreath_eq_bot_iff (n : ℕ) :
    Subgroup.derivedSeries (PermutationalWreathProduct A B B) (n + 1) = ⊥ ↔
      Subgroup.derivedSeries A n = ⊥ := by
  rw [derivedSeries_succ_eq_bot_iff]
  constructor
  · intro h
    rw [← Subgroup.map_derivedSeries_eq (commutatorEval_surjective A B), h, Subgroup.map_bot]
  · intro h
    refine derivedSeries_eq_bot_of_separating _ (commutatorEval A) ?_ (fun _ ↦ h)
    intro x hx
    exact Subtype.ext (SemidirectProduct.ext (funext hx)
      (right_eq_one_of_mem_commutator x.property))

end ProCGroups.WreathProducts
