/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.DirectSystems.UniversalProperty
public import Mathlib.Algebra.Colimit.DirectLimit

/-!
# Direct limits as equivalence classes

The quotient of a disjoint union by eventual equality and the additive
direct limit agree, compatibly with their canonical maps. This identifies
the construction in the proof of Ribes–Zalesskii, Proposition 1.2.1 with
Mathlib's direct limit of abelian groups.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.DirectSystems

open AddCommGroup.DirectLimit

variable {I : Type*} [Preorder I] [IsDirectedOrder I] [Nonempty I]
  {A : I → Type*} [∀ i, AddCommGroup (A i)] (f : ∀ i j, i ≤ j → A i →+ A j)
  [DirectedSystem A (f · · ·)]

/-- Send an element at stage `i` to its class for eventual equality. -/
def classMap (i : I) : A i →+ DirectLimit A f where
  toFun x := ⟦⟨i, x⟩⟧
  map_zero' := (DirectLimit.zero_def i).symm
  map_add' x y := (DirectLimit.add_def i x y).symm

/-- The quotient of the disjoint union by eventual equality has the
universal property of the direct limit. -/
theorem isDirectLimit_classMap : IsDirectLimit f (classMap f) := by
  apply isDirectLimit_of_representatives
  · exact fun i j h x ↦ DirectLimit.mk_apply i j x h
  · intro b
    obtain ⟨i, x, rfl⟩ := DirectLimit.exists_eq_mk f b
    exact ⟨i, x, rfl⟩
  · exact fun i x ↦ (DirectLimit.exists_eq_zero (f := f) ⟨i, x⟩).mp

variable [DecidableEq I]

/-- Comparison of the two direct limit models. -/
def classEquiv : AddCommGroup.DirectLimit A f ≃+ DirectLimit A f :=
  Classical.choose ((isDirectLimit_of f).existsUnique_equiv (isDirectLimit_classMap f)).exists

/-- The comparison sends a stage element to the class of that very element. -/
theorem classEquiv_of (i : I) (x : A i) :
    classEquiv f (of A f i x) = ⟦⟨i, x⟩⟧ :=
  DFunLike.congr_fun (Classical.choose_spec
    ((isDirectLimit_of f).existsUnique_equiv (isDirectLimit_classMap f)).exists i) x

end ProCGroups.DirectSystems
