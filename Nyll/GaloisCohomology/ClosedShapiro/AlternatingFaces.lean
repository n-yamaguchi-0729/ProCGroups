/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Alternating faces of a tuple

Use arity as the index, so the differential also acts on functions
of the empty tuple. Splitting off the first vertex gives a recursion
for the prism homotopy on homogeneous cochains.
-/

@[expose] public section

noncomputable section

namespace ContinuousCohomology.Tuple

variable {X Y M : Type*} [AddCommGroup M] {n : ℕ}

/-- Prepend a vertex to a tuple. -/
abbrev prepend (x : X) (a : Fin n → X) : Fin (n + 1) → X :=
  Fin.cons x a

/-- Coordinatewise application commutes with prepending. -/
theorem comp_prepend (f : X → Y) (x : X) (a : Fin n → X) :
    f ∘ prepend x a = prepend (f x) (f ∘ a) := by
  funext i
  cases i using Fin.cases with
  | zero => simp only [Function.comp_apply, prepend, Fin.cons_zero]
  | succ j => simp only [Function.comp_apply, prepend, Fin.cons_succ]

/-- The alternating sum over all ways of deleting one vertex. -/
def faces (c : (Fin n → X) → M) (a : Fin (n + 1) → X) : M :=
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • c (a ∘ i.succAbove)

/-- Pullback of tuple functions commutes with the differential. -/
theorem faces_comp (f : X → Y) (c : (Fin n → Y) → M) (a : Fin (n + 1) → X) :
    faces (fun b ↦ c (f ∘ b)) a = faces c (f ∘ a) := rfl

/-- The differential respects differences. -/
theorem faces_sub (c d : (Fin n → X) → M) (a : Fin (n + 1) → X) :
    faces (c - d) a = faces c a - faces d a := by
  simp only [faces, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

/-- The differential respects sums. -/
theorem faces_add (c d : (Fin n → X) → M) (a : Fin (n + 1) → X) :
    faces (c + d) a = faces c a + faces d a := by
  simp only [faces, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Splitting the sum at the first face. -/
theorem faces_prepend (c : (Fin (n + 1) → X) → M) (x : X) (a : Fin (n + 1) → X) :
    faces c (prepend x a) = c a - faces (c ∘ prepend x) a := by
  unfold faces
  rw [Fin.sum_univ_succ]
  have he : prepend x a ∘ (0 : Fin (n + 2)).succAbove = a := by
    funext j
    simp only [Function.comp_apply, prepend, Fin.zero_succAbove, Fin.cons_succ]
  rw [he, Fin.val_zero, pow_zero, one_smul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hf : prepend x a ∘ i.succ.succAbove = prepend x (a ∘ i.succAbove) := by
    funext j
    cases j using Fin.cases with
    | zero =>
      simp only [Function.comp_apply, prepend, Fin.succ_succAbove_zero, Fin.cons_zero]
    | succ k =>
      simp only [Function.comp_apply, prepend, Fin.succ_succAbove_succ, Fin.cons_succ]
  rw [hf, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
  rfl

end ContinuousCohomology.Tuple
