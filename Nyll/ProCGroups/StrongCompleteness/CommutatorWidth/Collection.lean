/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.StrongCompleteness.CommutatorWidth.Products

/-!
# Collecting relative commutators

When the correction commutators centralize the original subgroup,
their product can be absorbed by changing the first entries of the
original word.
-/

@[expose] public section

namespace ProCGroups.CommutatorWidth

open scoped commutatorElement

universe u v

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {m n : ℕ}

open Subgroup

variable {A B H L : Subgroup G}

/-- A commutator word with first entries in a normal subgroup
takes its values there. -/
theorem word_mem_normal [H.Normal] {a : Fin n → G} (ha : ∀ i, a i ∈ H)
    (x : Fin n → G) : word a x ∈ H :=
  commutator_le_left H ⊤ (word_mem ha fun _ ↦ mem_top _)

/-- Absorb a second word with the same right entries if each of
its commutators centralizes the first subgroup. -/
theorem word_mul [H.Normal] {a b x : Fin n → G} (ha : ∀ i, a i ∈ H)
    (hb : ∀ i, ⁅b i, x i⁆ ∈ centralizer (H : Set G)) :
    word (a * b) x = word a x * word b x := by
  induction n with
  | zero => exact (one_mul (1 : G)).symm
  | succ n ih =>
    have h₁ : Commute (a 0) ⁅b 0, x 0⁆ :=
      mem_centralizer_iff.mp (hb 0) _ (ha 0)
    have h₂ : Commute ⁅a 0, x 0⁆ ⁅b 0, x 0⁆ :=
      mem_centralizer_iff.mp (hb 0) _ (commutator_le_left H ⊤
        (commutator_mem_commutator (ha 0) (mem_top _)))
    have ht : ∀ i, Fin.tail a i ∈ H := fun i ↦ ha i.succ
    have h₃ : Commute (word (Fin.tail a) (Fin.tail x)) ⁅b 0, x 0⁆ :=
      mem_centralizer_iff.mp (hb 0) _ (word_mem_normal ht _)
    rw [word_succ, word_succ a, word_succ b, Pi.mul_apply, commutatorElement_mul_left_eq_conj_mul,
      h₁.eq, mul_inv_cancel_right, ← h₂.eq, h₃.mul_mul_mul_comm]
    exact congrArg (⁅a 0, x 0⁆ * ⁅b 0, x 0⁆ * ·)
      (ih (b := Fin.tail b) (x := Fin.tail x) ht (fun i ↦ hb i.succ))

/-- With fixed right entries, centralizing commutators give a
homomorphism from the product of copies of the left subgroup. -/
def wordHom (A : Subgroup G) [A.Normal] (x : Fin n → G)
    (hc : ∀ a ∈ A, ∀ i, ⁅a, x i⁆ ∈ centralizer (A : Set G)) :
    (Fin n → A) →* G where
  toFun a := word (fun i ↦ (a i).val) x
  map_one' := word_one x
  map_mul' a b := word_mul (b := fun i ↦ (b i).val) (x := x)
    (a := fun i ↦ (a i).val) (fun i ↦ (a i).property)
    (fun i ↦ hc _ (b i).property i)

/-- Image membership retains both the entries and the product identity. -/
theorem mem_wordHom_range [A.Normal] {x : Fin n → G}
    {hc : ∀ a ∈ A, ∀ i, ⁅a, x i⁆ ∈ centralizer (A : Set G)} {g : G} :
    g ∈ (wordHom A x hc).range ↔ ∃ a : Fin n → G, (∀ i, a i ∈ A) ∧ word a x = g := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun i ↦ (a i).val, fun i ↦ (a i).property, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun i ↦ ⟨a i, ha i⟩, rfl⟩

end ProCGroups.CommutatorWidth
