/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Products of commutators

An ordered list of commutators with two tuples of entries lets us
retain fixed generators on the right, as in Ribes–Zalesskii, §4.2.
-/

@[expose] public section

namespace ProCGroups.CommutatorWidth

open scoped commutatorElement

universe u v

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {m n : ℕ}

/-- Ordered product of the commutators of corresponding entries. -/
def word (a x : Fin n → G) : G :=
  (List.ofFn fun i ↦ ⁅a i, x i⁆).prod

/-- The commutator subgroup consists of products of at most `n`
commutators. Identity factors allow padding. -/
def Bounded (G : Type u) [Group G] (n : ℕ) : Prop :=
  ∀ g ∈ commutator G, ∃ a x : Fin n → G, word a x = g

/-- A product of length zero. -/
theorem word_zero (a x : Fin 0 → G) : word a x = 1 := rfl

/-- Separate the first commutator from the remaining ones. -/
theorem word_succ (a x : Fin (n + 1) → G) :
    word a x = ⁅a 0, x 0⁆ * word (Fin.tail a) (Fin.tail x) := by
  rw [word, List.ofFn_succ, List.prod_cons]
  rfl

/-- Padding by identities does not contribute any factors. -/
theorem word_one (x : Fin n → G) : word 1 x = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [word_succ]
    change ⁅(1 : G), x 0⁆ * word 1 (Fin.tail x) = 1
    simp only [ih, commutatorElement_def, one_mul, inv_one, mul_one, mul_inv_cancel]

/-- Concatenation of the tuples computes a product. -/
theorem word_append (a x : Fin m → G) (b y : Fin n → G) :
    word (Fin.append a b) (Fin.append x y) = word a x * word b y := by
  have he : (fun i ↦ ⁅Fin.append a b i, Fin.append x y i⁆) =
      Fin.append (fun i ↦ ⁅a i, x i⁆) (fun i ↦ ⁅b i, y i⁆) := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.append_left, Fin.append_left, Fin.append_left]
    · intro j
      rw [Fin.append_right, Fin.append_right, Fin.append_right]
  rw [word, he, List.ofFn_fin_append, List.prod_append]
  rfl

/-- Commutator words respect homomorphisms. -/
theorem map_word (f : G →* Q) (a x : Fin n → G) :
    f (word a x) = word (f ∘ a) (f ∘ x) := by
  simp only [word, map_list_prod, List.map_ofFn, Function.comp_def, map_commutatorElement]

/-- Relative subgroup membership of a product. -/
theorem word_mem {H K : Subgroup G} {a x : Fin n → G}
    (ha : ∀ i, a i ∈ H) (hx : ∀ i, x i ∈ K) : word a x ∈ ⁅H, K⁆ := by
  induction n with
  | zero => exact Subgroup.one_mem _
  | succ n ih =>
    rw [word_succ]
    exact Subgroup.mul_mem _ (Subgroup.commutator_mem_commutator (ha 0) (hx 0))
      (ih (fun i ↦ ha i.succ) (fun i ↦ hx i.succ))

/-- Commutator width cannot increase under a surjective homomorphism. -/
theorem Bounded.map (h : Bounded G n) (f : G →* Q) (hf : Function.Surjective f) :
    Bounded Q n := by
  intro g hg
  have he := map_commutator_of_surjective hf
  obtain ⟨u, hu, rfl⟩ := he.symm ▸ hg
  obtain ⟨a, x, rfl⟩ := h u hu
  exact ⟨_, _, (map_word f a x).symm⟩

end ProCGroups.CommutatorWidth
