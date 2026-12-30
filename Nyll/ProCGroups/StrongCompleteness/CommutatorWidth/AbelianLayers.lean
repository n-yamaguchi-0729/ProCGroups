/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.StrongCompleteness.CommutatorWidth.Collection
public import Nyll.ProCGroups.StrongCompleteness.CommutatorWidth.GeneratorTests

/-!
# Commutator products for an abelian normal subgroup

Relative commutators centralizing the first subgroup form a
homomorphic image. Testing containment on the chosen generators
then identifies the whole image.
-/

@[expose] public section

namespace ProCGroups.CommutatorWidth

open scoped commutatorElement

universe u v

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {m n : ℕ}

open Subgroup

variable {A B H L : Subgroup G}

private theorem single_entry (x : Fin n → G) (i : Fin n) {a : G} (ha : a ∈ A) :
    ∃ b : Fin n → G, (∀ j, b j ∈ A) ∧ word b x = ⁅a, x i⁆ := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ ?_ i
    · refine ⟨Fin.cons a 1, fun j ↦ Fin.cases ha (fun _ ↦ A.one_mem) j, ?_⟩
      rw [word_succ, Fin.cons_zero, Fin.tail_cons, word_one, mul_one]
    · intro j
      obtain ⟨b, hb, he⟩ := ih (Fin.tail x) j
      refine ⟨Fin.cons 1 b, fun t ↦ Fin.cases A.one_mem hb t, ?_⟩
      rw [word_succ, Fin.cons_zero, Fin.tail_cons, he, commutatorElement_def (1 : G),
        one_mul, inv_one, mul_one, mul_inv_cancel, one_mul]
      rfl

/-- A single commutator with one generator lies in the word image. -/
theorem mem_wordHom_of_generator [A.Normal] {x : Fin n → G}
    {hc : ∀ a ∈ A, ∀ i, ⁅a, x i⁆ ∈ centralizer (A : Set G)} {a : G}
    (ha : a ∈ A) (i : Fin n) : ⁅a, x i⁆ ∈ (wordHom A x hc).range :=
  mem_wordHom_range.mpr (single_entry x i ha)

/-- **Ribes–Zalesskii, Proposition 4.2.9(a).** One commutator
per generator suffices if the relative commutators centralize
the normal subgroup. This includes every abelian normal subgroup. -/
theorem relative_of_centralizing [A.Normal] {x : Fin n → G}
    (hx : closure (Set.range x) = H) (hc : ⁅A, H⁆ ≤ centralizer (A : Set G))
    {g : G} (hg : g ∈ ⁅A, H⁆) :
    ∃ a : Fin n → G, (∀ i, a i ∈ A) ∧ word a x = g := by
  subst H
  have he : ∀ a ∈ A, ∀ i, ⁅a, x i⁆ ∈ centralizer (A : Set G) := fun _ ha i ↦
    hc (commutator_mem_commutator ha (subset_closure (Set.mem_range_self i)))
  have hle : ⁅A, closure (Set.range x)⁆ ≤ (wordHom A x he).range := by
    apply commutator_closure_le
    rintro a ha _ ⟨i, rfl⟩
    exact mem_wordHom_of_generator ha i
  exact mem_wordHom_range.mp (hle hg)

/-- When `A` is central in `H`, the first family of generators
can be omitted if `H` is the entire group. -/
theorem relative_of_central_layer [A.Normal] {x : Fin n → G}
    (hx : closure (Set.range x) = ⊤ ∨ H = ⊤)
    (ha : A ≤ H) (hc : A ≤ centralizer (H : Set G))
    {g : G} (hg : g ∈ ⁅A, (⊤ : Subgroup G)⁆) :
    ∃ a : Fin n → G, (∀ i, a i ∈ A) ∧ word a x = g := by
  rcases hx with hx | rfl
  · exact relative_of_centralizing hx
      ((commutator_le_left _ _).trans (hc.trans (centralizer_le ha))) hg
  · have he := commutator_eq_bot_iff_le_centralizer.mpr hc
    exact ⟨1, fun _ ↦ A.one_mem, (word_one x).trans (mem_bot.mp (he ▸ hg)).symm⟩

end ProCGroups.CommutatorWidth
