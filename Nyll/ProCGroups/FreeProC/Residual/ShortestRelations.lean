/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Shortest relations in a marked group

We minimize among all word representatives of nonidentity elements
of the kernel. This avoids a choice of normal forms for free words.
-/

@[expose] public section

namespace ProCGroups.FreeProC.Residual

open FreeGroup hiding map_mul map_inv map_one

universe u v

variable {X : Type u} {G : Type v} [Group G] {f : FreeGroup X →* G}

/-- A shortest word representing a nonidentity element of the kernel. -/
structure ShortestRelation (f : FreeGroup X →* G) (w : List (X × Bool)) : Prop where
  /-- The word represents a nonidentity element. -/
  nontrivial : FreeGroup.mk w ≠ 1
  /-- The word is a relation. -/
  relation : f (FreeGroup.mk w) = 1
  /-- Every shorter relation is already trivial in the free group. -/
  minimal : ∀ v : List (X × Bool), v.length < w.length → f (FreeGroup.mk v) = 1 → FreeGroup.mk v = 1

/-- A noninjective map has a shortest relation with a first letter. -/
theorem exists_shortest_relation (hf : ¬Function.Injective f) :
    ∃ x b t, ShortestRelation f ((x, b) :: t) := by
  classical
  have hp : ∃ n : ℕ, ∃ w : List (X × Bool),
      w.length = n ∧ FreeGroup.mk w ≠ 1 ∧ f (FreeGroup.mk w) = 1 := by
    rw [injective_iff_map_eq_one] at hf
    push Not at hf
    obtain ⟨z, hz, hn⟩ := hf
    obtain ⟨w, rfl⟩ := Quot.exists_rep z
    exact ⟨w.length, w, rfl, hn, hz⟩
  obtain ⟨w, hw, hn, he⟩ := Nat.find_spec hp
  have hm : ShortestRelation f w := by
    refine ⟨hn, he, ?_⟩
    intro v hv hv'
    by_contra h
    exact Nat.find_min hp (hv.trans_eq hw) ⟨v, rfl, h, hv'⟩
  cases w with
  | nil => exact (hn rfl).elim
  | cons a t => exact ⟨a.1, a.2, t, hm⟩

/-- A nonempty proper prefix of a shortest relation survives in the target. -/
theorem ShortestRelation.prefix_ne_one {w u v : List (X × Bool)}
    (h : ShortestRelation f w) (he : w = u ++ v) (hu : u ≠ []) (hv : v ≠ []) :
    f (FreeGroup.mk u) ≠ 1 := by
  subst w
  have h₁ : u.length < (u ++ v).length := by
    rw [List.length_append]
    exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr hv)
  have h₂ : v.length < (u ++ v).length := by
    rw [List.length_append]
    exact Nat.lt_add_of_pos_left (List.length_pos_iff.mpr hu)
  intro hx
  have eq : FreeGroup.mk (u ++ v) = FreeGroup.mk v := by rw [← mul_mk, h.minimal u h₁ hx, one_mul]
  exact h.nontrivial (eq.trans (h.minimal v h₂ (eq ▸ h.relation)))

/-- A shortest relation has no cancellation between the last and first letters. -/
theorem ShortestRelation.cyclic {x : X} {b : Bool} {t : List (X × Bool)}
    (h : ShortestRelation f ((x, b) :: t)) (l : List (X × Bool)) :
    t ≠ l ++ [(x, !b)] := by
  rintro rfl
  let z := FreeGroup.mk [(x, b)]
  have hz : FreeGroup.mk [(x, !b)] = z⁻¹ := by
    cases b <;> simp only [z, Bool.not_false, Bool.not_true, mk_eq_of, mk_eq_inv_of, inv_inv]
  have hw : FreeGroup.mk ((x, b) :: (l ++ [(x, !b)])) = z * FreeGroup.mk l * z⁻¹ := by
    rw [← hz, ← List.cons_append, ← mul_mk]
    rfl
  have hl : f (FreeGroup.mk l) = 1 := by
    have he := h.relation
    rw [hw, map_mul, map_mul, map_inv, mul_inv_eq_one, mul_eq_left] at he
    exact he
  have hlt : l.length < ((x, b) :: (l ++ [(x, !b)])).length := by
    rw [List.length_cons, List.length_append]
    exact (Nat.lt_succ_self _).trans (Nat.lt_succ_self _)
  apply h.nontrivial
  rw [hw, h.minimal l hlt hl, mul_one, mul_inv_cancel]

end ProCGroups.FreeProC.Residual
