/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.DirectSystems.Representatives
public import Mathlib.Algebra.Exact.Basic

/-!
# Exactness of abelian direct limits on elements

Ribes–Zalesskii, Proposition 1.2.6. The proofs work with stage maps
between families of groups, including families in different universes.
Only transitions in the target need the direct system axioms to detect
when an element maps to zero.
-/

@[expose] public section

namespace ProCGroups.DirectSystems

open AddCommGroup.DirectLimit

variable {I : Type*} [Preorder I] [DecidableEq I] [IsDirectedOrder I] [Nonempty I]
  {A B C : I → Type*}
  [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] [∀ i, AddCommGroup (C i)]
  {a : ∀ i j, i ≤ j → A i →+ A j} {b : ∀ i j, i ≤ j → B i →+ B j}
  {c : ∀ i j, i ≤ j → C i →+ C j}
  {f : ∀ i, A i →+ B i} {g : ∀ i, B i →+ C i}
  (hf : ∀ i j h, (f j).comp (a i j h) = (b i j h).comp (f i))
  (hg : ∀ i j h, (g j).comp (b i j h) = (c i j h).comp (g i))

/-- A stagewise injection induces an injection of direct limits. -/
theorem map_injective [DirectedSystem B (b · · ·)] (hi : ∀ i, Function.Injective (f i)) :
    Function.Injective (AddCommGroup.DirectLimit.map f hf) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨i, x, rfl⟩ := exists_representative a x
  rw [map_apply_of] at hx
  obtain ⟨j, hij, hj⟩ := (of_eq_zero_iff b i _).mp hx
  have hz : a i j hij x = 0 :=
    (injective_iff_map_eq_zero _).mp (hi j) _ ((DFunLike.congr_fun (hf i j hij) x).trans hj)
  rw [← of_f hij x, hz, map_zero]

/-- A stagewise surjection induces a surjection of direct limits. -/
theorem map_surjective (hs : ∀ i, Function.Surjective (f i)) :
    Function.Surjective (AddCommGroup.DirectLimit.map f hf) := by
  intro y
  obtain ⟨i, y, rfl⟩ := exists_representative b y
  obtain ⟨x, rfl⟩ := hs i y
  exact ⟨of A a i x, map_apply_of f hf x⟩

/-- A pointwise exact pair induces an exact pair of direct limits. -/
theorem map_exact [DirectedSystem C (c · · ·)] (he : ∀ i, Function.Exact (f i) (g i)) :
    Function.Exact (AddCommGroup.DirectLimit.map f hf) (AddCommGroup.DirectLimit.map g hg) := by
  intro y
  constructor
  · intro hy
    obtain ⟨i, y, rfl⟩ := exists_representative b y
    rw [map_apply_of] at hy
    obtain ⟨j, hij, hj⟩ := (of_eq_zero_iff c i _).mp hy
    have hz : g j (b i j hij y) = 0 := (DFunLike.congr_fun (hg i j hij) y).trans hj
    obtain ⟨x, hx⟩ := (he j _).mp hz
    exact ⟨of A a j x, (map_apply_of f hf x).trans ((congrArg (of B b j) hx).trans (of_f hij y))⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨i, x, rfl⟩ := exists_representative a x
    rw [map_apply_of, map_apply_of, (he i).apply_apply_eq_zero, map_zero]

end ProCGroups.DirectSystems
