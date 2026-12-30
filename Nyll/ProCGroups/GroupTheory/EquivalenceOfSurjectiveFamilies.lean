/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Function.Basic
public import Mathlib.Algebra.Group.Equiv.Defs

/-! # Equivalences induced by jointly surjective families -/

public section

namespace Equiv

/-- Two surjections with the same fibers determine the unique equivalence
which identifies their original values. -/
theorem existsUnique_of_surjective_fiber_iff
    {A B C : Type*} (f : A → B) (g : A → C)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hfg : ∀ a b, f a = f b ↔ g a = g b) :
    ∃! e : B ≃ C, ∀ a, e (f a) = g a := by
  classical
  let e : B ≃ C :=
    { toFun := fun b => g (Function.surjInv hf b)
      invFun := fun c => f (Function.surjInv hg c)
      left_inv := fun b =>
        ((hfg _ _).mpr (Function.surjInv_eq hg _)).trans
          (Function.surjInv_eq hf b)
      right_inv := fun c =>
        ((hfg _ _).mp (Function.surjInv_eq hf _)).trans
          (Function.surjInv_eq hg c) }
  have he (a : A) : e (f a) = g a :=
    (hfg _ _).mp (Function.surjInv_eq hf (f a))
  refine ⟨e, he, ?_⟩
  intro e' he'
  apply Equiv.ext
  intro b
  obtain ⟨a, rfl⟩ := hf b
  exact (he' a).trans (he a).symm

end Equiv

namespace MulEquiv

/-- Homomorphisms whose images cover both monoids and have identical
overlaps glue to a unique multiplicative equivalence. The common-stage
condition lets multiplication be checked in an original source monoid. -/
theorem existsUnique_of_jointlySurjective_fiber_iff
    {I : Type*} {A : I → Type*} [∀ i, Monoid (A i)]
    {B C : Type*} [Monoid B] [Monoid C]
    (f : ∀ i, A i →* B) (g : ∀ i, A i →* C)
    (hf : ∀ b, ∃ i a, f i a = b)
    (hg : ∀ c, ∃ i a, g i a = c)
    (hfg : ∀ i j (a : A i) (b : A j), f i a = f j b ↔ g i a = g j b)
    (hcommon : ∀ b b' : B, ∃ (i : I) (a a' : A i), f i a = b ∧ f i a' = b') :
    ∃! e : B ≃* C, ∀ i a, e (f i a) = g i a := by
  let F : (Σ i, A i) → B := fun a => f a.1 a.2
  let G : (Σ i, A i) → C := fun a => g a.1 a.2
  have hF : Function.Surjective F := by
    intro b
    obtain ⟨i, a, ha⟩ := hf b
    exact ⟨⟨i, a⟩, ha⟩
  have hG : Function.Surjective G := by
    intro c
    obtain ⟨i, a, ha⟩ := hg c
    exact ⟨⟨i, a⟩, ha⟩
  obtain ⟨e, he, _⟩ := Equiv.existsUnique_of_surjective_fiber_iff F G hF hG
    (fun a b => hfg a.1 b.1 a.2 b.2)
  have he' (i : I) (a : A i) : e (f i a) = g i a := he ⟨i, a⟩
  let ε : B ≃* C :=
    { e with
      map_mul' := by
        intro b b'
        obtain ⟨i, a, a', rfl, rfl⟩ := hcommon b b'
        change e (f i a * f i a') = e (f i a) * e (f i a')
        rw [← map_mul (f i), he' i, map_mul (g i), he' i, he' i] }
  refine ⟨ε, he', ?_⟩
  intro ε' hε'
  apply MulEquiv.ext
  intro b
  obtain ⟨i, a, rfl⟩ := hf b
  exact (hε' i a).trans (he' i a).symm

end MulEquiv
