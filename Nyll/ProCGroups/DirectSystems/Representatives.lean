/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Colimit.Module

/-!
# Representatives in direct limits of abelian groups

Ribes–Zalesskii, §1.2. The direct limit is Mathlib's
`AddCommGroup.DirectLimit`, so the canonical maps, induced homomorphisms
and functoriality laws used here agree with the rest of the library.
-/

@[expose] public section

namespace ProCGroups.DirectSystems

open AddCommGroup.DirectLimit

variable {I : Type*} [Preorder I] [DecidableEq I]
  {A : I → Type*} [∀ i, AddCommGroup (A i)] (f : ∀ i j, i ≤ j → A i →+ A j)

/-- **Ribes–Zalesskii, Proposition 1.2.1.** Compatible stage maps induce
a unique homomorphism out of the direct limit. -/
theorem existsUnique_lift {B : Type*} [AddCommGroup B] (g : ∀ i, A i →+ B)
    (hg : ∀ i j h x, g j (f i j h x) = g i x) :
    ∃! φ : AddCommGroup.DirectLimit A f →+ B, ∀ i, φ.comp (of A f i) = g i := by
  refine ⟨lift A f B g hg, fun i ↦ AddMonoidHom.ext (lift_of B g hg i), ?_⟩
  exact fun φ hφ ↦ hom_ext B fun i ↦
    (hφ i).trans (AddMonoidHom.ext (lift_of B g hg i)).symm

variable [IsDirectedOrder I]

/-- **Ribes–Zalesskii, Proposition 1.2.4(a).** Every element of the direct
limit is represented at a single stage. -/
theorem exists_representative [Nonempty I] (x : AddCommGroup.DirectLimit A f) :
    ∃ i a, of A f i a = x :=
  AddCommGroup.DirectLimit.induction_on x fun i a ↦ ⟨i, a, rfl⟩

/-- The images of the stages cover the limit. -/
theorem iUnion_range_of_eq_univ [Nonempty I] :
    (⋃ i, ((of A f i).range : Set (AddCommGroup.DirectLimit A f))) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨i, a, rfl⟩ := exists_representative f x
  exact Set.mem_iUnion.mpr ⟨i, a, rfl⟩

/-- **Ribes–Zalesskii, Proposition 1.2.4(d).** Surjectivity is needed
only for transitions out of the chosen stage. -/
theorem of_surjective (i : I) (hs : ∀ j (h : i ≤ j), Function.Surjective (f i j h)) :
    Function.Surjective (of A f i) := by
  have : Nonempty I := ⟨i⟩
  intro x
  obtain ⟨j, b, rfl⟩ := exists_representative f x
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  obtain ⟨a, ha⟩ := hs k hik (f j k hjk b)
  exact ⟨a, (of_f hik a).symm.trans ((congrArg (of A f k) ha).trans (of_f hjk b))⟩

variable [DirectedSystem A (f · · ·)]

/-- **Ribes–Zalesskii, Proposition 1.2.4(b).** Zero in the direct limit
is detected at some later stage. -/
theorem of_eq_zero_iff (i : I) (a : A i) :
    of A f i a = 0 ↔ ∃ (j : I) (h : i ≤ j), f i j h a = 0 := by
  refine ⟨of.zero_exact i a, ?_⟩
  rintro ⟨j, h, he⟩
  rw [← of_f h a, he, map_zero]

/-- Equality of representatives is equivalent to equality at a common
later stage. -/
theorem of_eq_iff {i j : I} (a : A i) (b : A j) :
    of A f i a = of A f j b ↔
      ∃ (k : I) (hik : i ≤ k) (hjk : j ≤ k), f i k hik a = f j k hjk b := by
  constructor
  · intro he
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    have hz : of A f k (f i k hik a - f j k hjk b) = 0 := by
      rw [map_sub, of_f, of_f, he, sub_self]
    obtain ⟨l, hkl, hl⟩ := (of_eq_zero_iff f k _).mp hz
    rw [map_sub, sub_eq_zero, DirectedSystem.map_map' f, DirectedSystem.map_map' f] at hl
    exact ⟨l, hik.trans hkl, hjk.trans hkl, hl⟩
  · rintro ⟨k, hik, hjk, he⟩
    rw [← of_f hik a, he, of_f]

/-- **Ribes–Zalesskii, Proposition 1.2.4(c).** Injective transitions out
of one stage make its canonical map injective. -/
theorem of_injective (i : I) (hi : ∀ j (h : i ≤ j), Function.Injective (f i j h)) :
    Function.Injective (of A f i) := by
  intro a b he
  obtain ⟨j, hij, _, he'⟩ := (of_eq_iff f a b).mp he
  exact hi j hij he'

end ProCGroups.DirectSystems
