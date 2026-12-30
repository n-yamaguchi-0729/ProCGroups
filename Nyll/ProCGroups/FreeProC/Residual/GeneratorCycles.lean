/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Residual.EdgeLabels
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Reading generator cycles in the labeled quotient

The cycle determined by a single letter reads its label exactly
once. Thus generating labels give a surjective homomorphism on the
kernel, even for formations not closed under subgroups.
-/

@[expose] public section

namespace ProCGroups.FreeProC.Residual

open WreathProducts
open FreeGroup hiding map_mul map_inv map_one

universe u

variable {X H A : Type u} [Group H] [Group A] (p : FreeGroup X →* H)
    (a : X → A) (b : Bool)

open Classical in
/-- The label accumulated at the next step along a positive generator. -/
theorem label_pow_succ (x : X) (n : ℕ) :
    label p a b (of x ^ (n + 1)) = label p a b (of x ^ n) *
      (if (if b then p (of x) ^ n else p (of x) ^ (n + 1)) = 1 then a x else 1) := by
  rw [pow_succ, label_mul, map_pow]
  congr 1
  have he := step p a b x true (p (of x) ^ n)
  cases b <;> simpa only [mk_eq_of, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
    pow_succ] using he

open Classical in
/-- A nonempty initial segment of a generator cycle reads its label
at once for the outgoing orientation and on return for the incoming one. -/
theorem label_pow_initial (x : X) (n : ℕ) (hn : n + 1 ≤ orderOf (p (of x))) :
    label p a b (of x ^ (n + 1)) =
      if b then a x else if p (of x) ^ (n + 1) = 1 then a x else 1 := by
  induction n with
  | zero =>
    have he : label p a b 1 = 1 := map_one (loopHom p a b)
    rw [label_pow_succ, pow_zero, he, one_mul]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, pow_zero]
  | succ n ih =>
    have hlt : n + 1 < orderOf (p (of x)) := hn
    have hne := pow_ne_one_of_lt_orderOf (Nat.succ_ne_zero n) hlt
    rw [label_pow_succ, ih hlt.le]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, hne, mul_one, one_mul]

/-- A full generator cycle evaluates to the assigned label. -/
theorem label_pow_orderOf [Finite H] (x : X) :
    label p a b (of x ^ orderOf (p (of x))) = a x := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos (p (of x))).ne'
  rw [hn, label_pow_initial _ _ _ _ n hn.ge]
  have he : p (of x) ^ n.succ = 1 := by rw [← hn, pow_orderOf_eq_one]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.succ_eq_add_one] at he ⊢
  rw [ite_eq_left he]

/-- Each assigned value belongs to the range of the loop homomorphism. -/
theorem label_mem_range [Finite H] (x : X) : a x ∈ (loopHom p a b).range := by
  have hk : of x ^ orderOf (p (of x)) ∈ p.ker :=
    MonoidHom.mem_ker.mpr ((map_pow p _ _).trans (pow_orderOf_eq_one _))
  exact ⟨⟨_, hk⟩, label_pow_orderOf p a b x⟩

/-- If the labels generate, the loop homomorphism is onto. -/
theorem loopHom_surjective [Finite H] (ha : Subgroup.closure (Set.range a) = ⊤) :
    Function.Surjective (loopHom p a b) := by
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← ha, Subgroup.closure_le]
  rintro _ ⟨x, rfl⟩
  exact label_mem_range p a b x

end ProCGroups.FreeProC.Residual
