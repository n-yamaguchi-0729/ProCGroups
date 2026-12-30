/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Residual.EdgeLabels

/-!
# Reading a word up to its first return

Choosing the orientation of the initial letter ensures that a
nonempty path avoiding the identity after departure reads only
this letter's label. The return step may contribute one more label.
-/

@[expose] public section

namespace ProCGroups.FreeProC.Residual

open WreathProducts
open FreeGroup hiding map_mul map_inv map_one

universe u

variable {X H A : Type u} [Group H] [Group A] (p : FreeGroup X →* H)
    (a : X → A) (b : Bool)

/-- No nonempty prefix of the word represents the identity in the quotient. -/
def AvoidsIdentity (w : List (X × Bool)) : Prop :=
  ∀ u v, w = u ++ v → u ≠ [] → p (mk u) ≠ 1

/-- Avoidance passes to prefixes. -/
theorem AvoidsIdentity.prefix {p : FreeGroup X →* H} {w v : List (X × Bool)}
    (h : AvoidsIdentity p (w ++ v)) : AvoidsIdentity p w := by
  intro r s e hr
  exact h r (s ++ v) (by rw [e, List.append_assoc]) hr

/-- A nonempty path avoiding the identity has nonidentity endpoint. -/
theorem AvoidsIdentity.ne_one {p : FreeGroup X →* H} {w : List (X × Bool)}
    (h : AvoidsIdentity p w) (hw : w ≠ []) : p (mk w) ≠ 1 :=
  h w [] (List.append_nil w).symm hw

/-- The initial step reads the first label with the appropriate sign. -/
theorem label_first (x : X) :
    label p a b (mk [(x, b)]) = if b then a x else (a x)⁻¹ := by
  simpa only [label, inv_one, ↓reduceIte] using step p a b x b 1

/-- No additional label is read before the first return. -/
theorem label_initial (x : X) (l : List (X × Bool))
    (h : AvoidsIdentity p ((x, b) :: l)) :
    label p a b (mk ((x, b) :: l)) = if b then a x else (a x)⁻¹ := by
  induction l using List.reverseRecOn with
  | nil => exact label_first p a b x
  | append_singleton l y ih =>
    obtain ⟨y, s⟩ := y
    let w := (x, b) :: l
    have h' : AvoidsIdentity p (w ++ [(y, s)]) := h
    have hn := h'.prefix.ne_one (List.cons_ne_nil _ _)
    have hm := h'.ne_one (List.cons_ne_nil _ _)
    rw [← mul_mk, map_mul] at hm
    change label p a b (mk (w ++ [(y, s)])) = _
    rw [← mul_mk, label_mul, step]
    have he : (if s = b then p (mk w) else p (mk w) * p (mk [(y, s)])) ≠ 1 := by
      split
      · exact hn
      · exact hm
    rw [ite_eq_right he, mul_one]
    exact ih h'.prefix

/-- The only possible additional contribution is the last label,
and it occurs when the last sign differs from the first sign. -/
theorem label_return (x y : X) (s : Bool) (l : List (X × Bool))
    (h : AvoidsIdentity p ((x, b) :: l))
    (ht : p (mk (((x, b) :: l) ++ [(y, s)])) = 1) :
    label p a b (mk (((x, b) :: l) ++ [(y, s)])) =
      (if b then a x else (a x)⁻¹) *
        (if s = b then 1 else if s then a y else (a y)⁻¹) := by
  have hn := h.ne_one (List.cons_ne_nil _ _)
  rw [← mul_mk, map_mul] at ht
  rw [← mul_mk, label_mul, label_initial _ _ _ _ _ h, step]
  by_cases hs : s = b
  · rw [ite_eq_left hs, ite_eq_left hs, ite_eq_right hn]
  · rw [ite_eq_right hs, ite_eq_right hs, ite_eq_left ht]

end ProCGroups.FreeProC.Residual
