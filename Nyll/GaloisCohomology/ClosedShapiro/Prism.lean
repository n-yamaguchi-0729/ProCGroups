/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ClosedShapiro.AlternatingFaces
public import Mathlib.Tactic.Abel

/-!
# The prism operator for tuple cochains

Split the prism at its first vertex. The remaining smaller prism
starts at the image of that vertex under the first map.
-/

@[expose] public section

noncomputable section

namespace ContinuousCohomology.Tuple

variable {X Y M : Type*} [AddCommGroup M] {n : ℕ}

variable (f g : X → Y)

/-- The alternating prism from `f` to `g`, acting by precomposition. -/
def prism : {k : ℕ} → ((Fin (k + 1) → Y) → M) → (Fin k → X) → M
  | 0, _, _ => 0
  | k + 1, c, a =>
    c (prepend (f (a 0)) (g ∘ a)) - prism (k := k) (c ∘ prepend (f (a 0))) (Fin.tail a)

/-- The prism on a tuple with given first vertex. -/
theorem prism_prepend (c : (Fin (n + 2) → Y) → M) (x : X) (a : Fin n → X) :
    prism f g c (prepend x a) =
      c (prepend (f x) (prepend (g x) (g ∘ a))) - prism f g (c ∘ prepend (f x)) a := by
  rw [prism, comp_prepend]
  simp only [prepend, Fin.cons_zero, Fin.tail_cons]

/-- The prism preserves differences of cochains. -/
theorem prism_sub (c d : (Fin (n + 1) → Y) → M) (a : Fin n → X) :
    prism f g (c - d) a = prism f g c a - prism f g d a := by
  induction n with
  | zero => simp only [prism, sub_zero]
  | succ k ih =>
    rw [prism, prism, prism, Pi.sub_apply]
    rw [show (c - d) ∘ prepend (f (a 0)) =
      (c ∘ prepend (f (a 0))) - (d ∘ prepend (f (a 0))) from rfl, ih]
    abel

/-- The prism of the zero cochain vanishes. -/
theorem prism_zero (a : Fin n → X) :
    prism f g (0 : (Fin (n + 1) → Y) → M) a = 0 := by
  have he := prism_sub f g (0 : (Fin (n + 1) → Y) → M) 0 a
  rwa [sub_zero, sub_self] at he

/-- Expanding the prism in the first variable of the output. -/
theorem prism_comp_prepend (c : (Fin (n + 2) → Y) → M) (x : X) :
    prism f g c ∘ prepend x =
      (fun b ↦ ((c ∘ prepend (f x)) ∘ prepend (g x)) (g ∘ b)) -
        prism f g (c ∘ prepend (f x)) :=
  funext (prism_prepend f g c x)

/-- Expanding the differential in its first variable. -/
theorem faces_comp_prepend (c : (Fin (n + 1) → X) → M) (x : X) :
    faces c ∘ prepend x = c - faces (c ∘ prepend x) :=
  funext (faces_prepend c x)

end ContinuousCohomology.Tuple
