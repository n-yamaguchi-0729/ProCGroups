/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ClosedShapiro.Prism

/-!
# The prism identity

The two pullbacks of a homogeneous cochain differ by a cochain
homotopy, including in arity one. For cocycles in positive degree
this supplies a primitive of the difference.
-/

@[expose] public section

noncomputable section

namespace ContinuousCohomology.Tuple

variable {X Y M : Type*} [AddCommGroup M] {n : ℕ}

variable (f g : X → Y)

/-- The prism identity in every arity. -/
theorem prism_identity (c : (Fin (n + 1) → Y) → M) (a : Fin (n + 1) → X) :
    prism f g (faces c) a + faces (prism f g c) a = c (g ∘ a) - c (f ∘ a) := by
  induction n with
  | zero =>
    rw [prism, faces_prepend]
    rw [faces, faces, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [prism, Fin.val_zero, pow_zero, one_smul,
      Function.comp_apply, sub_zero, add_zero]
    congr 2
    funext i
    rw [Fin.eq_zero i]
    rfl
  | succ k ih =>
    obtain ⟨x, b, rfl⟩ : ∃ x b, a = prepend x b :=
      ⟨a 0, Fin.tail a, (Fin.cons_self_tail a).symm⟩
    rw [prism_prepend, faces_prepend, faces_prepend, faces_comp_prepend, prism_sub,
      faces_prepend, prism_comp_prepend, faces_sub, faces_comp, comp_prepend, comp_prepend]
    have hi := ih (c ∘ prepend (f x)) b
    rw [Function.comp_apply, Function.comp_apply] at hi
    rw [Function.comp_apply, sub_eq_iff_eq_add.mp hi.symm]
    abel

/-- Closed cochains give a primitive of the pullback difference. -/
theorem faces_prism_of_closed (c : (Fin (n + 1) → Y) → M) (hc : faces c = 0)
    (a : Fin (n + 1) → X) :
    faces (prism f g c) a = c (g ∘ a) - c (f ∘ a) := by
  have h := prism_identity f g c a
  rwa [hc, prism_zero, zero_add] at h

end ContinuousCohomology.Tuple
