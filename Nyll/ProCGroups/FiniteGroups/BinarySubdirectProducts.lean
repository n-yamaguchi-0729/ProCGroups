/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.ProductClosure

/-!
# Subdirect products of two finite groups

We separate the binary forms of the subdirect product condition in
Ribes–Zalesskii, §2.1 from the induction over a finite family.
-/

@[expose] public section

namespace ProCGroups.FiniteGroupClass

universe u

variable {C : FiniteGroupClass.{u}}

/-- Membership for a quotient by an intersection of two normal subgroups
whenever both individual quotients belong to the class. -/
def QuotientIntersectionClosed (C : FiniteGroupClass.{u}) : Prop :=
  ∀ {G : Type u} [Group G] [Finite G] (N M : Subgroup G) [N.Normal] [M.Normal],
    C (G ⧸ N) → C (G ⧸ M) → C (G ⧸ (N ⊓ M))

/-- Two quotient maps that jointly separate points present the source as
a subdirect product. -/
theorem FiniteSubdirectProductClosed.of_pair (h : FiniteSubdirectProductClosed C)
    {G A B : Type u} [Group G] [Group A] [Group B] (f : G →* A) (g : G →* B)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hi : ∀ x y, f x = f y → g x = g y → x = y) (hA : C A) (hB : C B) : C G := by
  let D : Option PUnit.{u + 1} → Type u
    | none => A
    | some _ => B
  let : ∀ i, Group (D i) := by
    intro i
    cases i <;> infer_instance
  let k : ∀ i, G →* D i
    | none => f
    | some _ => g
  refine h (MonoidHom.pi k) ?_ ?_ ?_
  · exact fun x y he ↦ hi x y (congrFun he none) (congrFun he (some PUnit.unit))
  · rintro (_ | i)
    · exact hf
    · exact hg
  · rintro (_ | i)
    · exact hA
    · exact hB

/-- The quotient by the intersection embeds subdirectly into the two
individual quotients. -/
theorem FiniteSubdirectProductClosed.quotientIntersectionClosed
    (h : FiniteSubdirectProductClosed C) : QuotientIntersectionClosed C := by
  intro G _ _ N M _ _ hN hM
  let f := QuotientGroup.map (N ⊓ M) N (MonoidHom.id G) inf_le_left
  let g := QuotientGroup.map (N ⊓ M) M (MonoidHom.id G) inf_le_right
  refine h.of_pair f g ?_ ?_ ?_ hN hM
  · intro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N x
    exact ⟨QuotientGroup.mk' (N ⊓ M) a, rfl⟩
  · intro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective M x
    exact ⟨QuotientGroup.mk' (N ⊓ M) a, rfl⟩
  · intro x y hx hy
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (N ⊓ M) x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (N ⊓ M) y
    exact QuotientGroup.eq.mpr ⟨QuotientGroup.eq.mp hx, QuotientGroup.eq.mp hy⟩

end ProCGroups.FiniteGroupClass
