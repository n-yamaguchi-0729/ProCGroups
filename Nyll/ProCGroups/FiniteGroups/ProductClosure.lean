/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.Classes
public import Mathlib.Data.Fintype.Option

/-!
# Finite and binary product closure

Ribes–Zalesskii, §2.1. The finite-product condition includes the empty
product. This accounts for the trivial-group hypothesis when passing
from binary to arbitrary finite products.
-/

@[expose] public section

namespace ProCGroups.FiniteGroupClass

universe u

variable {C : FiniteGroupClass.{u}}

/-- Subdirect product closure implies product closure without a separate
quotient-closure hypothesis. -/
theorem FiniteSubdirectProductClosed.finiteProductClosed
    (h : FiniteSubdirectProductClosed C) : FiniteProductClosed C := by
  classical
  intro ι _ G _ hG
  refine h (H := G) (MonoidHom.id _) Function.injective_id ?_ hG
  intro i x
  exact ⟨Function.update 1 i x, Function.update_self ..⟩

/-- The empty product supplies membership of the trivial group. -/
theorem FiniteProductClosed.containsTrivialQuotients (h : FiniteProductClosed C) :
    ContainsTrivialQuotients C := by
  apply containsTrivialQuotients_of_isomClosed_one_mem C.isomClosed
  have hh := h (ι := PEmpty) (G := fun _ ↦ PUnit) fun i ↦ isEmptyElim i
  exact C.mem_of_mulEquiv MulEquiv.ofUnique hh

/-- The binary direct product is a particular dependent finite product. -/
theorem FiniteProductClosed.prod (h : FiniteProductClosed C)
    {A B : Type u} [Group A] [Group B] (hA : C A) (hB : C B) : C (A × B) := by
  let G : Option PUnit.{u + 1} → Type u
    | none => A
    | some _ => B
  let : ∀ i, Group (G i) := by
    intro i
    cases i <;> infer_instance
  have hG : ∀ i, C (G i) := by
    rintro (_ | i)
    · exact hA
    · exact hB
  let e : (∀ i, G i) ≃* A × B :=
    { toFun := fun x ↦ (x none, x (some PUnit.unit))
      invFun := fun z i ↦ match i with
        | none => z.1
        | some _ => z.2
      left_inv := by
        intro x
        funext i
        cases i <;> rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact C.mem_of_mulEquiv e (h hG)

/-- Induction on the index type reduces finite product closure to the
trivial group and binary products. -/
theorem finiteProductClosed_of_prod (h₁ : ContainsTrivialQuotients C)
    (hp : ∀ {A B : Type u} [Group A] [Group B], C A → C B → C (A × B)) :
    FiniteProductClosed C := by
  intro ι _ A _ hA
  let P (J : Type u) :=
    ∀ {G : J → Type u} [∀ i, Group (G i)], (∀ i, C (G i)) → C (∀ i, G i)
  refine Finite.induction_empty_option (P := P) ?_ ?_ ?_ ι (G := A) hA
  · intro J K e ih G _ hG
    let d : (∀ i, G i) ≃* (∀ i, G (e i)) :=
      { (Equiv.piCongrLeft G e).symm with map_mul' := fun _ _ ↦ rfl }
    exact C.mem_of_mulEquiv d.symm (ih (G := fun i ↦ G (e i)) fun _ ↦ hG _)
  · intro G _ _
    exact h₁.of_subsingleton inferInstance
  · intro J _ ih G _ hG
    let d : (∀ i, G i) ≃* G none × (∀ i, G (some i)) :=
      { Equiv.piOptionEquivProd with map_mul' := fun _ _ ↦ rfl }
    exact C.mem_of_mulEquiv d.symm (hp (hG none) (ih (G := fun i ↦ G (some i)) fun _ ↦ hG _))

end ProCGroups.FiniteGroupClass
