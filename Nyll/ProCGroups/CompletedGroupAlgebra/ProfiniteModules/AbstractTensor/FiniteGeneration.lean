/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.AbstractTensor.UniversalProperty
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finite families of generators for the tensor factors

A finite generating family in a factor yields a surjection from a
finite power of the other factor. In particular, the abstract tensor
of two finite modules is finite (Ribes–Zalesskii, Lemma 5.5.1).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace AbstractTensor

variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [Module Λᵐᵒᵖ A]
variable {B : Type*} [AddCommGroup B] [Module Λ B]
variable {I : Type*} [Fintype I]

variable (Λ) in
/-- The sum of tensors with a prescribed finite family in the second
variable. -/
def sumRight (v : I → B) : (I → A) →+ AbstractTensor Λ A B :=
  AddMonoidHom.mk' (fun x ↦ ∑ i, tmul Λ (x i) (v i)) fun x y ↦ by
    simp only [Pi.add_apply, add_tmul, Finset.sum_add_distrib]

/-- Pure tensors with an entry in the chosen family are in the image. -/
theorem tmul_mem_sumRight (v : I → B) (i : I) (a : A) :
    tmul Λ a (v i) ∈ (sumRight Λ v).range := by
  classical
  refine ⟨fun j ↦ if j = i then a else 0, ?_⟩
  change (∑ j, tmul Λ (if j = i then a else 0) (v j)) = _
  rw [Finset.sum_eq_single i, ite_eq_left rfl]
  · intro j _ hj
    rw [ite_eq_right hj]
    exact map_zero (tmulRight Λ _)
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- If the second entries generate the left module, every tensor is a
sum involving just these entries. -/
theorem sumRight_surjective {v : I → B} (hv : Submodule.span Λ (Set.range v) = ⊤) :
    Function.Surjective (sumRight Λ (A := A) v) := by
  let H := (sumRight Λ (A := A) v).range
  have h (b : B) : ∀ a : A, tmul Λ a b ∈ H := by
    have hb : b ∈ Submodule.span Λ (Set.range v) := by
      rw [hv]
      exact Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact tmul_mem_sumRight v i
    | zero =>
      intro a
      change tmulLeft Λ a 0 ∈ H
      rw [map_zero]
      exact H.zero_mem
    | add b b' _ _ hb hb' =>
      intro a
      rw [tmul_add]
      exact H.add_mem (hb a) (hb' a)
    | smul r b _ hb =>
      intro a
      rw [← tmul_balance]
      exact hb _
  intro t
  change t ∈ H
  induction t using inductionOn with
  | pure a b => exact h b a
  | add s t hs ht => exact H.add_mem hs ht

/-- The abstract tensor is finite when the first module is finite and
the second is finitely generated. -/
theorem finite_of_finite_left [Finite A] [Module.Finite Λ B] :
    Finite (AbstractTensor Λ A B) := by
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := Λ) (M := B)
  exact Finite.of_surjective _ (sumRight_surjective hv)

instance [Finite A] [Finite B] : Finite (AbstractTensor Λ A B) := by
  let _ := Fintype.ofFinite B
  have h : Submodule.span Λ (Set.range (id : B → B)) = ⊤ := by
    rw [Set.range_id, Submodule.span_univ]
  exact Finite.of_surjective _ (sumRight_surjective h)

end AbstractTensor

end CompletedGroupAlgebra
