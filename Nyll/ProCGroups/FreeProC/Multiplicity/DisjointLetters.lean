/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.RankCriteria.PrescribedLetters

/-!
# Disjoint sets of free letters over one
-/

@[expose] public section

namespace ProCGroups.FreeProC

open Generation LocalWeight
open scoped Cardinal

universe u

/-- A generating family of a nontrivial Hausdorff group has a
nonidentity value. -/
theorem ConvergingGeneratingMap.exists_ne_one {X A : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [T2Space A] [Nontrivial A] (a : ConvergingGeneratingMap X A) :
    ∃ x, a x ≠ 1 := by
  by_contra hi
  have he : (⊤ : Subgroup A) ≤ ⊥ := by
    rw [← a.generates]
    apply Subgroup.topologicalClosure_minimal _ _ isClosed_singleton
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x, rfl⟩
    exact not_not.mp (fun hx ↦ hi ⟨x, hx⟩)
  exact top_ne_bot (le_antisymm he bot_le)

/-- An infinite family converging to one in a group of smaller
weight has pairwise disjoint full-sized families in its identity
fiber, one family for each original index. -/
theorem FamilyConvergesToOneAlongOpenSubgroups.exists_disjoint_embeddings
    {X : Type u} [Infinite X]
    {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    {f : X → B} (hf : FamilyConvergesToOneAlongOpenSubgroups f)
    (hw : localWeight B < #X) :
    ∃ e : X → X ↪ X, (∀ i x, f (e i x) = 1) ∧
      ∀ i j x, e i x ∈ Set.range (e j) → i = j := by
  have hc : #(X × X) = #{x | f x = 1} := by
    rw [hf.mk_one_fiber hw, Cardinal.mk_prod, Cardinal.lift_id,
      Cardinal.mul_eq_self (Cardinal.aleph0_le_mk X)]
  obtain ⟨e⟩ := Cardinal.eq.mp hc
  let b (p : X × X) := (e p).val
  have hb : Function.Injective b := Subtype.val_injective.comp e.injective
  let d (i : X) : X ↪ X :=
    ⟨fun x ↦ b (i, x), fun _ _ h ↦ congrArg Prod.snd (hb h)⟩
  refine ⟨d, fun i x ↦ (e (i, x)).property, ?_⟩
  rintro i j x ⟨y, hy⟩
  exact congrArg Prod.fst (hb (show b (i, x) = b (j, y) from hy.symm))

end ProCGroups.FreeProC
