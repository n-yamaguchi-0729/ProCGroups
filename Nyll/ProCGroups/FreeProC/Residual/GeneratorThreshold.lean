/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Residual.ResidualFreeness
public import Mathlib.GroupTheory.Rank

/-!
# Generator thresholds for residuality
-/

@[expose] public section

namespace ProCGroups.FreeProC

open Completion FiniteGroupClass

universe u

variable {X : Type u} {C : FiniteGroupClass.{u}} (hC : C.Formation)

open Cardinal

variable {A : Type u} [Group A] [Finite A]

/-- For a finite group, the minimum size of a generating set controls
the existence of a generating family over any index set. -/
theorem exists_generating_family_iff :
    (∃ a : X → A, Subgroup.closure (Set.range a) = ⊤) ↔ (Group.rank A : Cardinal) ≤ #X := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    let s := Set.range a
    have : Fintype s := Fintype.ofFinite _
    have hs : Subgroup.closure (s.toFinset : Set A) = ⊤ := by
      rw [Set.coe_toFinset]
      exact ha
    have hr := Group.rank_le hs
    rw [Set.toFinset_card] at hr
    apply le_trans _ (Cardinal.mk_range_le (f := a))
    rw [Cardinal.mk_fintype]
    exact Nat.cast_le.mpr hr
  · intro h
    obtain ⟨s, hs, hg⟩ := Group.rank_spec A
    have he : #s ≤ #X := by rwa [Cardinal.mk_coe_finset, hs]
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp he
    let a := Function.extend e (fun y : s ↦ y.val) 1
    refine ⟨a, top_unique ?_⟩
    rw [← hg]
    apply Subgroup.closure_mono
    intro y hy
    exact ⟨e ⟨y, hy⟩, e.injective.extend_apply _ _ _⟩

/-- If the formation is extension closed, any nontrivial member
whose rank does not exceed the size of the alphabet supplies
residuality of the abstract free group. -/
theorem residually_of_rank_le (hE : C.ExtensionClosed) [Nontrivial A]
    (hA : C A) (h : (Group.rank A : Cardinal) ≤ #X) :
    hC.quotients.IsResiduallyC (G := FreeGroup X) := by
  obtain ⟨a, ha⟩ := exists_generating_family_iff.mpr h
  exact residually_of_generating_family hC hE hA a ha

/-- Every free group on an infinite alphabet is residually `C` for a
nontrivial extension-closed formation, without a generator bound. -/
theorem residually_of_infinite (hE : C.ExtensionClosed) [Infinite X]
    (h : ∃ (Q : Type u) (_ : Group Q), C Q ∧ Nontrivial Q) :
    hC.quotients.IsResiduallyC (G := FreeGroup X) := by
  obtain ⟨Q, _, hQ, _⟩ := h
  have : Finite Q := C.finite hQ
  exact residually_of_rank_le hC hE hQ
    (Cardinal.natCast_le_aleph0.trans (Cardinal.aleph0_le_mk X))

end ProCGroups.FreeProC
