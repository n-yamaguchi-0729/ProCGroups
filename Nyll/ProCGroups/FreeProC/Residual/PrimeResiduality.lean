/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.ResidualCriteria
public import Nyll.ProCGroups.FreeProC.Residual.ResidualFreeness
public import Nyll.ProCGroups.FiniteGroups.PGroupFormation
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.ResiduallyFinite

/-!
# Free groups are residually finite p-groups

A nontrivial cyclic member suffices for residuality in every rank.
This applies to every nontrivial full formation.
-/

@[expose] public section

namespace ProCGroups.FreeProC

open Completion FiniteGroupClass

universe u

variable {X : Type u} {C : FiniteGroupClass.{u}} (hC : C.Formation)

/-- A nontrivial cyclic member gives residuality for every alphabet
in an extension-closed formation. -/
theorem residually_of_cyclic (hE : C.ExtensionClosed)
    {A : Type u} [Group A] [Nontrivial A] [IsCyclic A] (hA : C A) :
    hC.quotients.IsResiduallyC (G := FreeGroup X) := by
  cases isEmpty_or_nonempty X with
  | inl h => exact (injective_canonicalHom_iff hC _).mp (Function.injective_of_subsingleton _)
  | inr h =>
    obtain ⟨a, ha⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic A)
    apply residually_of_generating_family hC hE hA (fun _ : X ↦ a)
    rwa [Set.range_const, ← Subgroup.zpowers_eq_closure]

/-- All abstract free groups are residually `C` for a nontrivial full formation. -/
theorem residually_of_fullFormation (h : C.FullFormation)
    {A : Type u} [Group A] [Nontrivial A] (hA : C A) :
    h.melnikovFormation.formation.quotients.IsResiduallyC (G := FreeGroup X) := by
  obtain ⟨x, hx⟩ := exists_ne (1 : A)
  have : Nontrivial (Subgroup.zpowers x) :=
    ⟨⟨x, Subgroup.mem_zpowers x⟩, 1, fun he ↦ hx (congrArg Subtype.val he)⟩
  exact residually_of_cyclic _ h.melnikovFormation.extensionClosed
    (h.subgroupClosed (Subgroup.zpowers x) hA)

/-- Free groups, in arbitrary rank, are residually finite `p`-groups. -/
theorem residually_pGroup (p : ℕ) [Fact p.Prime] :
    (pGroup_fullFormation p).melnikovFormation.formation.quotients.IsResiduallyC
      (G := FreeGroup X) := by
  let A := ULift.{u} (Multiplicative (ZMod p))
  have hcard : Nat.card A = p := by
    rw [Nat.card_ulift, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have ha : pGroup p A := ⟨inferInstance, IsPGroup.of_card (n := 1) (by rw [pow_one, hcard])⟩
  exact residually_of_fullFormation (pGroup_fullFormation p) ha

/-- The same residuality statement for a group supplied with an
abstract free-group structure. -/
theorem residually_pGroup_of_isFreeGroup (p : ℕ) [Fact p.Prime]
    (G : Type u) [Group G] [IsFreeGroup G] :
    (pGroup_fullFormation p).melnikovFormation.formation.quotients.IsResiduallyC (G := G) :=
  isResiduallyC_of_mulEquiv _ (IsFreeGroup.mulEquiv G).symm (residually_pGroup p)

/-- In particular, every free group is residually finite in the Mathlib sense. -/
theorem residuallyFinite_of_isFreeGroup (G : Type u) [Group G] [IsFreeGroup G] :
    Group.ResiduallyFinite G := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom.{_, u}
  intro g hg
  obtain ⟨Q, _, hQ, f, _, hf⟩ := (isResiduallyC_iff_forall_epimorphism _).mp
    (residually_pGroup_of_isFreeGroup 2 G) g hg
  exact ⟨Q, _, (pGroup 2).finite hQ, f, hf⟩

end ProCGroups.FreeProC
