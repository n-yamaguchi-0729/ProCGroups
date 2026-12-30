/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.SubmoduleQuotientLimit
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Basic.OpenIdeals
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Finite quotient rings at open two-sided ideals

Using linear topologies on both sides gives a basis of two-sided ideals even for
noncommutative rings. These ideals index the surjective inverse system of finite
rings in Ribes–Zalesskii, Proposition 5.1.2.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

open ProCGroups.InverseSystems
open scoped Topology

variable (R : Type*) [Ring R] [TopologicalSpace R]

/-- The open two-sided ideals ordered by reverse inclusion. -/
abbrev OpenIdealIndex := {I : TwoSidedIdeal R // IsOpen (I : Set R)}ᵒᵈ

/-- The underlying family of left ideals, used to form quotient modules. -/
abbrev openIdealFamily (i : OpenIdealIndex R) : Ideal R :=
  TwoSidedIdeal.asIdeal (OrderDual.ofDual i).val

/-- Intersections give common refinements of open two-sided ideals. -/
theorem openIdealIndex_directed : Directed (· ≤ ·) (id : OpenIdealIndex R → _) := by
  intro i j
  let I := OrderDual.ofDual i
  let J := OrderDual.ofDual j
  let K : OpenIdealIndex R :=
    OrderDual.toDual ⟨I.val ⊓ J.val, I.property.inter J.property⟩
  exact ⟨K, (inf_le_left : I.val ⊓ J.val ≤ I.val), (inf_le_right : I.val ⊓ J.val ≤ J.val)⟩

/-- Refinement of a quotient corresponds to passing to a smaller ideal. -/
theorem openIdealFamily_antitone : Antitone (openIdealFamily R) :=
  fun _ _ h ↦ TwoSidedIdeal.asIdeal.monotone h

/-- The inverse system of ring quotients by open two-sided ideals. -/
abbrev openIdealSystem :=
  submoduleQuotientSystem (openIdealFamily R) (openIdealFamily_antitone R)

instance : IsRingSystem (openIdealSystem R) where
  map_zero h := map_zero (Ideal.Quotient.factor (openIdealFamily_antitone R h))
  map_one h := map_one (Ideal.Quotient.factor (openIdealFamily_antitone R h))
  map_add h := map_add (Ideal.Quotient.factor (openIdealFamily_antitone R h))
  map_mul h := map_mul (Ideal.Quotient.factor (openIdealFamily_antitone R h))

/-- Every ring transition is surjective. -/
theorem openIdealSystem_surjective {i j : OpenIdealIndex R} (h : i ≤ j) :
    Function.Surjective ((openIdealSystem R).map h) :=
  submoduleQuotientSystem_surjective _ _ h

variable [IsTopologicalRing R] [CompactSpace R]

/-- Each open ring quotient is finite and discrete. -/
theorem openIdealSystem_finite_discrete (i : OpenIdealIndex R) :
    Finite ((openIdealSystem R).X i) ∧ DiscreteTopology ((openIdealSystem R).X i) :=
  submoduleQuotientSystem_finite_discrete (openIdealFamily R) (openIdealFamily_antitone R)
    (fun j ↦ (OrderDual.ofDual j).property) i

/-- A compact Hausdorff totally disconnected ring has a basis of open two-sided
ideals (Ribes–Zalesskii, Proposition 5.1.2(c) to (d)). -/
theorem profiniteRing_hasBasis_openTwoSidedIdeal [T2Space R] [TotallyDisconnectedSpace R] :
    (𝓝 (0 : R)).HasBasis (fun I : TwoSidedIdeal R ↦ IsOpen (I : Set R))
      (fun I ↦ (I : Set R)) := by
  have : IsLinearTopology R R := profiniteRing_isLinearTopology R
  have : IsLinearTopology Rᵐᵒᵖ R := profiniteModule_isLinearTopology Rᵐᵒᵖ R
  exact IsLinearTopology.hasBasis_open_twoSidedIdeal

end CompletedGroupAlgebra
