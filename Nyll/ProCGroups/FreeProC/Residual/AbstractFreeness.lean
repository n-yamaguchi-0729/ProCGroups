/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Connected.Separation
public import Nyll.ProCGroups.FreeProC.Residual.FiniteAgreement
public import Nyll.ProCGroups.FreeProC.Residual.NontrivialQuotient
public import Nyll.ProCGroups.FreeProC.Converging.NontrivialBasis

/-!
# Abstract freeness for extension-closed formations

When the free pro-`C` group is nontrivial, its own finite quotients
supply the rank bound needed for residuality. This works even if
the formation has no nontrivial cyclic members.
-/

@[expose] public section

namespace ProCGroups.FreeProC.IsEpimorphicallyPointedFreeProCGroupOn

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u} [TopologicalSpace X] {x₀ : X}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyPointedFreeProCGroupOn (C := C) X x₀ F ι)

include hι in
/-- Abstract freeness of the non-basepoint letters of a nontrivial
pointed free group, for every extension-closed formation. -/
theorem injective_lift_of_extensionClosed [T1Space X] [ZeroDimensionalSpace X]
    [Nontrivial F] (hC : C.Formation) (hE : C.ExtensionClosed) :
    Function.Injective (FreeGroup.lift (fun x : {x : X // x ≠ x₀} ↦ ι x.val)) := by
  let e := Function.Embedding.subtype (fun x : X ↦ x ≠ x₀)
  have hg : TopologicallyGenerates (Set.range (ι ∘ e)) := by
    apply topologicallyGenerates_insert_one_iff.mp
    apply topologicallyGenerates_mono hι.generates_range
    rintro _ ⟨x, rfl⟩
    by_cases hx : x = x₀
    · exact Or.inl ((congrArg ι hx).trans hι.map_base)
    · exact Or.inr ⟨⟨x, hx⟩, rfl⟩
  exact hι.injective_lift_of_residually e (fun y ↦ y.property) hC
    (residually_of_nontrivial_proC hC hι.hasOpenNormalBasisInClass _ hg hE)

end ProCGroups.FreeProC.IsEpimorphicallyPointedFreeProCGroupOn

namespace ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X F ι)

include hι in
/-- A converging free family embeds its free abstract group if the
latter is residually `C`, without assumptions on other ranks. -/
theorem injective_lift_of_residually (hC : C.Formation)
    (hr : hC.quotients.IsResiduallyC (G := FreeGroup X)) :
    Function.Injective (FreeGroup.lift ι) := by
  let : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  let e : X ↪ OnePoint X := ⟨OnePoint.some, OnePoint.coe_injective⟩
  exact hι.onePoint.injective_lift_of_residually e OnePoint.coe_ne_infty hC hr

include hι in
/-- The basis of a nontrivial free group for an extension-closed
formation freely generates its abstract subgroup. -/
theorem injective_lift_of_extensionClosed [Nontrivial F]
    (hC : C.Formation) (hE : C.ExtensionClosed) :
    Function.Injective (FreeGroup.lift ι) :=
  hι.injective_lift_of_residually hC
    (residually_of_nontrivial_proC hC hι.hasOpenNormalBasisInClass ι hι.generates_range hE)

end ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet
