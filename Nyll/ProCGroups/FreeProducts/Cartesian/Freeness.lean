/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProducts.Cartesian.Extension
public import Nyll.ProCGroups.FreeProC.Pointed.FiniteLifting

/-!
# Freeness of the cartesian subgroup

The pointed basis is the actual subspace of mixed commutators in the
kernel, with the identity as distinguished point. The argument uses
the wreath product realization and applies to infinite profinite
factors directly.
-/

@[expose] public section

namespace ProCGroups.FreeProducts.IsFreeProCProduct

open ProC Generation

universe u

variable {C : FiniteGroupClass.{u}}
    {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {i : A →ₜ* F} {j : B →ₜ* F} (hF : IsFreeProCProduct (C := C) i j)
    (hA : HasOpenNormalBasisInClass C A) (hB : HasOpenNormalBasisInClass C B)

open FreeProC

/-- **Ribes–Zalesskii, Theorem 9.1.6.** The kernel of the projection
from the free pro-`C` product to the direct product is free pro-`C`
on the pointed profinite space of mixed commutators `a⁻¹ b⁻¹ a b`. -/
theorem cartesianSubgroup_pointedFree (hC : C.Variety) (he : C.ExtensionClosed) :
    IsEpimorphicallyPointedFreeProCGroupOn (C := C)
      (hF.cartesianBasis hA hB) (hF.cartesianBase hA hB)
      (hF.cartesianSubgroup hA hB) Subtype.val := by
  have hm := (hC.fullFormation he).melnikovFormation
  apply IsEpimorphicallyPointedFreeProCGroupOn.of_finite_lifts hm.formation
    (hF.hasBasis_cartesianSubgroup hA hB hC.subgroupClosed)
    continuous_subtypeVal rfl (hF.generates_cartesianInclusion hA hB hC)
  intro Q _ _ _ hQ φ hc hb _
  let e : A × B → hF.cartesianBasis hA hB := Set.rangeFactorization
    (hF.cartesianLetter hA hB)
  have hl (a) : e (a, 1) = hF.cartesianBase hA hB :=
    Subtype.ext (hF.cartesianLetter_one_right hA hB a)
  have hr (b) : e (1, b) = hF.cartesianBase hA hB :=
    Subtype.ext (hF.cartesianLetter_one_left hA hB b)
  obtain ⟨f, hf⟩ := hF.exists_cartesian_lift_of_axes hA hB hm hQ (φ ∘ e)
    (hc.comp (hF.continuous_cartesianLetter hA hB).rangeFactorization)
    (fun a ↦ (congrArg φ (hl a)).trans hb) (fun b ↦ (congrArg φ (hr b)).trans hb)
  refine ⟨f, ?_⟩
  intro x
  obtain ⟨z, rfl⟩ := (show Function.Surjective e from Set.rangeFactorization_surjective) x
  exact hf z

end ProCGroups.FreeProducts.IsFreeProCProduct
