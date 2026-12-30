/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProducts.UniversalProperty
public import Nyll.ProCGroups.ProC.Subgroups.Closed

/-!
# The canonical projection to the product of the two factors

Pair the retractions supplied by the universal property. The
projection has a continuous section, given by a word of length two.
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

noncomputable section

/-- The canonical homomorphism from the free product to the direct
product of its two factors. -/
def cartesianProjection : F →ₜ* A × B :=
  (hF.lift hA (ContinuousMonoidHom.id A) 1).prod
    (hF.lift hB 1 (ContinuousMonoidHom.id B))

omit [IsTopologicalGroup F] in
/-- Projection of a letter of the first factor. -/
theorem cartesianProjection_left (a : A) :
    hF.cartesianProjection hA hB (i a) = (a, 1) :=
  Prod.ext (DFunLike.congr_fun (hF.lift_left hA (ContinuousMonoidHom.id A) 1) a)
    (DFunLike.congr_fun (hF.lift_left hB 1 (ContinuousMonoidHom.id B)) a)

omit [IsTopologicalGroup F] in
/-- Projection of a letter of the second factor. -/
theorem cartesianProjection_right (b : B) :
    hF.cartesianProjection hA hB (j b) = (1, b) :=
  Prod.ext (DFunLike.congr_fun (hF.lift_right hA (ContinuousMonoidHom.id A) 1) b)
    (DFunLike.congr_fun (hF.lift_right hB 1 (ContinuousMonoidHom.id B)) b)

omit [IsTopologicalGroup F] in
/-- Multiplying a left and a right letter gives a section of the
cartesian projection. -/
theorem cartesianProjection_mul (a : A) (b : B) :
    hF.cartesianProjection hA hB (i a * j b) = (a, b) := by
  rw [map_mul, hF.cartesianProjection_left, hF.cartesianProjection_right]
  exact Prod.ext (mul_one a) (one_mul b)

omit [IsTopologicalGroup F] in
/-- The cartesian projection is surjective. -/
theorem cartesianProjection_surjective :
    Function.Surjective (hF.cartesianProjection hA hB) :=
  fun z ↦ ⟨_, hF.cartesianProjection_mul hA hB z.1 z.2⟩

include hF hA in
omit [IsTopologicalGroup F]
    [IsTopologicalGroup B] [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B] in
/-- The left inclusion is injective by retraction. -/
theorem injective_left : Function.Injective i :=
  Function.LeftInverse.injective (g := hF.lift hA (ContinuousMonoidHom.id A) 1)
    (fun a ↦ DFunLike.congr_fun (hF.lift_left hA (ContinuousMonoidHom.id A) 1) a)

include hF hB in
omit [IsTopologicalGroup F]
    [IsTopologicalGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A] in
/-- The right inclusion is injective by retraction. -/
theorem injective_right : Function.Injective j :=
  Function.LeftInverse.injective (g := hF.lift hB 1 (ContinuousMonoidHom.id B))
    (fun b ↦ DFunLike.congr_fun (hF.lift_right hB 1 (ContinuousMonoidHom.id B)) b)

include hF hA hB in
/-- The direct product is a pro-`C` quotient of the free product. -/
theorem hasBasis_product (hC : C.Formation) : HasOpenNormalBasisInClass C (A × B) :=
  hF.hasOpenNormalBasisInClass.of_surjective hC _ (hF.cartesianProjection_surjective hA hB)

end

end ProCGroups.FreeProducts.IsFreeProCProduct
