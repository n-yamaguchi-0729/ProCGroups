/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProducts.Cartesian.Projection

/-!
# Functoriality of binary free products

Maps of both factors induce a homomorphism of free products.
The canonical projections to the corresponding direct products
form a commutative square.
-/

@[expose] public section

namespace ProCGroups.FreeProducts.IsFreeProCProduct

open ProC

universe u

variable {C : FiniteGroupClass.{u}}
    {A : Type u} [Group A] [TopologicalSpace A]
    {B : Type u} [Group B] [TopologicalSpace B]
    {F : Type u} [Group F] [TopologicalSpace F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {i : A →ₜ* F} {j : B →ₜ* F} (hF : IsFreeProCProduct (C := C) i j)
    {X : Type u} [Group X] [TopologicalSpace X]
    {Y : Type u} [Group Y] [TopologicalSpace Y]
    {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    {k : X →ₜ* P} {l : Y →ₜ* P} (hP : IsFreeProCProduct (C := C) k l)
    (f : A →ₜ* X) (g : B →ₜ* Y)

/-- The map of free products induced by the two factor maps. -/
noncomputable def mapFactors : F →ₜ* P :=
  hF.lift hP.hasOpenNormalBasisInClass (k.comp f) (l.comp g)

/-- The induced map on a left letter. -/
theorem mapFactors_left (a : A) : hF.mapFactors hP f g (i a) = k (f a) :=
  DFunLike.congr_fun (hF.lift_left hP.hasOpenNormalBasisInClass (k.comp f) (l.comp g)) a

/-- The induced map on a right letter. -/
theorem mapFactors_right (b : B) : hF.mapFactors hP f g (j b) = l (g b) :=
  DFunLike.congr_fun (hF.lift_right hP.hasOpenNormalBasisInClass (k.comp f) (l.comp g)) b

variable
    [IsTopologicalGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    [IsTopologicalGroup B] [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    [IsTopologicalGroup X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    [IsTopologicalGroup Y] [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y]
    (hA : HasOpenNormalBasisInClass C A) (hB : HasOpenNormalBasisInClass C B)
    (hX : HasOpenNormalBasisInClass C X) (hY : HasOpenNormalBasisInClass C Y)

/-- The canonical projection is natural in maps of both factors. -/
theorem cartesianProjection_mapFactors (z : F) :
    hP.cartesianProjection hX hY (hF.mapFactors hP f g z) =
      (f.prodMap g) (hF.cartesianProjection hA hB z) := by
  let L := (hP.cartesianProjection hX hY).comp (hF.mapFactors hP f g)
  let R := (f.prodMap g).comp (hF.cartesianProjection hA hB)
  have ha (a : A) : L (i a) = R (i a) := by
    change hP.cartesianProjection hX hY (hF.mapFactors hP f g (i a)) =
      (f.prodMap g) (hF.cartesianProjection hA hB (i a))
    rw [mapFactors_left, cartesianProjection_left, cartesianProjection_left]
    exact Prod.ext rfl (map_one g).symm
  have hb (b : B) : L (j b) = R (j b) := by
    change hP.cartesianProjection hX hY (hF.mapFactors hP f g (j b)) =
      (f.prodMap g) (hF.cartesianProjection hA hB (j b))
    rw [mapFactors_right, cartesianProjection_right, cartesianProjection_right]
    exact Prod.ext (map_one f).symm rfl
  have he {Q : Type u} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
      [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
      (hQ : HasOpenNormalBasisInClass C Q) (π : X × Y →ₜ* Q) : π.comp L = π.comp R :=
    hF.hom_ext hQ (by ext a; exact congrArg π (ha a)) (by ext b; exact congrArg π (hb b))
  exact Prod.ext (DFunLike.congr_fun (he hX (ContinuousMonoidHom.fst X Y)) z)
    (DFunLike.congr_fun (he hY (ContinuousMonoidHom.snd X Y)) z)

end ProCGroups.FreeProducts.IsFreeProCProduct
