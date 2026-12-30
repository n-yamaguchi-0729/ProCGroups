/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProducts.UniversalProperty
public import Nyll.ProCGroups.FreeProducts.Cartesian.WreathCoordinates

/-!
# Extending a twist from one free factor

The two wreath product valued maps have the same prescribed right
projection as an ambient homomorphism. Uniqueness guarantees that
their common extension still has this right projection.
-/

@[expose] public section

namespace ProCGroups.FreeProducts.IsFreeProCProduct

open ProC Generation

universe u

variable {C : FiniteGroupClass.{u}}
    {A B : Type u} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {i : A →ₜ* F} {j : B →ₜ* F} (hF : IsFreeProCProduct (C := C) i j)

open WreathProducts

variable {Q : Type u} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    {R : Type u} [Group R] [TopologicalSpace R] [DiscreteTopology R] [Finite R]

include hF in
omit [IsTopologicalGroup F] in
/-- Twist the map on one factor and leave the other untwisted,
without changing the prescribed quotient on the whole group. -/
theorem exists_twisted_lift (hC : C.MelnikovFormation)
    (hQ : HasOpenNormalBasisInClass C Q) (hR : HasOpenNormalBasisInClass C R)
    (q : F →ₜ* R) (t : R → Q) :
    ∃ ψ : F →ₜ* PermutationalWreathProduct Q R R,
      (∀ g, (ψ g).right = q g) ∧
      (∀ a, ψ (i a) = twistedSection t (q (i a))) ∧
      (∀ b, ψ (j b) = SemidirectProduct.inr (q (j b))) := by
  let W := PermutationalWreathProduct Q R R
  have hw : HasOpenNormalBasisInClass C W :=
    hasOpenNormalBasisInClass_permutationalWreathProduct hC.formation C.isomClosed
      hC.extensionClosed hQ hR
  let u := (twistedSection t).comp (q.comp i)
  let v : B →ₜ* W := permutationalWreathProductInrContinuousHom.comp (q.comp j)
  let ψ := hF.lift hw u v
  have hl (a) : ψ (i a) = twistedSection t (q (i a)) :=
    DFunLike.congr_fun (hF.lift_left hw u v) a
  have hr (b) : ψ (j b) = SemidirectProduct.inr (q (j b)) :=
    DFunLike.congr_fun (hF.lift_right hw u v) b
  let π : W →ₜ* R := permutationalWreathProductRightContinuousHom
  have he : π.comp ψ = q := by
    apply hF.hom_ext hR
    · ext a
      exact congrArg π (hl a)
    · ext b
      exact congrArg π (hr b)
  exact ⟨ψ, DFunLike.congr_fun he, hl, hr⟩

end ProCGroups.FreeProducts.IsFreeProCProduct
