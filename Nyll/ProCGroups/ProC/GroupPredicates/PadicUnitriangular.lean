/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.GroupPredicates.UnitriangularOrder
public import Nyll.ProCGroups.ProC.GroupPredicates.UnitriangularMaps
public import Nyll.ProCGroups.ProC.GroupPredicates.PadicGeneralLinear
public import Nyll.ProCGroups.ProC.Subgroups.Products
public import Nyll.ProCGroups.ProC.InverseLimits.Characterizations
public import Nyll.ProCGroups.FiniteGroups.PGroupFormation

/-!
# Upper unitriangular groups over the p-adic integers

The reduction maps onto the finite unitriangular groups over the
residue rings are separating. The finite groups have p-power order,
so the p-adic group is pro-p.
-/

@[expose] public section

namespace ProCGroups.upperUnitriangular

open ProC GeneralLinear FiniteGroupClass

universe u

variable (n : Type u) [Fintype n] [LinearOrder n]

/-- The unitriangular subgroup of a profinite linear group is compact. -/
scoped instance compactSpace {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [CompactSpace R] [T2Space R] :
    CompactSpace (upperUnitriangular n R) :=
  (isClosed n R).isClosedEmbedding_subtypeVal.compactSpace

variable (p : ℕ) [Fact p.Prime]

/-- Entrywise reduction of unitriangular matrices. -/
noncomputable def reduce (m : ℕ) :
    upperUnitriangular n ℤ_[p] →ₜ* upperUnitriangular n (ZMod (p ^ m)) :=
  ⟨map n (PadicInt.toZModPow m), continuous_map n _ (PadicInt.continuous_toZModPow m)⟩

/-- Each finite unitriangular matrix lifts to the p-adic group. -/
theorem reduce_surjective (m : ℕ) : Function.Surjective (reduce n p m) := by
  apply map_surjective
  intro a
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective a
  exact ⟨(z : ℤ_[p]), map_intCast _ _⟩

/-- Reduction at all precisions separates points. -/
theorem eq_one_of_forall_reduce {A : upperUnitriangular n ℤ_[p]}
    (h : ∀ m, reduce n p m A = 1) : A = 1 :=
  Subtype.ext (eq_one_of_forall_padicReduction n p fun m ↦ congrArg Subtype.val (h m))

/-- **Ribes–Zalesskii, Example 2.1.6(4).** The p-adic upper unitriangular
group is pro-p in every finite dimension. -/
theorem hasPGroupOpenNormalBasis : HasPGroupOpenNormalBasis p (upperUnitriangular n ℤ_[p]) := by
  let H (i : ULift.{u} ℕ) := upperUnitriangular n (ZMod (p ^ i.down))
  let f : upperUnitriangular n ℤ_[p] →* ∀ i, H i :=
    MonoidHom.pi fun i ↦ (reduce n p i.down).toMonoidHom
  have hi : Function.Injective f := (injective_iff_map_eq_one _).mpr fun _ h ↦
    eq_one_of_forall_reduce n p fun m ↦ congrFun h (ULift.up m)
  refine HasOpenNormalBasisInClass.of_subdirectProduct f
    (continuous_pi fun i ↦ (reduce n p i.down).continuous) hi
    (fun i ↦ reduce_surjective n p i.down) (pGroup_formation p) ?_
  intro i
  exact HasOpenNormalBasisInClass.of_finite_discrete (pGroup_formation p).quotientClosed
    ⟨inferInstance, isPGroup_of_card n (Nat.card_zmod (p ^ i.down))⟩

/-- The group therefore has a presentation by a surjective inverse system
of finite p-groups. -/
theorem hasProPPresentation : HasProCPresentation (pGroup p) (upperUnitriangular n ℤ_[p]) :=
  (hasProCPresentation_iff_basis (pGroup_formation p)).mpr (hasPGroupOpenNormalBasis n p)

end ProCGroups.upperUnitriangular
