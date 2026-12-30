/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.DirectSystems.SubgroupUnions
public import Nyll.ProCGroups.Abelian.RationalCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.GroupTheory.Torsion

/-!
# The cyclic levels of the Prüfer group

We use the same Prüfer group as in the character theory of the p-adic
integers, the p-primary component of the rational circle. Its level of
exponent `p ^ n` identifies with the complex roots of unity of that order.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.DirectSystems

open Duality

variable (p : ℕ)

/-- The tower of subgroups killed by successive powers of `p`. -/
def pruferLevels : ℕ →o AddSubgroup (Additive (CommGroup.primaryComponent RationalCircle p)) where
  toFun n := Subgroup.toAddSubgroup (powMonoidHom (p ^ n)).ker
  monotone' n m h := by
    intro x hx
    exact orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_iff_pow_eq_one.mpr (show x.toMul ^ p ^ n = 1 from hx)).trans
        (pow_dvd_pow p h))

/-- Each element of the Prüfer group belongs to a cyclic level. -/
theorem isDirectLimit_pruferLevels :
    IsDirectLimit (inclusion (pruferLevels p)) (fun n ↦ (pruferLevels p n).subtype) := by
  apply isDirectLimit_of_cover
  intro x
  obtain ⟨n, hn⟩ := CommGroup.mem_primaryComponent.mp x.toMul.property
  exact ⟨n, (Subtype.ext hn : x.toMul ^ p ^ n = 1)⟩

/-- At a fixed level, include in the circle, recording the root condition. -/
def pruferRootMap (n : ℕ) :
    pruferLevels p n →+ Additive (rootsOfUnity (p ^ n) Circle) where
  toFun x := Additive.ofMul ⟨rationalInclusion.toMonoidHom.toHomUnits x.val.toMul.val, by
    apply (mem_rootsOfUnity' _ _).mpr
    change rationalInclusion x.val.toMul.val ^ p ^ n = 1
    have h : x.val.toMul ^ p ^ n = 1 := x.property
    rw [← map_pow, show x.val.toMul.val ^ p ^ n = 1 from congrArg Subtype.val h, map_one]⟩
  map_zero' := Additive.toMul.injective (Subtype.ext (Units.ext (map_one rationalInclusion)))
  map_add' x y := Additive.toMul.injective
    (Subtype.ext (Units.ext (map_mul rationalInclusion x.val.toMul.val y.val.toMul.val)))

variable [Fact p.Prime]

/-- Every complex root of p-power order comes from a unique point at the
corresponding level of the rational circle. -/
theorem bijective_pruferRootMap (n : ℕ) : Function.Bijective (pruferRootMap p n) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply Additive.toMul.injective
    apply Subtype.ext
    apply rationalInclusion_injective
    exact congrArg (fun a : Additive (rootsOfUnity (p ^ n) Circle) ↦
      (a.toMul.val : Circle)) h
  · intro z
    have hz := (mem_rootsOfUnity' _ _).mp z.toMul.property
    obtain ⟨x, hx⟩ := mem_range_rationalInclusion_iff.mpr
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ n, pow_pos (Fact.out : p.Prime).pos _, hz⟩)
    change rationalInclusion x = (z.toMul.val : Circle) at hx
    have hx' : x ^ p ^ n = 1 := by
      apply rationalInclusion_injective
      rw [map_pow, hx, hz, map_one]
    let y : CommGroup.primaryComponent RationalCircle p :=
      ⟨x, CommGroup.mem_primaryComponent.mpr ⟨n, hx'⟩⟩
    exact ⟨⟨Additive.ofMul y, (Subtype.ext hx' : y ^ p ^ n = 1)⟩,
      Additive.toMul.injective (Subtype.ext (Units.ext hx))⟩

/-- In particular the level is cyclic of order `p ^ n`. -/
def pruferLevelEquiv (n : ℕ) : ZMod (p ^ n) ≃+ pruferLevels p n :=
  (AddEquiv.ofBijective (ZMod.rootsOfUnityAddChar (p ^ n)).toAddMonoidHom
    (by exact bijective_rootsOfUnityAddChar (p ^ n))).trans
    (AddEquiv.ofBijective (pruferRootMap p n) (bijective_pruferRootMap p n)).symm

end ProCGroups.DirectSystems
