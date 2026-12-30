/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProducts.Cartesian.Subgroup
public import Mathlib.Tactic.Group

/-!
# Reducing words to the cartesian subgroup

Removing the two-letter representative of the projection gives a
continuous retraction of spaces. Appending a right letter leaves
the remainder unchanged, and a left letter contributes a difference
of two canonical commutators.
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

/-- Remove the chosen representative of the image in the direct
product. -/
def cartesianRemainder (g : F) : hF.cartesianSubgroup hA hB :=
  let p := hF.cartesianProjection hA hB g
  ⟨g * (i p.1 * j p.2)⁻¹, by
    rw [hF.mem_cartesianSubgroup, map_mul, map_inv, hF.cartesianProjection_mul]
    exact mul_inv_cancel _⟩

/-- The remainder is a continuous function of the ambient element. -/
theorem continuous_cartesianRemainder : Continuous (hF.cartesianRemainder hA hB) := by
  have hq := (hF.cartesianProjection hA hB).continuous
  exact (continuous_id.mul ((i.continuous.comp hq.fst).mul (j.continuous.comp hq.snd)).inv
    ).subtype_mk _

omit [IsTopologicalGroup F] in
/-- The remainder operation fixes the kernel pointwise. -/
theorem cartesianRemainder_subgroup (g : hF.cartesianSubgroup hA hB) :
    hF.cartesianRemainder hA hB g = g := by
  apply Subtype.ext
  simp only [cartesianRemainder, (hF.mem_cartesianSubgroup hA hB).mp g.property,
    Prod.fst_one, Prod.snd_one, map_one, mul_one, inv_one]

omit [IsTopologicalGroup F] in
/-- Appending a letter of the right factor only affects the coset
representative. -/
theorem cartesianRemainder_mul_right (g : F) (b : B) :
    hF.cartesianRemainder hA hB (g * j b) = hF.cartesianRemainder hA hB g := by
  apply Subtype.ext
  simp only [cartesianRemainder, map_mul, hF.cartesianProjection_right,
    Prod.fst_mul, Prod.snd_mul, mul_one]
  group

omit [IsTopologicalGroup F] in
/-- Appending a letter on the left factor changes the remainder by
two canonical letters of the cartesian subgroup. -/
theorem cartesianRemainder_mul_left (g : F) (a : A) :
    let p := hF.cartesianProjection hA hB g
    hF.cartesianRemainder hA hB (g * i a) =
      hF.cartesianRemainder hA hB g * hF.cartesianLetter hA hB (p.1⁻¹, p.2⁻¹) *
        (hF.cartesianLetter hA hB ((p.1 * a)⁻¹, p.2⁻¹))⁻¹ := by
  apply Subtype.ext
  simp only [cartesianRemainder, Subgroup.coe_mul, Subgroup.coe_inv, cartesianLetter,
    map_mul, hF.cartesianProjection_left, Prod.fst_mul, Prod.snd_mul, mul_one, map_inv, inv_inv]
  group

end

end ProCGroups.FreeProducts.IsFreeProCProduct
