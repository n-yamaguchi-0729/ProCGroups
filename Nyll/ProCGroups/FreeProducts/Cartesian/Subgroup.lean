/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProducts.Cartesian.Projection

/-!
# The cartesian subgroup and its canonical commutators

We use the commutator convention of Ribes–Zalesskii, Theorem 9.1.6.
The two coordinate axes map to the basepoint of the pointed space.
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

/-- The cartesian subgroup of a binary free product, relative to
the specified factor maps. -/
def cartesianSubgroup : Subgroup F :=
  (hF.cartesianProjection hA hB).toMonoidHom.ker

omit [IsTopologicalGroup F] in
/-- An element belongs to the cartesian subgroup exactly when
both of its components vanish. -/
theorem mem_cartesianSubgroup {g : F} :
    g ∈ hF.cartesianSubgroup hA hB ↔ hF.cartesianProjection hA hB g = 1 := Iff.rfl

/-- The cartesian subgroup is normal. -/
instance cartesianSubgroup_normal : (hF.cartesianSubgroup hA hB).Normal :=
  MonoidHom.normal_ker _

omit [IsTopologicalGroup F] in
/-- The cartesian subgroup is closed. -/
theorem isClosed_cartesianSubgroup : IsClosed (hF.cartesianSubgroup hA hB : Set F) :=
  ContinuousMonoidHom.isClosed_ker _

/-- The cartesian subgroup is compact with its induced topology. -/
instance cartesianSubgroup_compact : CompactSpace (hF.cartesianSubgroup hA hB) :=
  isCompact_iff_compactSpace.mp (hF.isClosed_cartesianSubgroup hA hB).isCompact

omit [IsTopologicalGroup F] in
/-- A subgroup-closed class passes to the cartesian subgroup. -/
theorem hasBasis_cartesianSubgroup (hC : C.SubgroupClosed) :
    HasOpenNormalBasisInClass C (hF.cartesianSubgroup hA hB) :=
  hF.hasOpenNormalBasisInClass.of_isClosed_subgroup C.isomClosed hC _
    (hF.isClosed_cartesianSubgroup hA hB)

/-- The canonical commutator `a⁻¹ b⁻¹ a b`, valued in the cartesian
subgroup. -/
def cartesianLetter (p : A × B) : hF.cartesianSubgroup hA hB :=
  ⟨(i p.1)⁻¹ * (j p.2)⁻¹ * i p.1 * j p.2, by
    rw [hF.mem_cartesianSubgroup, map_mul, map_mul, map_mul, map_inv, map_inv,
      hF.cartesianProjection_left, hF.cartesianProjection_right]
    ext <;> simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, Prod.fst_one,
      Prod.snd_one, inv_one, one_mul, mul_one, inv_mul_cancel]⟩

/-- The commutator map is continuous. -/
theorem continuous_cartesianLetter : Continuous (hF.cartesianLetter hA hB) :=
  ((((i.continuous.comp continuous_fst).inv.mul (j.continuous.comp continuous_snd).inv).mul
    (i.continuous.comp continuous_fst)).mul (j.continuous.comp continuous_snd)).subtype_mk _

omit [IsTopologicalGroup F] in
/-- The right axis maps to the basepoint. -/
theorem cartesianLetter_one_left (b : B) : hF.cartesianLetter hA hB (1, b) = 1 := by
  apply Subtype.ext
  change (i 1)⁻¹ * (j b)⁻¹ * i 1 * j b = 1
  rw [map_one, inv_one, one_mul, mul_one, inv_mul_cancel]

omit [IsTopologicalGroup F] in
/-- The left axis maps to the basepoint. -/
theorem cartesianLetter_one_right (a : A) : hF.cartesianLetter hA hB (a, 1) = 1 := by
  apply Subtype.ext
  change (i a)⁻¹ * (j 1)⁻¹ * i a * j 1 = 1
  rw [map_one, inv_one, mul_one, mul_one, inv_mul_cancel]

end

end ProCGroups.FreeProducts.IsFreeProCProduct
