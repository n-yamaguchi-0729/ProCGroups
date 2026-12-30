/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProducts.Embeddings.Functoriality
public import Nyll.ProCGroups.FreeProducts.Cartesian.Subgroup

/-!
# The induced map of cartesian subgroups

For injections of factors, the source cartesian subgroup is the
entire preimage of the target cartesian subgroup. The map carries
each mixed commutator to the corresponding mixed commutator.
-/

@[expose] public section

namespace ProCGroups.FreeProducts.IsFreeProCProduct

open ProC

universe u

variable {C : FiniteGroupClass.{u}}
    {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {i : A →ₜ* F} {j : B →ₜ* F} (hF : IsFreeProCProduct (C := C) i j)
    {X : Type u} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    {Y : Type u} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y]
    {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    {k : X →ₜ* P} {l : Y →ₜ* P} (hP : IsFreeProCProduct (C := C) k l)
    (f : A →ₜ* X) (g : B →ₜ* Y)
    (hA : HasOpenNormalBasisInClass C A) (hB : HasOpenNormalBasisInClass C B)
    (hX : HasOpenNormalBasisInClass C X) (hY : HasOpenNormalBasisInClass C Y)

omit [IsTopologicalGroup F] in
/-- The natural map preserves the cartesian subgroup. -/
theorem mapFactors_mem_cartesianSubgroup {z : F} (hz : z ∈ hF.cartesianSubgroup hA hB) :
    hF.mapFactors hP f g z ∈ hP.cartesianSubgroup hX hY := by
  rw [mem_cartesianSubgroup, hF.cartesianProjection_mapFactors hP f g hA hB hX hY,
    (hF.mem_cartesianSubgroup hA hB).mp hz, map_one]

omit [IsTopologicalGroup F] in
/-- With injective factor maps, membership in the cartesian subgroup
can be tested in the target. -/
theorem mapFactors_mem_cartesianSubgroup_iff (hf : Function.Injective f)
    (hg : Function.Injective g) (z : F) :
    hF.mapFactors hP f g z ∈ hP.cartesianSubgroup hX hY ↔ z ∈ hF.cartesianSubgroup hA hB := by
  rw [mem_cartesianSubgroup, mem_cartesianSubgroup,
    hF.cartesianProjection_mapFactors hP f g hA hB hX hY]
  exact map_eq_one_iff (f.prodMap g) (hf.prodMap hg)

/-- The natural homomorphism between the cartesian subgroups. -/
noncomputable def mapCartesian :
    hF.cartesianSubgroup hA hB →ₜ* hP.cartesianSubgroup hX hY where
  toFun z := ⟨hF.mapFactors hP f g z.val,
    hF.mapFactors_mem_cartesianSubgroup hP f g hA hB hX hY z.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' z w := Subtype.ext (map_mul _ z.val w.val)
  continuous_toFun := ((hF.mapFactors hP f g).continuous.comp continuous_subtypeVal).subtype_mk _

omit [IsTopologicalGroup F] in
/-- On underlying elements, this is the induced free product map. -/
theorem mapCartesian_val (z : hF.cartesianSubgroup hA hB) :
    (hF.mapCartesian hP f g hA hB hX hY z).val = hF.mapFactors hP f g z.val := rfl

omit [IsTopologicalGroup F] in
/-- The mixed commutator map commutes with the induced map. -/
theorem mapCartesian_cartesianLetter (z : A × B) :
    hF.mapCartesian hP f g hA hB hX hY (hF.cartesianLetter hA hB z) =
      hP.cartesianLetter hX hY (f z.1, g z.2) := by
  apply Subtype.ext
  change hF.mapFactors hP f g ((i z.1)⁻¹ * (j z.2)⁻¹ * i z.1 * j z.2) =
    (k (f z.1))⁻¹ * (l (g z.2))⁻¹ * k (f z.1) * l (g z.2)
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, mapFactors_left, mapFactors_right]

end ProCGroups.FreeProducts.IsFreeProCProduct
