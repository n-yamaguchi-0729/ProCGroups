/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FirstAbelianCovers
public import Nyll.ProCGroups.Topologies.QuotientMaps
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups

/-!
# Functoriality of the full first arithmetic quotient

A continuous map carrying the original geometric subgroup into the target
geometric subgroup carries their closed commutators into one another. The
resulting map of first quotients retains the original representatives. No
surjectivity or containment of the target geometric group is required.
-/

@[expose] public section

namespace ProCGroups.Abelian

variable {P Q : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  (D : Subgroup P) (E : Subgroup Q) [D.Normal] [E.Normal]
  (f : P →ₜ* Q) (hf : D ≤ E.comap f.toMonoidHom)

/-- A continuous map preserving the specified geometric subgroups induces
an actual map of their first arithmetic quotients. -/
def arithmeticFirstMap : ArithmeticFirstQuotient D →ₜ* ArithmeticFirstQuotient E :=
  QuotientGroup.mapContinuousMonoidHom
    (N := arithmeticFirstKernel D) (M := arithmeticFirstKernel E) f (by
    let fD : D →ₜ* E :=
      { toFun := fun x => ⟨f x.val, hf x.property⟩
        map_one' := Subtype.ext f.map_one
        map_mul' x y := Subtype.ext (f.map_mul x.val y.val)
        continuous_toFun := (f.continuous_toFun.comp continuous_subtypeVal).subtype_mk _ }
    rintro z ⟨d, hd, rfl⟩
    exact ⟨fD d, Subgroup.closedCommutator_map_le fD ⟨d, hd, rfl⟩, rfl⟩)

/-- The induced first map uses the same original group element. -/
@[simp] theorem arithmeticFirstMap_apply_mk (z : P) :
    arithmeticFirstMap D E f hf (arithmeticFirstMk D z) = arithmeticFirstMk E (f z) := rfl

end ProCGroups.Abelian
