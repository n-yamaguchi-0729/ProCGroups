/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.ProCGroups.Abelian.TopologicalAbelianizationFunctoriality
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
public import Nyll.ProCGroups.Topologies.QuotientMaps
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups

/-!
# The actual geometric kernel of the first arithmetic quotient

The original projection to the first arithmetic quotient restricts to a
surjection from the original geometric kernel onto the new geometric kernel.
Its kernel is exactly the closed commutator of the original geometric group.
This constructs the canonical identification with the full topological
abelianization, including every prime and the original conjugation action.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

universe u v

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
variable (π : P →ₜ* Γ)

/-- Restriction of the original first-quotient map to its actual geometric
kernel, with codomain the actual kernel of the retained arithmetic map. -/
def arithmeticFirstGeometricMap :
    π.toMonoidHom.ker →ₜ* (arithmeticFirstProjection π).toMonoidHom.ker where
  toFun x := ⟨arithmeticFirstMk π.toMonoidHom.ker (x : P), x.property⟩
  map_one' := Subtype.ext (arithmeticFirstMk π.toMonoidHom.ker).map_one
  map_mul' x y :=
    Subtype.ext ((arithmeticFirstMk π.toMonoidHom.ker).map_mul (x : P) (y : P))
  continuous_toFun := ((arithmeticFirstMk π.toMonoidHom.ker).continuous_toFun.comp
    continuous_subtypeVal).subtype_mk _

/-- The geometric map retains the original arithmetic representative. -/
theorem arithmeticFirstGeometricMap_coe (x : π.toMonoidHom.ker) :
    (arithmeticFirstGeometricMap π x : ArithmeticFirstQuotient π.toMonoidHom.ker) =
      arithmeticFirstMk π.toMonoidHom.ker (x : P) := rfl

/-- Every element of the actual first geometric kernel has an original
geometric representative; no arithmetic surjectivity assumption is needed. -/
theorem arithmeticFirstGeometricMap_surjective :
    Function.Surjective (arithmeticFirstGeometricMap π) := by
  rintro ⟨q, hq⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective
    (arithmeticFirstKernel π.toMonoidHom.ker) q
  exact ⟨⟨g, hq⟩, rfl⟩

/-- The geometric restriction kills precisely the original closed
commutator, computed inside the original geometric kernel. -/
theorem arithmeticFirstGeometricMap_ker :
    (arithmeticFirstGeometricMap π).toMonoidHom.ker =
      Subgroup.closedCommutator π.toMonoidHom.ker := by
  ext x
  change arithmeticFirstGeometricMap π x = 1 ↔
    x ∈ Subgroup.closedCommutator π.toMonoidHom.ker
  rw [Subtype.ext_iff]
  change ((x : P) : P ⧸ arithmeticFirstKernel π.toMonoidHom.ker) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact (Subtype.ext hyx : y = x) ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

variable [T2Space P] [CompactSpace π.toMonoidHom.ker]

/-- The full topological abelianization is canonically the geometric
kernel of the original first arithmetic quotient. -/
def arithmeticFirstGeometricEquiv :
    TopologicalAbelianization π.toMonoidHom.ker ≃ₜ*
      (arithmeticFirstProjection π).toMonoidHom.ker := by
  let f := QuotientGroup.liftₜ (Subgroup.closedCommutator π.toMonoidHom.ker)
    (arithmeticFirstGeometricMap π) (arithmeticFirstGeometricMap_ker π).symm.le
  apply ContinuousMulEquiv.ofBijectiveCompactToT2 f.toMonoidHom f.continuous_toFun
  constructor
  · apply (QuotientGroup.injective_lift_iff
      (Subgroup.closedCommutator π.toMonoidHom.ker)
      (arithmeticFirstGeometricMap π).toMonoidHom
      (arithmeticFirstGeometricMap_ker π).symm.le).mpr
    exact (arithmeticFirstGeometricMap_ker π).symm
  · intro y
    obtain ⟨x, rfl⟩ := arithmeticFirstGeometricMap_surjective π y
    exact ⟨TopologicalAbelianization.mk π.toMonoidHom.ker x, rfl⟩

/-- The canonical equivalence is the original quotient map on every
original geometric representative. -/
theorem arithmeticFirstGeometricEquiv_apply_mk (x : π.toMonoidHom.ker) :
    arithmeticFirstGeometricEquiv π (TopologicalAbelianization.mk π.toMonoidHom.ker x) =
      arithmeticFirstGeometricMap π x := rfl

/-- The actual first geometric kernel is commutative, as a subgroup of the
original arithmetic quotient with its inherited multiplication. -/
instance arithmeticFirstProjection_ker_isMulCommutative :
    IsMulCommutative (arithmeticFirstProjection π).toMonoidHom.ker := by
  apply IsMulCommutative.of_comm
  intro a b
  apply (arithmeticFirstGeometricEquiv π).symm.injective
  rw [map_mul, map_mul, mul_comm]

/-- The original arithmetic lift acts through the canonical equivalence
by exactly its conjugation on the actual first geometric kernel. -/
theorem arithmeticFirstGeometricEquiv_conjugation
    (g : P) (a : TopologicalAbelianization π.toMonoidHom.ker) :
    arithmeticFirstGeometricEquiv π
        (conjugationTopologicalAbelianizationContinuousAut π.toMonoidHom.ker g a) =
      MulAut.conjNormal (arithmeticFirstMk π.toMonoidHom.ker g)
        (arithmeticFirstGeometricEquiv π a) := by
  obtain ⟨x, rfl⟩ := TopologicalAbelianization.surjective_mk π.toMonoidHom.ker a
  rw [conjugationTopologicalAbelianizationContinuousAut_toMulAut_apply_mk,
    quotientConjugationTopologicalAbelianizationMap_mk_apply_mk,
    arithmeticFirstGeometricEquiv_apply_mk, arithmeticFirstGeometricEquiv_apply_mk]
  apply Subtype.ext
  change arithmeticFirstMk π.toMonoidHom.ker (g * (x : P) * g⁻¹) =
    arithmeticFirstMk π.toMonoidHom.ker g * arithmeticFirstMk π.toMonoidHom.ker (x : P) *
      (arithmeticFirstMk π.toMonoidHom.ker g)⁻¹
  rw [map_mul, map_mul, map_inv]

end ProCGroups.Abelian
