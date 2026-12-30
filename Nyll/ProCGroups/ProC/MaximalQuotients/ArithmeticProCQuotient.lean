/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.MaximalQuotients.ArithmeticProCCore
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Geometrically pro-`C` arithmetic quotients

For a normal geometric subgroup `D` of the arithmetic group `P`, quotient
`P` by the residual core of `D` alone. The remaining geometric subgroup
is the image of the intrinsic residual quotient of `D`. When `D` is the
kernel of a continuous homomorphism `π`, the descended homomorphism
has precisely this subgroup as its kernel.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.ProC

universe u v

variable (C : FiniteGroupClass.{u})
  {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]

section Quotient

variable (D : Subgroup P) [D.Normal]

/-- The arithmetic group modulo the geometric pro-`C` residual core. -/
abbrev ArithmeticProCQuotient := P ⧸ arithmeticProCKernel C D

/-- A compact geometric subgroup in a Hausdorff group gives a Hausdorff quotient. -/
instance arithmeticProCQuotient_t2Space [T2Space P] [CompactSpace D] :
    T2Space (ArithmeticProCQuotient C D) := by
  have : IsClosed (arithmeticProCKernel C D : Set P) :=
    arithmeticProCKernel_isClosed C D (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  infer_instance

/-- The arithmetic quotient of a profinite group by the residual core of a
closed geometric subgroup is totally disconnected. -/
instance arithmeticProCQuotient_totallyDisconnectedSpace [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] [CompactSpace D] :
    TotallyDisconnectedSpace (ArithmeticProCQuotient C D) :=
  totallyDisconnectedSpace_quotient_closedNormal _ (arithmeticProCKernel_isClosed C D
    (isCompact_iff_compactSpace.mpr inferInstance).isClosed)

/-- The arithmetic quotient map. -/
def arithmeticProCMk : P →ₜ* ArithmeticProCQuotient C D :=
  ContinuousMonoidHom.quotientMk (arithmeticProCKernel C D)

/-- Every arithmetic quotient element has a representative in the original group. -/
theorem arithmeticProCMk_surjective : Function.Surjective (arithmeticProCMk C D) :=
  QuotientGroup.mk'_surjective _

/-- Restriction of the quotient map to the original geometric subgroup. -/
def arithmeticProCGeometricInclusion : D →ₜ* ArithmeticProCQuotient C D :=
  (arithmeticProCMk C D).comp (ContinuousMonoidHom.subtype D)

/-- Restriction kills precisely the intrinsic geometric residual core. -/
theorem arithmeticProCGeometricInclusion_ker :
    (arithmeticProCGeometricInclusion C D).toMonoidHom.ker = proCResidualCore C D := by
  change ((QuotientGroup.mk' (arithmeticProCKernel C D)).comp D.subtype).ker = _
  rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  exact Subgroup.comap_map_eq_self_of_injective D.subtype_injective _

/-- The intrinsic geometric quotient maps to the arithmetic quotient. -/
def arithmeticProCGeometricMap : (D ⧸ proCResidualCore C D) →ₜ* ArithmeticProCQuotient C D :=
  QuotientGroup.liftₜ _ (arithmeticProCGeometricInclusion C D)
    (arithmeticProCGeometricInclusion_ker C D).symm.le

/-- The geometric map uses the same original representative. -/
@[simp] theorem arithmeticProCGeometricMap_apply_mk (d : D) :
    arithmeticProCGeometricMap C D (QuotientGroup.mk' (proCResidualCore C D) d) =
      arithmeticProCMk C D d.val := rfl

/-- No further geometric elements are identified. -/
theorem arithmeticProCGeometricMap_injective :
    Function.Injective (arithmeticProCGeometricMap C D) :=
  (QuotientGroup.injective_lift_iff _ (arithmeticProCGeometricInclusion C D).toMonoidHom
    (arithmeticProCGeometricInclusion_ker C D).symm.le).mpr
      (arithmeticProCGeometricInclusion_ker C D).symm

/-- The geometric image is the image of the original geometric subgroup. -/
theorem arithmeticProCGeometricMap_range :
    (arithmeticProCGeometricMap C D).toMonoidHom.range =
      D.map (arithmeticProCMk C D).toMonoidHom := by
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective (proCResidualCore C D) q
    exact ⟨d.val, d.property, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨QuotientGroup.mk' _ ⟨d, hd⟩, rfl⟩

end Quotient

section Projection

variable {Γ : Type v} [Group Γ] [TopologicalSpace Γ] (π : P →ₜ* Γ)

/-- The continuous arithmetic projection after geometric reduction. -/
def arithmeticProCProjection : ArithmeticProCQuotient C π.toMonoidHom.ker →ₜ* Γ :=
  QuotientGroup.liftₜ _ π (arithmeticProCKernel_le C π.toMonoidHom.ker)

/-- The projection preserves every original arithmetic label. -/
@[simp] theorem arithmeticProCProjection_apply_mk (g : P) :
    arithmeticProCProjection C π (arithmeticProCMk C π.toMonoidHom.ker g) = π g := rfl

/-- A surjective projection remains surjective after geometric reduction. -/
theorem arithmeticProCProjection_surjective (hπ : Function.Surjective π) :
    Function.Surjective (arithmeticProCProjection C π) :=
  QuotientGroup.lift_surjective_of_surjective _ π.toMonoidHom hπ
    (arithmeticProCKernel_le C π.toMonoidHom.ker)

/-- The new kernel is the image of the old kernel. -/
theorem arithmeticProCProjection_ker :
    (arithmeticProCProjection C π).toMonoidHom.ker =
      π.toMonoidHom.ker.map (arithmeticProCMk C π.toMonoidHom.ker).toMonoidHom :=
  QuotientGroup.ker_lift _ π.toMonoidHom (arithmeticProCKernel_le C π.toMonoidHom.ker)

/-- Exactness at the arithmetic quotient. -/
theorem arithmeticProCGeometricMap_range_eq_ker :
    (arithmeticProCGeometricMap C π.toMonoidHom.ker).toMonoidHom.range =
      (arithmeticProCProjection C π).toMonoidHom.ker :=
  (arithmeticProCGeometricMap_range C π.toMonoidHom.ker).trans
    (arithmeticProCProjection_ker C π).symm

variable [T2Space P] [CompactSpace π.toMonoidHom.ker]

/-- The kernel of the descended projection is topologically isomorphic
to the residual quotient of the original geometric kernel. -/
def arithmeticProCGeometricEquiv :
    (π.toMonoidHom.ker ⧸ proCResidualCore C π.toMonoidHom.ker) ≃ₜ*
      (arithmeticProCProjection C π).toMonoidHom.ker := by
  let f := arithmeticProCGeometricMap C π.toMonoidHom.ker
  let g := f.toMonoidHom.codRestrict (arithmeticProCProjection C π).toMonoidHom.ker
    (fun x ↦ (arithmeticProCGeometricMap_range_eq_ker C π).le ⟨x, rfl⟩)
  apply ContinuousMulEquiv.ofBijectiveCompactToT2 g (f.continuous.subtype_mk _)
  constructor
  · intro x y h
    exact arithmeticProCGeometricMap_injective C π.toMonoidHom.ker (congrArg Subtype.val h)
  · intro y
    obtain ⟨x, hx⟩ := (arithmeticProCGeometricMap_range_eq_ker C π).ge y.property
    exact ⟨x, Subtype.ext hx⟩

/-- Coercing the kernel identification to the arithmetic group recovers the geometric map. -/
@[simp] theorem arithmeticProCGeometricEquiv_apply_val
    (x : π.toMonoidHom.ker ⧸ proCResidualCore C π.toMonoidHom.ker) :
    (arithmeticProCGeometricEquiv C π x).val = arithmeticProCGeometricMap C π.toMonoidHom.ker x :=
  rfl

end Projection

end ProCGroups.ProC
