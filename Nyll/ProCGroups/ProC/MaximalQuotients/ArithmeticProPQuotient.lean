/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.MaximalQuotients.UniversalProperty
public import Nyll.ProCGroups.FiniteGroups.StandardClasses
public import Nyll.ProCGroups.Abelian.ArithmeticMetabelianMixedQuotient

/-!
# The actual geometrically pro-p arithmetic quotient

Only the pro-p residual core of the original geometric kernel is killed. The arithmetic
projection is retained, and its kernel is identified with the original maximal pro-p
geometric quotient. Applying the existing geometric metabelian construction then gives the
arithmetic geometrically pro-p metabelian quotient.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.ProC

universe u v

variable (p : ℕ) [Fact p.Prime]
variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]

/-- The original geometric pro-p residual core, embedded in the arithmetic group. -/
def arithmeticProPKernel (D : Subgroup P) : Subgroup P :=
  (proCResidualCore (FiniteGroupClass.pGroup p) D).map D.subtype

omit [T2Space P] in
/-- Killing geometric residual elements does not kill any new arithmetic labels. -/
theorem arithmeticProPKernel_le (D : Subgroup P) : arithmeticProPKernel p D ≤ D := by
  rintro x ⟨d, _, rfl⟩
  exact d.property

variable (D : Subgroup P) [D.Normal] [CompactSpace D]

/-- The geometric pro-p residual core is invariant under all arithmetic conjugations. -/
instance arithmeticProPKernel_normal : (arithmeticProPKernel p D).Normal := by
  refine ⟨?_⟩
  rintro x ⟨d, hd, rfl⟩ g
  let c : D →ₜ* D := ContinuousMonoidHom.ofClass
    (Subgroup.conjNormalContinuousMulEquiv D g)
  exact ⟨c d, map_proCResidualCore_le_of_continuousMonoidHom
    (FiniteGroupClass.pGroup_hereditary p) c ⟨d, hd, rfl⟩, rfl⟩

omit [D.Normal] in
/-- Compactness makes the embedded residual core closed in the arithmetic group. -/
theorem arithmeticProPKernel_isClosed : IsClosed (arithmeticProPKernel p D : Set P) := by
  change IsClosed (D.subtype '' (proCResidualCore (FiniteGroupClass.pGroup p) D : Set D))
  exact ((proCResidualCore_isClosed (FiniteGroupClass.pGroup p) D).isCompact.image
    (show Continuous (D.subtype : D → P) from continuous_subtypeVal)).isClosed

/-- The arithmetic quotient whose geometric group is the original maximal pro-p quotient. -/
abbrev ArithmeticProPQuotient := P ⧸ arithmeticProPKernel p D

/-- The arithmetic geometrically pro-p quotient is Hausdorff. -/
instance arithmeticProPQuotient_t2Space : T2Space (ArithmeticProPQuotient p D) := by
  have : IsClosed (arithmeticProPKernel p D : Set P) := arithmeticProPKernel_isClosed p D
  infer_instance

/-- The original arithmetic representatives map continuously to the pro-p quotient. -/
def arithmeticProPMk : P →ₜ* ArithmeticProPQuotient p D :=
  { toMonoidHom := QuotientGroup.mk' (arithmeticProPKernel p D)
    continuous_toFun := QuotientGroup.continuous_mk }

/-- The quotient map restricted to the original geometric subgroup. -/
def arithmeticProPGeometricInclusion : D →ₜ* ArithmeticProPQuotient p D :=
  (arithmeticProPMk p D).comp
    { toMonoidHom := D.subtype
      continuous_toFun := continuous_subtypeVal }

/-- Restriction kills precisely the original geometric pro-p residual core. -/
theorem arithmeticProPGeometricInclusion_ker :
    (arithmeticProPGeometricInclusion p D).toMonoidHom.ker =
      proCResidualCore (FiniteGroupClass.pGroup p) D := by
  ext d
  change ((d : P) : P ⧸ arithmeticProPKernel p D) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨e, he, hed⟩
    exact (Subtype.ext hed : e = d) ▸ he
  · intro hd
    exact ⟨d, hd, rfl⟩

/-- The actual maximal pro-p geometric quotient maps into the arithmetic quotient. -/
def arithmeticProPGeometricMap :
    (D ⧸ proCResidualCore (FiniteGroupClass.pGroup p) D) →ₜ* ArithmeticProPQuotient p D :=
  QuotientGroup.liftₜ _ (arithmeticProPGeometricInclusion p D)
    (arithmeticProPGeometricInclusion_ker p D).symm.le

/-- No additional geometric elements are identified by the arithmetic quotient. -/
theorem arithmeticProPGeometricMap_injective :
    Function.Injective (arithmeticProPGeometricMap p D) := by
  apply (QuotientGroup.injective_lift_iff _
    (arithmeticProPGeometricInclusion p D).toMonoidHom
    (arithmeticProPGeometricInclusion_ker p D).symm.le).mpr
  exact (arithmeticProPGeometricInclusion_ker p D).symm

/-- The geometric inclusion uses the same original representative. -/
@[simp] theorem arithmeticProPGeometricMap_apply_mk (d : D) :
    arithmeticProPGeometricMap p D
      (QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p) D) d) =
      arithmeticProPMk p D d.val := rfl

/-- The geometric image is precisely the image of the original geometric subgroup. -/
theorem arithmeticProPGeometricMap_range :
    (arithmeticProPGeometricMap p D).toMonoidHom.range =
      D.map (arithmeticProPMk p D).toMonoidHom := by
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective
      (proCResidualCore (FiniteGroupClass.pGroup p) D) q
    exact ⟨d.val, d.property, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨QuotientGroup.mk' _ ⟨d, hd⟩, rfl⟩

section Projection

variable {Γ : Type v} [Group Γ] [TopologicalSpace Γ]

/-- The original marked Galois projection descends through geometric pro-p reduction. -/
def arithmeticProPProjection (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker] :
    ArithmeticProPQuotient p π.toMonoidHom.ker →ₜ* Γ :=
  QuotientGroup.liftₜ _ π (arithmeticProPKernel_le p π.toMonoidHom.ker)

/-- The descended projection retains every original arithmetic label. -/
@[simp] theorem arithmeticProPProjection_apply_mk
    (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker] (g : P) :
    arithmeticProPProjection p π (arithmeticProPMk p π.toMonoidHom.ker g) = π g := rfl

/-- The original Galois quotient is still surjected onto. -/
theorem arithmeticProPProjection_surjective
    (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker] (hπ : Function.Surjective π) :
    Function.Surjective (arithmeticProPProjection p π) := by
  intro γ
  obtain ⟨g, rfl⟩ := hπ γ
  exact ⟨arithmeticProPMk p π.toMonoidHom.ker g, rfl⟩

/-- Exactness identifies the geometric image with the kernel of the original marked map. -/
theorem arithmeticProPGeometricMap_range_eq_ker
    (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker] :
    (arithmeticProPGeometricMap p π.toMonoidHom.ker).toMonoidHom.range =
      (arithmeticProPProjection p π).toMonoidHom.ker := by
  rw [arithmeticProPGeometricMap_range]
  exact (QuotientGroup.ker_lift (arithmeticProPKernel p π.toMonoidHom.ker)
    π.toMonoidHom (arithmeticProPKernel_le p π.toMonoidHom.ker)).symm

/-- The geometric kernel is the actual maximal pro-p quotient, as a topological group. -/
def arithmeticProPGeometricEquiv
    (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker] :
    (π.toMonoidHom.ker ⧸ proCResidualCore (FiniteGroupClass.pGroup p) π.toMonoidHom.ker) ≃ₜ*
      (arithmeticProPProjection p π).toMonoidHom.ker := by
  let f := arithmeticProPGeometricMap p π.toMonoidHom.ker
  let f' : (π.toMonoidHom.ker ⧸
      proCResidualCore (FiniteGroupClass.pGroup p) π.toMonoidHom.ker) →ₜ*
      (arithmeticProPProjection p π).toMonoidHom.ker :=
    { toFun x := ⟨f x, (arithmeticProPGeometricMap_range_eq_ker p π).le ⟨x, rfl⟩⟩
      map_one' := Subtype.ext f.map_one
      map_mul' x y := Subtype.ext (f.map_mul x y)
      continuous_toFun := f.continuous.subtype_mk _ }
  apply ContinuousMulEquiv.ofBijectiveCompactToT2 f'.toMonoidHom f'.continuous
  constructor
  · intro x y h
    exact arithmeticProPGeometricMap_injective p π.toMonoidHom.ker
      (congrArg Subtype.val h)
  · intro y
    obtain ⟨x, hx⟩ := (arithmeticProPGeometricMap_range_eq_ker p π).ge y.property
    exact ⟨x, Subtype.ext hx⟩

/-- The actual arithmetic pro-p metabelian quotient, obtained from the original geometric kernel. -/
abbrev ArithmeticProPMetabelianQuotient
    (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker] :=
  Abelian.MixedAbelianProSigma.ArithmeticMetabelianQuotient
    (arithmeticProPProjection p π).toMonoidHom.ker

/-- The pro-p metabelian quotient still uses the original marked Galois projection. -/
def arithmeticProPMetabelianProjection
    (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker] :
    ArithmeticProPMetabelianQuotient p π →ₜ* Γ :=
  Abelian.MixedAbelianProSigma.arithmeticMetabelianProjection (arithmeticProPProjection p π)

end Projection

end ProCGroups.ProC
