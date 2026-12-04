/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.MixedAbelianProP

/-!
# The arithmetic mixed quotient

For a compact normal geometric subgroup `D` of an arithmetic group `P`,
the mixed kernel of `D` is embedded into `P`. Its normality in `P` is
proved from the actual conjugation action on `D`. The resulting quotient
retains the original arithmetic projection and has the actual mixed
quotient of `D` as its geometric kernel.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProP

universe u v

variable (p : ℕ) [Fact p.Prime]
variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]

/-- The intrinsic mixed kernel of the geometric subgroup, embedded in the arithmetic group. -/
def arithmeticKernel (D : Subgroup P) : Subgroup P := (kernel p D).map D.subtype

/-- The arithmetic mixed kernel is contained in the original geometric subgroup. -/
theorem arithmeticKernel_le (D : Subgroup P) : arithmeticKernel p D ≤ D := by
  rintro x ⟨d, _, rfl⟩
  exact d.property

variable (D : Subgroup P) [D.Normal] [CompactSpace D]

/-- The geometric mixed kernel is normal in the whole arithmetic group,
using conjugation by arbitrary arithmetic elements. -/
instance arithmeticKernel_normal : (arithmeticKernel p D).Normal := by
  refine ⟨?_⟩
  rintro x ⟨d, hd, rfl⟩ g
  let c : D →ₜ* D :=
    ContinuousMonoidHom.toContinuousMonoidHom (Subgroup.conjNormalContinuousMulEquiv D g)
  exact ⟨c d, map_kernel_le p c ⟨d, hd, rfl⟩, rfl⟩

/-- The actual arithmetic mixed quotient `P / Nₚ(D)`. -/
abbrev ArithmeticQuotient := P ⧸ arithmeticKernel p D

/-- The canonical arithmetic mixed projection. -/
def arithmeticMk : P →ₜ* ArithmeticQuotient p D :=
  { toMonoidHom := QuotientGroup.mk' (arithmeticKernel p D)
    continuous_toFun := QuotientGroup.continuous_mk }

/-- The original geometric subgroup maps continuously into the arithmetic mixed quotient. -/
def arithmeticGeometricInclusion : D →ₜ* ArithmeticQuotient p D :=
  (arithmeticMk p D).comp
    { toMonoidHom := D.subtype
      continuous_toFun := continuous_subtype_val }

/-- Its kernel is the intrinsic mixed kernel of the geometric group. -/
theorem arithmeticGeometricInclusion_ker :
    (arithmeticGeometricInclusion p D).toMonoidHom.ker = kernel p D := by
  ext d
  change ((d : P) : P ⧸ arithmeticKernel p D) = 1 ↔ d ∈ kernel p D
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨e, he, hed⟩
    exact (Subtype.ext hed : e = d) ▸ he
  · intro hd
    exact ⟨d, hd, rfl⟩

/-- The actual geometric mixed quotient embeds into the arithmetic mixed quotient. -/
def arithmeticGeometricMap : (D ⧸ kernel p D) →ₜ* ArithmeticQuotient p D :=
  QuotientGroup.liftₜ (kernel p D) (arithmeticGeometricInclusion p D)
    (arithmeticGeometricInclusion_ker p D).symm.le

/-- The geometric mixed embedding has the expected original representative. -/
@[simp] theorem arithmeticGeometricMap_apply_mk (d : D) :
    arithmeticGeometricMap p D (QuotientGroup.mk' (kernel p D) d) =
      arithmeticMk p D (d : P) := rfl

/-- No further geometric elements are identified by the arithmetic embedding. -/
theorem arithmeticGeometricMap_injective : Function.Injective (arithmeticGeometricMap p D) := by
  apply (QuotientGroup.injective_lift_iff (kernel p D)
    (arithmeticGeometricInclusion p D).toMonoidHom
    (arithmeticGeometricInclusion_ker p D).symm.le).mpr
  exact (arithmeticGeometricInclusion_ker p D).symm

/-- The image of the geometric mixed embedding is the original geometric image. -/
theorem arithmeticGeometricMap_range :
    (arithmeticGeometricMap p D).toMonoidHom.range =
      D.map (arithmeticMk p D).toMonoidHom := by
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective (kernel p D) q
    exact ⟨(d : P), d.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨QuotientGroup.mk' (kernel p D) ⟨x, hx⟩, rfl⟩

/-- The quotient retains the original arithmetic quotient by the geometric group. -/
def arithmeticBaseProjection : ArithmeticQuotient p D →ₜ* (P ⧸ D) :=
  QuotientGroup.mapContinuousMonoidHom (N := arithmeticKernel p D) (M := D)
    (ContinuousMonoidHom.id P)
    (arithmeticKernel_le p D)

/-- The retained base projection is the original one on representatives. -/
@[simp] theorem arithmeticBaseProjection_apply_mk (g : P) :
    arithmeticBaseProjection p D (arithmeticMk p D g) = QuotientGroup.mk' D g := rfl

/-- The retained arithmetic quotient map is onto. -/
theorem arithmeticBaseProjection_surjective :
    Function.Surjective (arithmeticBaseProjection p D) := by
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective D q
  exact ⟨arithmeticMk p D g, rfl⟩

/-- The original geometric image is the kernel of the retained base projection. -/
theorem arithmeticBaseProjection_ker :
    (arithmeticBaseProjection p D).toMonoidHom.ker =
      D.map (arithmeticMk p D).toMonoidHom := by
  ext q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticKernel p D) q
  constructor
  · intro hg
    exact ⟨g, (QuotientGroup.eq_one_iff (N := D) g).mp hg, rfl⟩
  · rintro ⟨d, hd, hdg⟩
    have heq := congrArg (arithmeticBaseProjection p D) hdg
    change QuotientGroup.mk' D d = QuotientGroup.mk' D g at heq
    change QuotientGroup.mk' D g = 1
    exact heq.symm.trans ((QuotientGroup.eq_one_iff (N := D) d).mpr hd)

/-- Exactness at the actual arithmetic mixed quotient. -/
theorem arithmeticGeometricMap_range_eq_ker :
    (arithmeticGeometricMap p D).toMonoidHom.range =
      (arithmeticBaseProjection p D).toMonoidHom.ker :=
  (arithmeticGeometricMap_range p D).trans (arithmeticBaseProjection_ker p D).symm

omit [D.Normal] in
/-- The embedded mixed kernel is closed in a Hausdorff arithmetic group. -/
theorem arithmeticKernel_isClosed [T2Space P] : IsClosed (arithmeticKernel p D : Set P) := by
  have hcompact := (kernel_isClosed p (G := D)).isCompact
  change IsClosed (D.subtype '' (kernel p D : Set D))
  exact (hcompact.image (show Continuous (D.subtype : D → P) from continuous_subtype_val)).isClosed

instance arithmeticQuotient_t2Space [T2Space P] : T2Space (ArithmeticQuotient p D) := by
  have : IsClosed (arithmeticKernel p D : Set P) := arithmeticKernel_isClosed p D
  infer_instance

section OriginalProjection

variable {Γ : Type v} [Group Γ] [TopologicalSpace Γ]

/-- The original arithmetic homomorphism descends, with geometric subgroup its actual kernel. -/
def arithmeticProjection (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker] :
    ArithmeticQuotient p π.toMonoidHom.ker →ₜ* Γ :=
  QuotientGroup.liftₜ (arithmeticKernel p π.toMonoidHom.ker) π
    (arithmeticKernel_le p π.toMonoidHom.ker)

/-- The descended arithmetic map retains the same marked Galois quotient. -/
@[simp] theorem arithmeticProjection_apply_mk
    (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker] (g : P) :
    arithmeticProjection p π (arithmeticMk p π.toMonoidHom.ker g) = π g := rfl

/-- The descended original arithmetic map is surjective when the original map is. -/
theorem arithmeticProjection_surjective
    (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker] (hπ : Function.Surjective π) :
    Function.Surjective (arithmeticProjection p π) := by
  intro γ
  obtain ⟨g, rfl⟩ := hπ γ
  exact ⟨arithmeticMk p π.toMonoidHom.ker g, rfl⟩

/-- The geometric mixed quotient is exactly the kernel of the same original arithmetic map. -/
theorem arithmeticProjection_range_eq_ker
    (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker] :
    (arithmeticGeometricMap p π.toMonoidHom.ker).toMonoidHom.range =
      (arithmeticProjection p π).toMonoidHom.ker := by
  rw [arithmeticGeometricMap_range]
  exact (QuotientGroup.ker_lift (arithmeticKernel p π.toMonoidHom.ker)
    π.toMonoidHom (arithmeticKernel_le p π.toMonoidHom.ker)).symm

end OriginalProjection

end ProCGroups.Abelian.MixedAbelianProP
