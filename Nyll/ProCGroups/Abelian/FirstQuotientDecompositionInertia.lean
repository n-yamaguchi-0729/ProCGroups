/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FirstQuotientGeometricKernel
public import Nyll.ProCGroups.Topologies.QuotientMaps

/-!
# The original decomposition intersection in the first arithmetic quotient

For every original subgroup `D`, its intersection with the geometric kernel
maps onto the intersection of its original first-quotient image with the new
geometric kernel. This is proved from representatives and their unchanged
arithmetic labels. The canonical full geometric abelianization equivalence
therefore induces an equivalence of the two actual inertia quotients.

The native identification of `D` and its geometric intersection with a
normalization decomposition group and its full inertia is a separate
geometric supplier. No such identification is assumed in this group step.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

universe u v

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
variable (π : P →ₜ* Γ) (D : Subgroup P)

/-- Intersecting the original subgroup with the geometric kernel commutes
with its original first-quotient image. Exact arithmetic labels supply the
reverse inclusion, without requiring the first kernel to lie in `D`. -/
theorem arithmeticFirstGeometricMap_subgroupOf_map :
    (D.subgroupOf π.toMonoidHom.ker).map (arithmeticFirstGeometricMap π).toMonoidHom =
      (D.map (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom).subgroupOf
        (arithmeticFirstProjection π).toMonoidHom.ker := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x : P), hx, rfl⟩
  · rintro ⟨g, hg, hgy⟩
    have hgeom : g ∈ π.toMonoidHom.ker :=
      (congrArg (arithmeticFirstProjection π) hgy).trans y.property
    exact ⟨⟨g, hgeom⟩, hg, Subtype.ext hgy⟩

variable [T2Space P] [CompactSpace π.toMonoidHom.ker]

/-- The full geometric abelianization equivalence carries the actual
abelianized intersection onto the actual first decomposition intersection. -/
theorem arithmeticFirstGeometricEquiv_map_inertia :
    ((D.subgroupOf π.toMonoidHom.ker).map
      (TopologicalAbelianization.mk π.toMonoidHom.ker)).map
        (arithmeticFirstGeometricEquiv π).toMulEquiv.toMonoidHom =
      (D.map (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom).subgroupOf
        (arithmeticFirstProjection π).toMonoidHom.ker := by
  rw [Subgroup.map_map]
  have hcomp : (arithmeticFirstGeometricEquiv π).toMulEquiv.toMonoidHom.comp
      (TopologicalAbelianization.mk π.toMonoidHom.ker) =
        (arithmeticFirstGeometricMap π).toMonoidHom := by
    apply MonoidHom.ext
    intro x
    exact arithmeticFirstGeometricEquiv_apply_mk π x
  rw [hcomp]
  exact arithmeticFirstGeometricMap_subgroupOf_map π D

/-- The two original geometric inertia quotients are canonically equivalent. -/
def arithmeticFirstDecompositionInertiaEquiv :
    (TopologicalAbelianization π.toMonoidHom.ker ⧸
      (D.subgroupOf π.toMonoidHom.ker).map
        (TopologicalAbelianization.mk π.toMonoidHom.ker)) ≃ₜ*
      ((arithmeticFirstProjection π).toMonoidHom.ker ⧸
        (D.map (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom).subgroupOf
          (arithmeticFirstProjection π).toMonoidHom.ker) :=
  QuotientGroup.congrₜ _ _ (arithmeticFirstGeometricEquiv π)
    (arithmeticFirstGeometricEquiv_map_inertia π D)

/-- The quotient equivalence keeps every original geometric representative. -/
theorem arithmeticFirstDecompositionInertiaEquiv_apply_mk (x : π.toMonoidHom.ker) :
    arithmeticFirstDecompositionInertiaEquiv π D
      (QuotientGroup.mk' ((D.subgroupOf π.toMonoidHom.ker).map
        (TopologicalAbelianization.mk π.toMonoidHom.ker))
          (TopologicalAbelianization.mk π.toMonoidHom.ker x)) =
      QuotientGroup.mk'
        ((D.map (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom).subgroupOf
          (arithmeticFirstProjection π).toMonoidHom.ker)
        (arithmeticFirstGeometricMap π x) := rfl

/-- The two quotients compare the same original arithmetic conjugation
on each geometric abelianization class. For a decomposition element this
is the representative formula for its action on the inertia quotient. -/
theorem arithmeticFirstDecompositionInertiaEquiv_conjugation_mk
    (g : P) (a : TopologicalAbelianization π.toMonoidHom.ker) :
    arithmeticFirstDecompositionInertiaEquiv π D
      (QuotientGroup.mk' ((D.subgroupOf π.toMonoidHom.ker).map
        (TopologicalAbelianization.mk π.toMonoidHom.ker))
          (conjugationTopologicalAbelianizationContinuousAut π.toMonoidHom.ker g a)) =
      QuotientGroup.mk'
        ((D.map (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom).subgroupOf
          (arithmeticFirstProjection π).toMonoidHom.ker)
        (MulAut.conjNormal (arithmeticFirstMk π.toMonoidHom.ker g)
          (arithmeticFirstGeometricEquiv π a)) := by
  change QuotientGroup.mk' _
      (arithmeticFirstGeometricEquiv π
        (conjugationTopologicalAbelianizationContinuousAut π.toMonoidHom.ker g a)) = _
  rw [arithmeticFirstGeometricEquiv_conjugation]

end ProCGroups.Abelian
