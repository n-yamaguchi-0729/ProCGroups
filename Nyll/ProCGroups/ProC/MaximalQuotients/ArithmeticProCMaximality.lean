/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.MaximalQuotients.ArithmeticProCQuotient
public import Nyll.ProCGroups.ProC.MaximalQuotients.Definitions
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualQuotient

/-!
# Universal properties of geometric pro-`C` reduction

For a formation the new geometric kernel has an open normal basis of
quotients in `C`. If the class is also hereditary, the map on geometric
kernels is the maximal pro-`C` quotient. A continuous map of arithmetic
groups over the same base and with geometrically pro-`C` target factors
uniquely through this reduction.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.ProC

universe u v

variable {C : FiniteGroupClass.{u}}
  {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]

section Geometry

variable [CompactSpace P] [T2Space P] [T1Space Γ]

/-- The map induced by arithmetic reduction on geometric kernels. -/
def arithmeticProCGeometricProjection (C : FiniteGroupClass.{u}) (π : P →ₜ* Γ) :
    π.toMonoidHom.ker →ₜ* (arithmeticProCProjection C π).toMonoidHom.ker :=
  (ContinuousMonoidHom.ofClass (arithmeticProCGeometricEquiv C π)).comp
    (ContinuousMonoidHom.quotientMk (proCResidualCore C π.toMonoidHom.ker))

/-- The induced map on kernels is restriction of the arithmetic quotient map. -/
@[simp] theorem arithmeticProCGeometricProjection_apply_val
    (C : FiniteGroupClass.{u}) (π : P →ₜ* Γ) (x : π.toMonoidHom.ker) :
    (arithmeticProCGeometricProjection C π x).val = arithmeticProCMk C π.toMonoidHom.ker x.val :=
  rfl

variable [TotallyDisconnectedSpace P]

/-- For a formation, the geometric kernel after reduction is a pro-`C` group. -/
theorem arithmeticProCProjection_ker_hasOpenNormalBasisInClass
    (hForm : C.Formation) (π : P →ₜ* Γ) :
    HasOpenNormalBasisInClass C (arithmeticProCProjection C π).toMonoidHom.ker :=
  HasOpenNormalBasisInClass.ofContinuousMulEquiv
    (proCResidualCoreQuotient_hasOpenNormalBasisInClass hForm)
    (arithmeticProCGeometricEquiv C π)

/-- Geometric reduction induces the maximal pro-`C` quotient on kernels. -/
theorem isMaximalProCQuotient_arithmeticProCGeometricProjection
    (hForm : C.Formation) (hHer : C.Hereditary) (π : P →ₜ* Γ) :
    IsMaximalProCQuotient C (arithmeticProCGeometricProjection C π).toMonoidHom := by
  let e := arithmeticProCGeometricEquiv C π
  let f := arithmeticProCGeometricProjection C π
  have hf : Function.Surjective f :=
    e.surjective.comp (QuotientGroup.mk'_surjective (proCResidualCore C π.toMonoidHom.ker))
  refine
    { hasOpenNormalBasisInClass := arithmeticProCProjection_ker_hasOpenNormalBasisInClass hForm π
      continuous_π := f.continuous
      surjective_π := hf
      existsUnique_lift := ?_ }
  intro H _ _ _ _ _ _ hH φ hφ
  let l := lift_proCResidualCoreQuotient hHer (⟨φ, hφ⟩ : π.toMonoidHom.ker →ₜ* H) hH
  let g := l.comp (ContinuousMonoidHom.ofClass e.symm)
  have hg : g.toMonoidHom.comp f.toMonoidHom = φ := by
    apply MonoidHom.ext
    intro x
    change l (e.symm (e (QuotientGroup.mk' _ x))) = φ x
    rw [e.symm_apply_apply]
    rfl
  refine ⟨g.toMonoidHom, ⟨g.continuous, hg⟩, ?_⟩
  intro ψ hψ
  apply MonoidHom.ext
  intro y
  obtain ⟨x, rfl⟩ := hf y
  exact (DFunLike.congr_fun hψ.2 x).trans (DFunLike.congr_fun hg x).symm

end Geometry

/-- Every continuous homomorphism over the base into a geometrically
pro-`C` group factors uniquely over the base through geometric reduction. -/
theorem existsUnique_arithmeticProCQuotient_lift [CompactSpace P] [T1Space Γ]
    {Q : Type u} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    (hHer : C.Hereditary) (π : P →ₜ* Γ) (ρ : Q →ₜ* Γ)
    (hρ : HasOpenNormalBasisInClass C ρ.toMonoidHom.ker)
    (f : P →ₜ* Q) (hf : ρ.comp f = π) :
    ∃! g : ArithmeticProCQuotient C π.toMonoidHom.ker →ₜ* Q,
      g.comp (arithmeticProCMk C π.toMonoidHom.ker) = f ∧
        ρ.comp g = arithmeticProCProjection C π := by
  let D := π.toMonoidHom.ker
  let fD := f.comp (ContinuousMonoidHom.subtype D)
  have hm (x : D) : fD x ∈ ρ.toMonoidHom.ker := by
    change ρ.comp f x.val = 1
    rw [hf]
    exact x.property
  let r : D →ₜ* ρ.toMonoidHom.ker :=
    ⟨fD.toMonoidHom.codRestrict _ hm, fD.continuous.subtype_mk _⟩
  have hk : arithmeticProCKernel C D ≤ f.toMonoidHom.ker := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : r x = 1 := proCResidualCore_le_ker_of_continuousMonoidHom_to_proC hHer r hρ hx
    exact congrArg Subtype.val hx'
  let g := QuotientGroup.liftₜ _ f hk
  refine ⟨g, ⟨rfl, ?_⟩, ?_⟩
  · apply ContinuousMonoidHom.ext
    intro y
    obtain ⟨x, rfl⟩ := arithmeticProCMk_surjective C D y
    exact DFunLike.congr_fun hf x
  · intro ψ hψ
    apply ContinuousMonoidHom.ext
    intro y
    obtain ⟨x, rfl⟩ := arithmeticProCMk_surjective C D y
    exact DFunLike.congr_fun hψ.1 x

end ProCGroups.ProC
