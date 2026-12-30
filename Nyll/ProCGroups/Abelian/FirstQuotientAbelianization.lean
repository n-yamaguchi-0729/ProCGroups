/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ArithmeticFirstAbelianization
public import Nyll.ProCGroups.Abelian.FirstAbelianCovers
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.ProCGroups.Abelian.TopologicalAbelianizationKernel
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups

/-!
# The original arithmetic abelianization from the mixed first quotient

The original first geometric quotient retains the full arithmetic
abelianization. Its canonical comparison is induced by the actual first
projection and keeps every original representative. Its inverse comes from
the two quotient universal properties, without compactness assumptions.
An isomorphism of first quotients therefore gives an isomorphism of the original arithmetic
abelianizations, including their original subgroup images and every marked
arithmetic character.

Applied to the existing first isomorphism induced by a marked Sigma mixed
isomorphism, this extracts precisely the original abelian group used by
ray reconstruction. No isomorphism of the original full groups is assumed.

-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

universe u v w

section FirstIsomorphism

variable {P Q : Type u}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (D : Subgroup P) (E : Subgroup Q)
    [D.Normal] [E.Normal]
    (e : ArithmeticFirstQuotient D ≃ₜ* ArithmeticFirstQuotient E)

/-- The original arithmetic abelianization isomorphism extracted from a
specified first-quotient isomorphism. -/
def arithmeticAbelianEquivOfFirst :
    TopologicalAbelianization P ≃ₜ* TopologicalAbelianization Q :=
  (arithmeticFirstAbelianizationEquiv D).symm.trans
    ((TopologicalAbelianization.congr e).trans
      (arithmeticFirstAbelianizationEquiv E))

/-- The extracted map is the given first-quotient map under the original
canonical abelianization comparisons. -/
theorem arithmeticAbelianEquivOfFirst_comparison
    (a : TopologicalAbelianization P) :
    (arithmeticFirstAbelianizationEquiv E).symm (arithmeticAbelianEquivOfFirst D E e a) =
      TopologicalAbelianization.congr e ((arithmeticFirstAbelianizationEquiv D).symm a) := by
  change (arithmeticFirstAbelianizationEquiv E).symm
      (arithmeticFirstAbelianizationEquiv E
        (TopologicalAbelianization.congr e ((arithmeticFirstAbelianizationEquiv D).symm a))) = _
  exact (arithmeticFirstAbelianizationEquiv E).symm_apply_apply _

/-- Equality of the actual first representatives determines the original
arithmetic abelianized representative under the extracted map. -/
theorem arithmeticAbelianEquivOfFirst_mk_of_first_eq
    (g : P) (h : Q) (hgh : e (arithmeticFirstMk D g) = arithmeticFirstMk E h) :
    arithmeticAbelianEquivOfFirst D E e (TopologicalAbelianization.mk P g) =
      TopologicalAbelianization.mk Q h := by
  apply (arithmeticFirstAbelianizationEquiv E).symm.injective
  rw [arithmeticAbelianEquivOfFirst_comparison,
    arithmeticFirstAbelianizationEquiv_symm_apply_mk,
    arithmeticFirstAbelianizationEquiv_symm_apply_mk,
    TopologicalAbelianization.congr_apply_mk, hgh]

/-- Preservation of original subgroup images in the first quotient gives
preservation of their actual full arithmetic abelianized images. -/
theorem arithmeticAbelianEquivOfFirst_subgroup_image
    (H : Subgroup P) (J : Subgroup Q)
    (hHJ : (H.map (arithmeticFirstMk D).toMonoidHom).map e.toMulEquiv.toMonoidHom =
      J.map (arithmeticFirstMk E).toMonoidHom) :
    (H.map (TopologicalAbelianization.mk P)).map
        (arithmeticAbelianEquivOfFirst D E e).toMulEquiv.toMonoidHom =
      J.map (TopologicalAbelianization.mk Q) := by
  apply le_antisymm
  · rintro z ⟨a, ⟨g, hg, rfl⟩, rfl⟩
    have he : e (arithmeticFirstMk D g) ∈ J.map (arithmeticFirstMk E).toMonoidHom := by
      rw [← hHJ]
      exact ⟨arithmeticFirstMk D g, ⟨g, hg, rfl⟩, rfl⟩
    obtain ⟨h, hh, hhe⟩ := he
    exact ⟨h, hh, (arithmeticAbelianEquivOfFirst_mk_of_first_eq
      D E e g h hhe.symm).symm⟩
  · rintro z ⟨h, hh, rfl⟩
    have hh' : arithmeticFirstMk E h ∈
        (H.map (arithmeticFirstMk D).toMonoidHom).map e.toMulEquiv.toMonoidHom := by
      rw [hHJ]
      exact ⟨h, hh, rfl⟩
    obtain ⟨a, ⟨g, hg, rfl⟩, hgh⟩ := hh'
    exact ⟨TopologicalAbelianization.mk P g, ⟨g, hg, rfl⟩,
      arithmeticAbelianEquivOfFirst_mk_of_first_eq D E e g h hgh⟩

end FirstIsomorphism

section ArithmeticCharacters

variable {P Q : Type u}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    (π : P →ₜ* Γ) (π' : Q →ₜ* Γ)
    (e : ArithmeticFirstQuotient π.toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient π'.toMonoidHom.ker)
    (he : ∀ g, arithmeticFirstProjection π' (e g) = arithmeticFirstProjection π g)

include he in
/-- Every character of the original arithmetic marking is retained by
the extracted map; in particular this applies to normalized Frobenius degree. -/
theorem arithmeticAbelianEquivOfFirst_character
    {A : Type w} [CommGroup A] [TopologicalSpace A] [T1Space A]
    (χ : Γ →ₜ* A) (a : TopologicalAbelianization P) :
    TopologicalAbelianization.lift (χ.comp π')
        (arithmeticAbelianEquivOfFirst π.toMonoidHom.ker π'.toMonoidHom.ker e a) =
      TopologicalAbelianization.lift (χ.comp π) a := by
  obtain ⟨g, rfl⟩ := TopologicalAbelianization.surjective_mk P a
  obtain ⟨h, hh⟩ := QuotientGroup.mk'_surjective
    (arithmeticFirstKernel π'.toMonoidHom.ker)
    (e (arithmeticFirstMk π.toMonoidHom.ker g))
  rw [arithmeticAbelianEquivOfFirst_mk_of_first_eq
    π.toMonoidHom.ker π'.toMonoidHom.ker e g h hh.symm,
    TopologicalAbelianization.lift_apply_mk, TopologicalAbelianization.lift_apply_mk]
  have hm := he (arithmeticFirstMk π.toMonoidHom.ker g)
  rw [← hh] at hm
  exact congrArg χ hm

end ArithmeticCharacters

namespace MixedAbelianProSigma

variable {P Q : Type u}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    (sigma : Set ℕ) (π : P →ₜ* Γ) (π' : Q →ₜ* Γ)
    [CompactSpace π.toMonoidHom.ker] [CompactSpace π'.toMonoidHom.ker]
    (e : ArithmeticQuotient sigma π.toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma π'.toMonoidHom.ker)
    (he : ∀ g, arithmeticProjection sigma π' (e g) = arithmeticProjection sigma π g)

/-- The original full arithmetic abelianization isomorphism reconstructed
from the specified marked mixed isomorphism. -/
def arithmeticAbelianEquivOfMarked :
    TopologicalAbelianization P ≃ₜ* TopologicalAbelianization Q :=
  arithmeticAbelianEquivOfFirst π.toMonoidHom.ker π'.toMonoidHom.ker
    (firstEquivOfMarked sigma π π' e he)

/-- The reconstructed abelianized map preserves every original arithmetic
character because the marked mixed isomorphism preserves the original base. -/
theorem arithmeticAbelianEquivOfMarked_character
    {A : Type w} [CommGroup A] [TopologicalSpace A] [T1Space A]
    (χ : Γ →ₜ* A) (a : TopologicalAbelianization P) :
    TopologicalAbelianization.lift (χ.comp π')
        (arithmeticAbelianEquivOfMarked sigma π π' e he a) =
      TopologicalAbelianization.lift (χ.comp π) a :=
  arithmeticAbelianEquivOfFirst_character π π'
    (firstEquivOfMarked sigma π π' e he)
    (firstEquivOfMarked_over_base sigma π π' e he) χ a

/-- The same marked mixed map preserves the original abelianized image of
any recovered subgroup whose first-quotient image it preserves. -/
theorem arithmeticAbelianEquivOfMarked_subgroup_image
    (H : Subgroup P) (J : Subgroup Q)
    (hHJ : (H.map (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom).map
      (firstEquivOfMarked sigma π π' e he).toMulEquiv.toMonoidHom =
        J.map (arithmeticFirstMk π'.toMonoidHom.ker).toMonoidHom) :
    (H.map (TopologicalAbelianization.mk P)).map
        (arithmeticAbelianEquivOfMarked sigma π π' e he).toMulEquiv.toMonoidHom =
      J.map (TopologicalAbelianization.mk Q) :=
  arithmeticAbelianEquivOfFirst_subgroup_image π.toMonoidHom.ker π'.toMonoidHom.ker
    (firstEquivOfMarked sigma π π' e he) H J hHJ

end MixedAbelianProSigma

end ProCGroups.Abelian
