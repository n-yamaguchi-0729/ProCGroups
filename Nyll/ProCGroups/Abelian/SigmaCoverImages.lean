/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient

/-!
# Actual geometric cover images in the arithmetic Sigma quotient

The quotient of a geometric cover subgroup by its Sigma mixed kernel is
identified with its literal image in the arithmetic quotient. Kernel equality,
surjectivity and continuity are proved from the original projection. Integral
character comparison therefore applies to the actual subgroups transported by
an isomorphism of arithmetic Sigma quotients.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

universe u v

/-- Pullback by a continuous group isomorphism is an isomorphism of integral character modules. -/
def padicCharacterCongr (p : ℕ) [Fact p.Prime]
    {A : Type u} [Group A] [TopologicalSpace A]
    {B : Type v} [Group B] [TopologicalSpace B] (e : A ≃ₜ* B) :
    letI := padicCharacterModule p A
    letI := padicCharacterModule p B
    Additive (B →ₜ* Multiplicative ℤ_[p]) ≃ₗ[ℤ_[p]]
      Additive (A →ₜ* Multiplicative ℤ_[p]) := by
  letI := padicCharacterModule p A
  letI := padicCharacterModule p B
  exact
    { toFun := fun χ =>
        Additive.ofMul (χ.toMul.comp (ContinuousMonoidHom.toContinuousMonoidHom e))
      invFun := fun χ =>
        Additive.ofMul (χ.toMul.comp (ContinuousMonoidHom.toContinuousMonoidHom e.symm))
      left_inv := fun χ => ContinuousMonoidHom.ext fun b =>
        congrArg χ.toMul (e.apply_symm_apply b)
      right_inv := fun χ => ContinuousMonoidHom.ext fun a =>
        congrArg χ.toMul (e.symm_apply_apply a)
      map_add' := fun _ _ => ContinuousMonoidHom.ext fun _ => rfl
      map_smul' := fun _ _ => ContinuousMonoidHom.ext fun _ => rfl }

namespace MixedAbelianProSigma

variable (sigma : Set ℕ)
variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
variable (D : Subgroup P) [D.Normal] [CompactSpace D]

/-- The literal geometric subgroup in the arithmetic Sigma quotient. -/
def geometricImage : Subgroup (ArithmeticQuotient sigma D) :=
  D.map (arithmeticMk sigma D).toMonoidHom

instance geometricImage_normal : (geometricImage sigma D).Normal :=
  (inferInstance : D.Normal).map (arithmeticMk sigma D).toMonoidHom
    (QuotientGroup.mk'_surjective (arithmeticKernel sigma D))

instance geometricImage_compactSpace : CompactSpace (geometricImage sigma D) := by
  apply isCompact_iff_compactSpace.mp
  change IsCompact (arithmeticMk sigma D '' (D : Set P))
  exact (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace D)).image
    (arithmeticMk sigma D).continuous_toFun

/-- The literal image of a geometric cover subgroup in the arithmetic Sigma quotient. -/
def coverImage (H : Subgroup D) : Subgroup (ArithmeticQuotient sigma D) :=
  H.map ((arithmeticMk sigma D).toMonoidHom.comp D.subtype)

/-- The original cover subgroup maps continuously onto its arithmetic Sigma image. -/
def coverToImage (H : Subgroup D) : H →ₜ* coverImage sigma D H where
  toFun x := ⟨arithmeticMk sigma D (x.val : P), ⟨x.val, x.property, rfl⟩⟩
  map_one' := Subtype.ext ((arithmeticMk sigma D).map_one)
  map_mul' x y := Subtype.ext ((arithmeticMk sigma D).map_mul (x.val : P) (y.val : P))
  continuous_toFun :=
    ((arithmeticMk sigma D).continuous_toFun.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

/-- The kernel of the actual image map is exactly the previously defined Sigma cover kernel. -/
theorem coverToImage_ker (H : Subgroup D) :
    (coverToImage sigma D H).toMonoidHom.ker = coverKernel sigma H := by
  ext x
  change coverToImage sigma D H x = 1 ↔ x.val ∈ kernel sigma D
  rw [Subtype.ext_iff]
  change ((x.val : P) : P ⧸ arithmeticKernel sigma D) = 1 ↔ x.val ∈ kernel sigma D
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨d, hd, he⟩
    exact (Subtype.ext he : d = x.val) ▸ hd
  · intro hx
    exact ⟨x.val, hx, rfl⟩

/-- The mixed cover quotient is the actual subgroup image, with its induced topology. -/
def coverImageEquiv [T2Space P] (H : Subgroup D) [CompactSpace H] :
    CoverQuotient sigma H ≃ₜ* coverImage sigma D H := by
  let f : CoverQuotient sigma H →ₜ* coverImage sigma D H :=
    QuotientGroup.liftₜ (coverKernel sigma H) (coverToImage sigma D H)
      (coverToImage_ker sigma D H).symm.le
  apply ContinuousMulEquiv.ofBijectiveCompactToT2 f.toMonoidHom f.continuous_toFun
  constructor
  · apply (QuotientGroup.injective_lift_iff (coverKernel sigma H)
      (coverToImage sigma D H).toMonoidHom (coverToImage_ker sigma D H).symm.le).mpr
    exact (coverToImage_ker sigma D H).symm
  · rintro ⟨y, ⟨d, hd, hdy⟩⟩
    exact ⟨coverMk sigma H ⟨d, hd⟩, Subtype.ext hdy⟩

/-- The image comparison is evaluated by the original arithmetic quotient projection. -/
@[simp] theorem coverImageEquiv_apply_mk [T2Space P]
    (H : Subgroup D) [CompactSpace H] (x : H) :
    (coverImageEquiv sigma D H (coverMk sigma H x) : ArithmeticQuotient sigma D) =
      arithmeticMk sigma D (x.val : P) := rfl

/-- Integral character comparison on the literal geometric cover image. -/
def padicCharacterImageLinearEquiv [T2Space P]
    (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma)
    {H : Subgroup D} [CompactSpace H] (hH : Subgroup.closedCommutator D ≤ H) :
    letI := padicCharacterModule p H
    letI := padicCharacterModule p (coverImage sigma D H)
    Additive (coverImage sigma D H →ₜ* Multiplicative ℤ_[p]) ≃ₗ[ℤ_[p]]
      Additive (H →ₜ* Multiplicative ℤ_[p]) := by
  letI := padicCharacterModule p H
  letI := padicCharacterModule p (coverImage sigma D H)
  letI := padicCharacterModule p (CoverQuotient sigma H)
  exact (padicCharacterCongr p (coverImageEquiv sigma D H)).trans
    (padicCharacterLinearEquiv sigma p hp hH)

/-- The integral image comparison is pullback along the original cover-to-image map. -/
@[simp] theorem padicCharacterImageLinearEquiv_apply [T2Space P]
    (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma)
    {H : Subgroup D} [CompactSpace H] (hH : Subgroup.closedCommutator D ≤ H)
    (χ : Additive (coverImage sigma D H →ₜ* Multiplicative ℤ_[p])) (x : H) :
    (padicCharacterImageLinearEquiv sigma D p hp hH χ).toMul x =
      χ.toMul (coverToImage sigma D H x) := rfl

end MixedAbelianProSigma

end ProCGroups.Abelian
