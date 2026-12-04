/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.SigmaCoverFrobenius
public import Nyll.ProCGroups.Abelian.FirstCoverArithmeticKernel
public import Nyll.ProCGroups.Abelian.CharacterFrobenius

/-!
# First-cover character transport with independently chosen arithmetic lifts

Characters of an original geometric cover subgroup are insensitive to the
choice of lift inside its arithmetic cover. The marked Sigma comparison thus
intertwines any two lifts of the same arithmetic element, including the lifts
obtained independently from the actual Frobenius of two geometric covers.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u v w

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]

/-- Original first-cover characters depend only on the arithmetic value of a
lift in the cover. This is the kernel-character result for the restricted map. -/
theorem originalFirstCoverConjugation_character_eq
    (π : P →ₜ* Γ)
    (H : OpenSubgroup (ArithmeticFirstQuotient π.toMonoidHom.ker))
    (a b : P) (ha : arithmeticFirstMk π.toMonoidHom.ker a ∈ H)
    (hb : arithmeticFirstMk π.toMonoidHom.ker b ∈ H) (hab : π a = π b)
    {A : Type w} [CommGroup A] [TopologicalSpace A] [T1Space A]
    (χ : firstCoverGeometricSubgroup π.toMonoidHom.ker H →ₜ* A) :
    χ.comp (originalFirstCoverConjugation π.toMonoidHom.ker H a ha) =
      χ.comp (originalFirstCoverConjugation π.toMonoidHom.ker H b hb) := by
  let U := firstCoverArithmeticSubgroup π.toMonoidHom.ker H
  let : IsTopologicalGroup U := inferInstanceAs (IsTopologicalGroup U.toSubgroup)
  let aU : U := ⟨a, ha⟩
  let bU : U := ⟨b, hb⟩
  let E := firstCoverKernelEquiv π H
  have h := character_conjugation_eq_of_projection_eq
    (firstCoverArithmeticProjection π H).toMonoidHom (a := aU) (b := bU) hab
      (χ.comp (ContinuousMonoidHom.toContinuousMonoidHom E))
  apply ContinuousMonoidHom.ext
  intro x
  exact congrArg (fun ψ => ψ (E.symm x)) h

section Marked

variable [T2Space P] [CompactSpace P]
  {P' : Type u} [Group P'] [TopologicalSpace P'] [IsTopologicalGroup P']
  [T2Space P'] [CompactSpace P']
  (sigma : Set ℕ) (π : P →ₜ* Γ) (π' : P' →ₜ* Γ)
  [CompactSpace π.toMonoidHom.ker] [CompactSpace π'.toMonoidHom.ker]
  (e : ArithmeticQuotient sigma π.toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma π'.toMonoidHom.ker)
  (he : ∀ g, arithmeticProjection sigma π' (e g) = arithmeticProjection sigma π g)
  (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma)
  (H : OpenSubgroup (ArithmeticFirstQuotient π.toMonoidHom.ker))
  (g : P) (g' : P')
  (hg : arithmeticFirstMk π.toMonoidHom.ker g ∈ H)
  (hg' : arithmeticFirstMk π'.toMonoidHom.ker g' ∈
    transportFirstOpenSubgroup sigma π π' e he H)
  (harith : π' g' = π g)

include harith in
/-- The actual integral character equivalence intertwines independently chosen
lifts with the same arithmetic image in the corresponding original covers. -/
theorem firstCoverPadicCharacterEquivOfMarked_conjugation
    (χ : Additive (firstCoverGeometricSubgroup π'.toMonoidHom.ker
      (transportFirstOpenSubgroup sigma π π' e he H) →ₜ* Multiplicative ℤ_[p])) :
    firstCoverPadicCharacterEquivOfMarked sigma π π' e he p hp H
        (Additive.ofMul (χ.toMul.comp
          (originalFirstCoverConjugation π'.toMonoidHom.ker
            (transportFirstOpenSubgroup sigma π π' e he H) g' hg'))) =
      Additive.ofMul
        ((firstCoverPadicCharacterEquivOfMarked sigma π π' e he p hp H χ).toMul.comp
          (originalFirstCoverConjugation π.toMonoidHom.ker H g hg)) := by
  obtain ⟨g₀, hg₀, hπ, _, hC⟩ := exists_originalCoverLift_padicCharacterEquiv_conjugation
    sigma π π' e he p hp H g hg
  have hlift := originalFirstCoverConjugation_character_eq π'
    (transportFirstOpenSubgroup sigma π π' e he H) g₀ g' hg₀ hg'
      (hπ.trans harith.symm) χ.toMul
  rw [← hlift]
  exact hC χ

include harith in
/-- Scalar extension of the same marked comparison intertwines the original
arithmetic operators on rational character modules. -/
theorem firstCoverRationalCharacterEquivOfMarked_conjugation :
    let _moduleSource := padicCharacterModule p
      (firstCoverGeometricSubgroup π.toMonoidHom.ker H)
    let _moduleTarget := padicCharacterModule p
      (firstCoverGeometricSubgroup π'.toMonoidHom.ker
        (transportFirstOpenSubgroup sigma π π' e he H))
    let C := (firstCoverPadicCharacterEquivOfMarked sigma π π' e he p hp H).baseChange
      ℤ_[p] ℚ_[p] _ _
    C.toLinearMap.comp ((padicCharacterPullback p
        (originalFirstCoverConjugation π'.toMonoidHom.ker
          (transportFirstOpenSubgroup sigma π π' e he H) g' hg')).baseChange ℚ_[p]) =
      ((padicCharacterPullback p
        (originalFirstCoverConjugation π.toMonoidHom.ker H g hg)).baseChange ℚ_[p]).comp
          C.toLinearMap := by
  intro _moduleSource _moduleTarget C
  apply TensorProduct.AlgebraTensorModule.ext
  intro c χ
  change (c ⊗ₜ[ℤ_[p]] firstCoverPadicCharacterEquivOfMarked sigma π π' e he p hp H
      (Additive.ofMul (χ.toMul.comp
        (originalFirstCoverConjugation π'.toMonoidHom.ker
          (transportFirstOpenSubgroup sigma π π' e he H) g' hg')))) =
    c ⊗ₜ[ℤ_[p]] Additive.ofMul
      ((firstCoverPadicCharacterEquivOfMarked sigma π π' e he p hp H χ).toMul.comp
        (originalFirstCoverConjugation π.toMonoidHom.ker H g hg))
  exact congrArg (fun ψ => c ⊗ₜ[ℤ_[p]] ψ)
    (firstCoverPadicCharacterEquivOfMarked_conjugation
      sigma π π' e he p hp H g g' hg hg' harith χ)

end Marked

end ProCGroups.Abelian.MixedAbelianProSigma
