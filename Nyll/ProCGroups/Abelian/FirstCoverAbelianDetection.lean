/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FirstCoverCovariance
public import Nyll.ProCGroups.Abelian.ConstantAbelianizationDetection

/-!
# Detection in the original arithmetic cover coordinates

The first quotient retains the full abelianization of every original
constant cover. Equality of the abelian maps on those original covers
therefore gives equality on the literal arithmetic preimages inside the
first quotient. The comparison uses the proved cover abelianization
equivalences and keeps each original first-quotient representative.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

open ProCGroups.FiniteStepSolvableQuotients

universe u v

variable {P Q : Type u}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [T2Space P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [CompactSpace Q] [T2Space Q]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  (π : P →ₜ* Γ) (π' : Q →ₜ* Γ)
  [CompactSpace π.toMonoidHom.ker] [CompactSpace π'.toMonoidHom.ker]
  (e f : ArithmeticFirstQuotient π.toMonoidHom.ker ≃ₜ*
    ArithmeticFirstQuotient π'.toMonoidHom.ker)
  (he : ∀ z, arithmeticFirstProjection π' (e z) = arithmeticFirstProjection π z)
  (hf : ∀ z, arithmeticFirstProjection π' (f z) = arithmeticFirstProjection π z)
  (U : OpenNormalSubgroup Γ)

omit [IsTopologicalGroup Γ] in
/-- Original cover abelianizations detect the abelian maps of their
actual images in the first quotient. -/
theorem arithmeticPreimageFirstCoverAbelian_eq_of_originalCover_eq
    (hab : arithmeticPreimageCoverAbelianEquivOfFirst π π' e he U =
      arithmeticPreimageCoverAbelianEquivOfFirst π π' f hf U) :
    TopologicalAbelianization.congr (arithmeticPreimageFirstCoverEquiv π π' e he U) =
      TopologicalAbelianization.congr (arithmeticPreimageFirstCoverEquiv π π' f hf U) := by
  ext z
  obtain ⟨a, rfl⟩ := (arithmeticFirstCoverAbelianizationEquiv π.toMonoidHom.ker
    (arithmeticPreimageCover π U) (ker_le_arithmeticPreimageCover π U)).surjective z
  have h := congrArg
    (arithmeticFirstCoverAbelianizationEquiv π'.toMonoidHom.ker
      (arithmeticPreimageCover π' U) (ker_le_arithmeticPreimageCover π' U))
    (DFunLike.congr_fun hab a)
  rw [arithmeticPreimageCoverAbelianEquivOfFirst_comparison,
    arithmeticPreimageCoverAbelianEquivOfFirst_comparison] at h
  exact h

omit [IsTopologicalGroup Γ] in
/-- Equality in the original constant-cover coordinates gives equality
on the literal closed arithmetic preimages in the first quotient. -/
theorem arithmeticPreimageFirstMap_abelian_eq_of_originalCover_eq
    (H : ClosedSubgroup Γ) (hHU : H.toSubgroup = U.toSubgroup)
    (hab : arithmeticPreimageCoverAbelianEquivOfFirst π π' e he U =
      arithmeticPreimageCoverAbelianEquivOfFirst π π' f hf U) :
    TopologicalAbelianization.map
        (arithmeticPreimageMap (arithmeticFirstProjection π) (arithmeticFirstProjection π') H
          (ContinuousMonoidHom.toContinuousMonoidHom e) he) =
      TopologicalAbelianization.map
        (arithmeticPreimageMap (arithmeticFirstProjection π) (arithmeticFirstProjection π') H
          (ContinuousMonoidHom.toContinuousMonoidHom f) hf) := by
  let ρ := arithmeticFirstProjection π
  let ρ' := arithmeticFirstProjection π'
  have hψmem (y : (arithmeticPreimageFirstCover π' U).toSubgroup) :
      y.val ∈ H.toSubgroup.comap ρ'.toMonoidHom := by
    change ρ' y.val ∈ H.toSubgroup
    rw [hHU]
    exact (mem_arithmeticPreimageFirstCover π' U y.val).mp y.property
  let ψ : (arithmeticPreimageFirstCover π' U).toSubgroup →ₜ*
      H.toSubgroup.comap ρ'.toMonoidHom :=
    { toFun := fun y => ⟨y.val, hψmem y⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_subtype_val.subtype_mk hψmem }
  have hcongr := arithmeticPreimageFirstCoverAbelian_eq_of_originalCover_eq
    π π' e f he hf U hab
  apply TopologicalAbelianization.hom_ext (G := H.toSubgroup.comap ρ.toMonoidHom)
  intro a
  let aU : (arithmeticPreimageFirstCover π U).toSubgroup := ⟨a.val, by
    apply (mem_arithmeticPreimageFirstCover π U a.val).mpr
    change ρ a.val ∈ U.toSubgroup
    rw [← hHU]
    exact a.property⟩
  have h := congrArg (TopologicalAbelianization.map ψ)
    (DFunLike.congr_fun hcongr
      (TopologicalAbelianization.mk (arithmeticPreimageFirstCover π U).toSubgroup aU))
  change TopologicalAbelianization.mk (H.toSubgroup.comap ρ'.toMonoidHom)
      (arithmeticPreimageMap ρ ρ' H (ContinuousMonoidHom.toContinuousMonoidHom e) he a) =
    TopologicalAbelianization.mk (H.toSubgroup.comap ρ'.toMonoidHom)
      (arithmeticPreimageMap ρ ρ' H (ContinuousMonoidHom.toContinuousMonoidHom f) hf a) at h
  exact h

end ProCGroups.Abelian
