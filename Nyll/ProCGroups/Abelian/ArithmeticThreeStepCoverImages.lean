/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ArithmeticThreeStepCovers
public import Nyll.ProCGroups.Abelian.TopologicalTransferNaturality

/-!
# Original abelian-geometric covers inside the three-step quotient

An original open normal subgroup containing the geometric commutator
has an actual open normal image in the arithmetic three-step quotient.
Its preimage is the same original subgroup, and its intrinsic geometric
commutator containment follows from the original quotient map.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

open FiniteStepSolvableQuotients

universe u v

/-- The original normal abelian-geometric cover is retained exactly in
the three-step arithmetic quotient, with its intrinsic first-kernel
bound proved from the original one. -/
theorem exists_threeStep_normalCover_image
    {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    (π : P →ₜ* Γ) (N : OpenNormalSubgroup P)
    (hfirst : arithmeticFirstKernel π.toMonoidHom.ker ≤ N.toSubgroup) :
    ∃ H : OpenNormalSubgroup (ArithmeticThreeStepQuotient π.toMonoidHom.ker),
      H.toSubgroup.comap (arithmeticThreeStepMk π.toMonoidHom.ker).toMonoidHom =
        N.toSubgroup ∧
      arithmeticFirstKernel (arithmeticThreeStepProjection π).toMonoidHom.ker ≤
        H.toSubgroup := by
  let D := π.toMonoidHom.ker
  have : CompactSpace D :=
    (ContinuousMonoidHom.isClosed_ker π).isClosedEmbedding_subtypeVal.compactSpace
  let q := arithmeticThreeStepMk D
  have hker : q.toMonoidHom.ker ≤ N.toSubgroup := by
    change (QuotientGroup.mk' (arithmeticThirdDerived D)).ker ≤ N.toSubgroup
    rw [QuotientGroup.ker_mk']
    rintro x ⟨d, hd, rfl⟩
    exact hfirst ⟨d, topDerivedTop_antitone (by decide : 1 ≤ 3) hd, rfl⟩
  let H := openNormalQuotientImage q
    (QuotientGroup.isQuotientMap_mk (arithmeticThirdDerived D)) N hker
  have hD : D.map q.toMonoidHom = (arithmeticThreeStepProjection π).toMonoidHom.ker := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticThirdDerived D) y
      exact ⟨x, hy, rfl⟩
  have hmap : (arithmeticFirstKernel D).map q.toMonoidHom =
      arithmeticFirstKernel (arithmeticThreeStepProjection π).toMonoidHom.ker :=
    (arithmeticFirstKernel_map D q).trans (congrArg arithmeticFirstKernel hD)
  refine ⟨H, openNormalQuotientImage_comap q
    (QuotientGroup.isQuotientMap_mk (arithmeticThirdDerived D)) N hker, ?_⟩
  rw [← hmap]
  exact Subgroup.map_mono hfirst

end ProCGroups.Abelian.MixedAbelianProSigma
