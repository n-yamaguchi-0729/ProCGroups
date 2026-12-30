/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ArithmeticThreeStepCovers

/-! # Mixed cover transport over corresponding full constant Galois groups -/

public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u v w

/-- A chosen comparison of the two full constant Galois groups transports
the original mixed cover quotient and the same three-step representatives. -/
theorem exists_threeStepCoverMixedTransport_of_constantGroupEquiv
    {P Q C D : Type u} {Γ : Type v} {Γ₁ Γ₂ : Type w}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C] [T2Space C]
    [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    [Group Γ₁] [TopologicalSpace Γ₁] [T2Space Γ₁]
    [Group Γ₂] [TopologicalSpace Γ₂] [T2Space Γ₂]
    (πP : P →ₜ* Γ) (πQ : Q →ₜ* Γ)
    (e : ArithmeticThreeStepQuotient πP.toMonoidHom.ker ≃ₜ*
      ArithmeticThreeStepQuotient πQ.toMonoidHom.ker)
    (he : ∀ z, arithmeticThreeStepProjection πQ (e z) = arithmeticThreeStepProjection πP z)
    (H : OpenSubgroup (ArithmeticThreeStepQuotient πP.toMonoidHom.ker))
    (hfirst : arithmeticFirstKernel (arithmeticThreeStepProjection πP).toMonoidHom.ker ≤
      H.toSubgroup)
    (sigma : Set ℕ) (πC : C →ₜ* Γ₁) (πD : D →ₜ* Γ₂)
    (r₁ : Γ₁ →* Γ) (r₂ : Γ₂ →* Γ) (hr₁ : Function.Injective r₁)
    (θ : Γ₁ ≃ₜ* Γ₂) (hθ : ∀ z, r₂ (θ z) = r₁ z)
    (eC : C ≃ₜ* threeStepCoverPreimage πP H)
    (eD : D ≃ₜ* threeStepCoverPreimage πQ (transportThreeStepCover πP πQ e H))
    (hC : ∀ z, threeStepCoverOriginalProjection πP H (eC z) = r₁ (πC z))
    (hD : ∀ z, threeStepCoverOriginalProjection πQ (transportThreeStepCover πP πQ e H)
      (eD z) = r₂ (πD z)) :
    ∃ q : ArithmeticQuotient sigma πC.toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma πD.toMonoidHom.ker,
      (∀ z, arithmeticProjection sigma πD (q z) = θ (arithmeticProjection sigma πC z)) ∧
      ∀ (z : C) (w : D),
        arithmeticThreeStepMk πQ.toMonoidHom.ker (eD w).val =
          e (arithmeticThreeStepMk πP.toMonoidHom.ker (eC z).val) →
        q (arithmeticMk sigma πC.toMonoidHom.ker z) =
          arithmeticMk sigma πD.toMonoidHom.ker w := by
  let πD' := (ContinuousMonoidHom.ofClass θ.symm).comp πD
  have hD' (z : D) :
      threeStepCoverOriginalProjection πQ (transportThreeStepCover πP πQ e H) (eD z) =
        r₁ (πD' z) := by
    change _ = r₁ (θ.symm (πD z))
    rw [hD z, ← hθ, θ.apply_symm_apply]
  obtain ⟨q, hq, hRep⟩ := exists_threeStepCoverMixedTransport_of_restricted_markings
    πP πQ e he H hfirst sigma πC πD' r₁ hr₁ eC eD hC hD'
  have hKer : πD'.toMonoidHom.ker = πD.toMonoidHom.ker := by
    ext z
    change θ.symm (πD z) = 1 ↔ πD z = 1
    rw [← map_one θ.symm, θ.symm.injective.eq_iff]
  let I := ContinuousMulEquiv.refl D
  have hK : πD'.toMonoidHom.ker.map I.toMulEquiv.toMonoidHom = πD.toMonoidHom.ker := by
    change πD'.toMonoidHom.ker.map (MonoidHom.id D) = πD.toMonoidHom.ker
    rw [Subgroup.map_id, hKer]
  let B := arithmeticCongr sigma πD'.toMonoidHom.ker πD.toMonoidHom.ker I hK
  have hB (z : ArithmeticQuotient sigma πD'.toMonoidHom.ker) :
      arithmeticProjection sigma πD (B z) = θ (arithmeticProjection sigma πD' z) := by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticKernel sigma πD'.toMonoidHom.ker) z
    change arithmeticProjection sigma πD (B (arithmeticMk sigma πD'.toMonoidHom.ker w)) =
      θ (arithmeticProjection sigma πD' (arithmeticMk sigma πD'.toMonoidHom.ker w))
    unfold B
    rw [arithmeticCongr_apply_mk, arithmeticProjection_apply_mk, arithmeticProjection_apply_mk]
    exact (θ.apply_symm_apply (πD w)).symm
  refine ⟨q.trans B, fun z => (hB (q z)).trans (congrArg θ (hq z)), ?_⟩
  intro z w hmatch
  change B (q (arithmeticMk sigma πC.toMonoidHom.ker z)) = _
  unfold B
  rw [hRep z w hmatch, arithmeticCongr_apply_mk]
  rfl

end ProCGroups.Abelian.MixedAbelianProSigma
