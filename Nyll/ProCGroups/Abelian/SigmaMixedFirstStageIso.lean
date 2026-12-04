/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.SigmaMixedFiniteLift
public import Nyll.ProCGroups.Abelian.SigmaCoverImage

/-! # Change of base point on the finite first-stage kernel -/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u

/-- Changing the ambient relative base point transports the original
first-stage homomorphism through the induced subgroup isomorphism. -/
theorem abelianProSigmaMap_relativeFirstStage_bijective_of_targetIso
    {S T T' Q : Type u} [Group S] [Group T] [Group T'] [Group Q]
    [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace T'] [TopologicalSpace Q]
    [IsTopologicalGroup S] [IsTopologicalGroup T] [IsTopologicalGroup T'] [IsTopologicalGroup Q]
    [CompactSpace S] [CompactSpace T] [CompactSpace T']
    (s : S →ₜ* T) (e : T ≃ₜ* T') (q : S →ₜ* Q)
    (a : T' →ₜ* TopologicalAbelianization Q)
    (h : a.comp ((ContinuousMonoidHom.toContinuousMonoidHom e).comp s) =
      (TopologicalAbelianization.mkₜ Q).comp q)
    (sigma : Set ℕ)
    (h₀ : Function.Bijective (AbelianProSigmaQuotient.map sigma
      (relativeFirstStageMap s q (a.comp (ContinuousMonoidHom.toContinuousMonoidHom e)) h))) :
    Function.Bijective (AbelianProSigmaQuotient.map sigma
      (relativeFirstStageMap ((ContinuousMonoidHom.toContinuousMonoidHom e).comp s) q a h)) := by
  let D := a.ker
  let a₀ := a.comp (ContinuousMonoidHom.toContinuousMonoidHom e)
  let D₀ := a₀.ker
  let d : D₀ ≃ₜ* D :=
    { toFun z := ⟨e (z : T), z.property⟩
      invFun z := ⟨e.symm (z : T'), (congrArg a (e.apply_symm_apply z)).trans z.property⟩
      left_inv z := Subtype.ext (e.symm_apply_apply z)
      right_inv z := Subtype.ext (e.apply_symm_apply z)
      map_mul' z w := Subtype.ext (map_mul e (z : T) (w : T))
      continuous_toFun := (e.continuous_toFun.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.continuous_invFun.comp continuous_subtype_val).subtype_mk _ }
  have : CompactSpace D :=
    (ContinuousMonoidHom.isClosed_ker a).isClosedEmbedding_subtypeVal.compactSpace
  have : CompactSpace D₀ :=
    (ContinuousMonoidHom.isClosed_ker a₀).isClosedEmbedding_subtypeVal.compactSpace
  let dₐ := AbelianProSigmaQuotient.congr sigma d
  have hc : AbelianProSigmaQuotient.map sigma
        (relativeFirstStageMap ((ContinuousMonoidHom.toContinuousMonoidHom e).comp s) q a h) =
      (ContinuousMonoidHom.toContinuousMonoidHom dₐ).comp
        (AbelianProSigmaQuotient.map sigma (relativeFirstStageMap s q a₀ h)) := by
    apply AbelianProSigmaQuotient.hom_ext
    intro g
    rfl
  rw [hc]
  exact dₐ.bijective.comp h₀

end ProCGroups.Abelian.MixedAbelianProSigma
