/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteStepSolvableQuotients.AbelianCovers
public import Nyll.ProCGroups.Abelian.TopologicalAbelianizationFunctoriality

/-!
# Arithmetic actions on abelian covers retained by a metabelian quotient

The original quotient comparison intertwines every compatible automorphism of a cover and
its image. Its inverse therefore transports a cyclotomic roots map directly to the cover
abelianization. No lift of the roots map to the full cover fundamental group is chosen or
assumed.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FiniteStepSolvableQuotients

open ProCGroups.Abelian

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G]

/-- An actual abelian cover has the same abelianization in the original
fundamental group and in its metabelian quotient. -/
noncomputable def retainedAbelianCoverEquiv
    (H : OpenSubgroup (MaxSolvQuot G 2))
    (hfirst : topDerivedTop G 1 ≤
      (H : Subgroup (MaxSolvQuot G 2)).comap (toMaxSolvQuot G 2)) :
    TopologicalAbelianization
        ((H : Subgroup (MaxSolvQuot G 2)).comap (toMaxSolvQuot G 2)) ≃ₜ*
      TopologicalAbelianization (H : Subgroup (MaxSolvQuot G 2)) :=
  abelianCoverSolvableQuotientEquiv 1 H hfirst

/-- On representatives the retained cover comparison is the original quotient map. -/
theorem retainedAbelianCoverEquiv_apply_mk
    (H : OpenSubgroup (MaxSolvQuot G 2))
    (hfirst : topDerivedTop G 1 ≤
      (H : Subgroup (MaxSolvQuot G 2)).comap (toMaxSolvQuot G 2))
    (x : (H : Subgroup (MaxSolvQuot G 2)).comap (toMaxSolvQuot G 2)) :
    retainedAbelianCoverEquiv H hfirst (TopologicalAbelianization.mk _ x) =
      TopologicalAbelianization.mk _
        (ContinuousMonoidHom.restrictPreimage (continuousToMaxSolvQuot G 2)
          (H : Subgroup (MaxSolvQuot G 2)) x) := rfl

/-- The actual retained cover comparison intertwines compatible actions. -/
theorem retainedAbelianCoverEquiv_natural
    (H : OpenSubgroup (MaxSolvQuot G 2))
    (hfirst : topDerivedTop G 1 ≤
      (H : Subgroup (MaxSolvQuot G 2)).comap (toMaxSolvQuot G 2))
    (a : ((H : Subgroup (MaxSolvQuot G 2)).comap (toMaxSolvQuot G 2)) ≃ₜ*
      ((H : Subgroup (MaxSolvQuot G 2)).comap (toMaxSolvQuot G 2)))
    (b : (H : Subgroup (MaxSolvQuot G 2)) ≃ₜ*
      (H : Subgroup (MaxSolvQuot G 2)))
    (hcomm : ∀ x,
      ContinuousMonoidHom.restrictPreimage (continuousToMaxSolvQuot G 2)
          (H : Subgroup (MaxSolvQuot G 2)) (a x) =
        b (ContinuousMonoidHom.restrictPreimage (continuousToMaxSolvQuot G 2)
          (H : Subgroup (MaxSolvQuot G 2)) x))
    (z : TopologicalAbelianization
      ((H : Subgroup (MaxSolvQuot G 2)).comap (toMaxSolvQuot G 2))) :
    retainedAbelianCoverEquiv H hfirst (TopologicalAbelianization.congr a z) =
      TopologicalAbelianization.congr b (retainedAbelianCoverEquiv H hfirst z) := by
  obtain ⟨x, rfl⟩ := TopologicalAbelianization.surjective_mk _ z
  rw [TopologicalAbelianization.congr_apply_mk, retainedAbelianCoverEquiv_apply_mk,
    retainedAbelianCoverEquiv_apply_mk, TopologicalAbelianization.congr_apply_mk, hcomm]

/-- A roots equation in the retained cover supplies its literal equation in
the actual cover abelianization, without a full-group roots lift. -/
theorem retainedAbelianCover_roots_equivariance
    (H : OpenSubgroup (MaxSolvQuot G 2))
    (hfirst : topDerivedTop G 1 ≤
      (H : Subgroup (MaxSolvQuot G 2)).comap (toMaxSolvQuot G 2))
    (a : ((H : Subgroup (MaxSolvQuot G 2)).comap (toMaxSolvQuot G 2)) ≃ₜ*
      ((H : Subgroup (MaxSolvQuot G 2)).comap (toMaxSolvQuot G 2)))
    (b : (H : Subgroup (MaxSolvQuot G 2)) ≃ₜ*
      (H : Subgroup (MaxSolvQuot G 2)))
    (hcomm : ∀ x,
      ContinuousMonoidHom.restrictPreimage (continuousToMaxSolvQuot G 2)
          (H : Subgroup (MaxSolvQuot G 2)) (a x) =
        b (ContinuousMonoidHom.restrictPreimage (continuousToMaxSolvQuot G 2)
          (H : Subgroup (MaxSolvQuot G 2)) x))
    {R : Type v} [Group R] (psi : R →* (H : Subgroup (MaxSolvQuot G 2)))
    (χ : R → R) (hcycl : ∀ t, psi (χ t) = b (psi t)) (t : R) :
    (retainedAbelianCoverEquiv H hfirst).symm
        (TopologicalAbelianization.mk _ (psi (χ t))) =
      TopologicalAbelianization.congr a
        ((retainedAbelianCoverEquiv H hfirst).symm
          (TopologicalAbelianization.mk _ (psi t))) := by
  apply (retainedAbelianCoverEquiv H hfirst).injective
  rw [ContinuousMulEquiv.apply_symm_apply,
    retainedAbelianCoverEquiv_natural H hfirst a b hcomm,
    ContinuousMulEquiv.apply_symm_apply, TopologicalAbelianization.congr_apply_mk, hcycl]

end ProCGroups.FiniteStepSolvableQuotients
