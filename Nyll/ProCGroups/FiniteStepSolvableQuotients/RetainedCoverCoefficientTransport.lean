/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteStepSolvableQuotients.RetainedProPAbelianCover
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualEquivalence

/-!
# Retained coefficients at the actual recovered-cover point

An actual cover-group identification and an actual embedding of the retained cover image
transport the proved coefficient equivalence. Its representative formula follows from the
original maps. This supplies the coefficient comparison used by the recovered arithmetic
action theorem.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FiniteStepSolvableQuotients

open ProCGroups.Abelian ProCGroups.ProC

universe u v

variable (p : ℕ) [Fact p.Prime]
variable {G Q K : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
variable [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
variable [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
variable [CompactSpace K] [T2Space K]
variable {B : Type v} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]

local instance compactOriginalCoverPreimage (π : G →ₜ* Q)
    (H : OpenSubgroup (MaxSolvQuot Q 2)) :
    CompactSpace (proPMetabelianCoverPreimage π H : Subgroup G) :=
  (proPMetabelianCoverPreimage π H).isClosed.isClosedEmbedding_subtypeVal.compactSpace

/-- Actual source-cover and target-image identifications transport the original
retained coefficient equivalence, with no new quotient or action assumptions. -/
noncomputable def retainedCoverCoefficientEquivOfIdentifications
    (π : G →ₜ* Q) (hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom)
    (H : OpenSubgroup (MaxSolvQuot Q 2))
    (hfirst : topDerivedTop Q 1 ≤
      (H : Subgroup (MaxSolvQuot Q 2)).comap (toMaxSolvQuot Q 2))
    (eCover : K ≃ₜ* (proPMetabelianCoverPreimage π H : Subgroup G))
    (eImage : (H : Subgroup (MaxSolvQuot Q 2)) ≃ₜ* B) :
    AbelianProPQuotient p K ≃ₜ* TopologicalAbelianization B :=
  (residualQuotientContinuousMulEquiv (FiniteGroupClass.pGroup_hereditary p)
    (TopologicalAbelianization.congr eCover)).trans
      ((retainedProPAbelianCoverEquiv p π hπ H hfirst).trans
        (TopologicalAbelianization.congr eImage))

omit [T2Space K] in
/-- The transported equivalence has the exact original representative formula
required by the recovered-cover cyclotomic action theorem. -/
theorem retainedCoverCoefficientEquivOfIdentifications_apply_mk
    (π : G →ₜ* Q) (hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom)
    (H : OpenSubgroup (MaxSolvQuot Q 2))
    (hfirst : topDerivedTop Q 1 ≤
      (H : Subgroup (MaxSolvQuot Q 2)).comap (toMaxSolvQuot Q 2))
    (eCover : K ≃ₜ* (proPMetabelianCoverPreimage π H : Subgroup G))
    (eImage : (H : Subgroup (MaxSolvQuot Q 2)) ≃ₜ* B) (x : K) :
    retainedCoverCoefficientEquivOfIdentifications p π hπ H hfirst eCover eImage
        (AbelianProPQuotient.mk p K x) =
      TopologicalAbelianization.mk B
        (eImage (proPMetabelianCoverProjection π H (eCover x))) := by
  change TopologicalAbelianization.congr eImage
    (retainedProPAbelianCoverEquiv p π hπ H hfirst
      (residualQuotientContinuousMulEquiv (FiniteGroupClass.pGroup_hereditary p)
        (TopologicalAbelianization.congr eCover)
        (QuotientGroup.mk' _ (TopologicalAbelianization.mk K x)))) = _
  rw [residualQuotientContinuousMulEquiv_apply_mk, TopologicalAbelianization.congr_apply_mk]
  change TopologicalAbelianization.congr eImage
    (retainedProPAbelianCoverEquiv p π hπ H hfirst
      (AbelianProPQuotient.mk p _ (eCover x))) = _
  rw [retainedProPAbelianCoverEquiv_apply_mk, TopologicalAbelianization.congr_apply_mk]

variable [T2Space B]

local instance compactRetainedCover (H : OpenSubgroup (MaxSolvQuot Q 2)) :
    CompactSpace (H : Subgroup (MaxSolvQuot Q 2)) :=
  H.isClosed.isClosedEmbedding_subtypeVal.compactSpace

/-- An injective original arithmetic inclusion identifies the retained cover
with its actual geometric image. Surjectivity is supplied by the original
pro-p and metabelian projections, not assumed for the image comparison. -/
noncomputable def retainedCoverImageEquiv
    (π : G →ₜ* Q) (hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom)
    (H : OpenSubgroup (MaxSolvQuot Q 2))
    (eCover : K ≃ₜ* (proPMetabelianCoverPreimage π H : Subgroup G))
    (j : (H : Subgroup (MaxSolvQuot Q 2)) →ₜ* B) (hj : Function.Injective j)
    (g : K →ₜ* B)
    (hsquare : ∀ x, g x = j (proPMetabelianCoverProjection π H (eCover x))) :
    (H : Subgroup (MaxSolvQuot Q 2)) ≃ₜ* g.toMonoidHom.range := by
  let f := (proPMetabelianCoverProjection π H).comp
    (ContinuousMonoidHom.toContinuousMonoidHom eCover)
  have hf : Function.Surjective f :=
    (ContinuousMonoidHom.restrictPreimage_surjective
      ((continuousToMaxSolvQuot Q 2).comp π)
      ((continuousToMaxSolvQuot_surjective Q 2).comp hπ.surjective_π)
      (H : Subgroup (MaxSolvQuot Q 2))).comp eCover.surjective
  have hmem (y : (H : Subgroup (MaxSolvQuot Q 2))) : j y ∈ g.toMonoidHom.range := by
    obtain ⟨x, hx⟩ := hf y
    exact ⟨x, (hsquare x).trans (congrArg j hx)⟩
  let q : (H : Subgroup (MaxSolvQuot Q 2)) →ₜ* g.toMonoidHom.range :=
    { toMonoidHom := j.toMonoidHom.codRestrict g.toMonoidHom.range hmem
      continuous_toFun := j.continuous.subtype_mk hmem }
  apply ContinuousMulEquiv.ofBijectiveCompactToT2 q.toMonoidHom q.continuous
  constructor
  · intro x y hxy
    exact hj (congrArg Subtype.val hxy)
  · intro y
    obtain ⟨x, hx⟩ := y.property
    exact ⟨f x, Subtype.ext ((hsquare x).symm.trans hx)⟩

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [IsTopologicalGroup B] in
/-- The actual image comparison retains the original arithmetic inclusion. -/
theorem retainedCoverImageEquiv_coe
    (π : G →ₜ* Q) (hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom)
    (H : OpenSubgroup (MaxSolvQuot Q 2))
    (eCover : K ≃ₜ* (proPMetabelianCoverPreimage π H : Subgroup G))
    (j : (H : Subgroup (MaxSolvQuot Q 2)) →ₜ* B) (hj : Function.Injective j)
    (g : K →ₜ* B)
    (hsquare : ∀ x, g x = j (proPMetabelianCoverProjection π H (eCover x)))
    (y : (H : Subgroup (MaxSolvQuot Q 2))) :
    (retainedCoverImageEquiv p π hπ H eCover j hj g hsquare y : B) = j y := rfl

omit [T2Space K] in
/-- The canonical coefficient equivalence lands in the actual retained
arithmetic image, with its representative formula derived from the original square. -/
theorem exists_retainedCoverCoefficientEquiv_actual_image
    (π : G →ₜ* Q) (hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom)
    (H : OpenSubgroup (MaxSolvQuot Q 2))
    (hfirst : topDerivedTop Q 1 ≤
      (H : Subgroup (MaxSolvQuot Q 2)).comap (toMaxSolvQuot Q 2))
    (eCover : K ≃ₜ* (proPMetabelianCoverPreimage π H : Subgroup G))
    (j : (H : Subgroup (MaxSolvQuot Q 2)) →ₜ* B) (hj : Function.Injective j)
    (g : K →ₜ* B)
    (hsquare : ∀ x, g x = j (proPMetabelianCoverProjection π H (eCover x))) :
    ∃ E : AbelianProPQuotient p K ≃ₜ* TopologicalAbelianization g.toMonoidHom.range,
      ∀ x, E (AbelianProPQuotient.mk p K x) =
        TopologicalAbelianization.mk _ (g.toMonoidHom.rangeRestrict x) := by
  let eImage := retainedCoverImageEquiv p π hπ H eCover j hj g hsquare
  let E := retainedCoverCoefficientEquivOfIdentifications p π hπ H hfirst eCover eImage
  refine ⟨E, ?_⟩
  intro x
  change retainedCoverCoefficientEquivOfIdentifications p π hπ H hfirst eCover eImage
    (AbelianProPQuotient.mk p K x) = _
  rw [retainedCoverCoefficientEquivOfIdentifications_apply_mk]
  apply congrArg (TopologicalAbelianization.mk _)
  apply Subtype.ext
  exact (retainedCoverImageEquiv_coe p π hπ H eCover j hj g hsquare _).trans
    (hsquare x).symm

omit [T2Space K] in
/-- The inverse retained coefficient class has the original value in every
abelian pro-p test group. For an open subgroup of the base abelianization,
this is exactly the candidate appearing in the all-open relative test. -/
theorem retainedCoverCoefficient_inverse_test_value
    (π : G →ₜ* Q) (hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom)
    (H : OpenSubgroup (MaxSolvQuot Q 2))
    (hfirst : topDerivedTop Q 1 ≤
      (H : Subgroup (MaxSolvQuot Q 2)).comap (toMaxSolvQuot Q 2))
    (eCover : K ≃ₜ* (proPMetabelianCoverPreimage π H : Subgroup G))
    {T : Type u} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [T2Space T]
    (t : (H : Subgroup (MaxSolvQuot Q 2)) →ₜ* T)
    (hT : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) T)
    (x : (H : Subgroup (MaxSolvQuot Q 2))) :
    let E := retainedCoverCoefficientEquivOfIdentifications p π hπ H hfirst eCover
      (ContinuousMulEquiv.refl (H : Subgroup (MaxSolvQuot Q 2)))
    AbelianProPQuotient.lift p
        (t.comp ((proPMetabelianCoverProjection π H).comp
          (ContinuousMonoidHom.toContinuousMonoidHom eCover))) hT
        (E.symm (TopologicalAbelianization.mk _ x)) = t x := by
  intro E
  obtain ⟨y, hy⟩ := AbelianProPQuotient.surjective_mk p K
    (E.symm (TopologicalAbelianization.mk _ x))
  have he := congrArg E hy
  rw [E.apply_symm_apply] at he
  have hformula := retainedCoverCoefficientEquivOfIdentifications_apply_mk
    p π hπ H hfirst eCover
    (ContinuousMulEquiv.refl (H : Subgroup (MaxSolvQuot Q 2))) y
  have hclasses : TopologicalAbelianization.mk _
      (proPMetabelianCoverProjection π H (eCover y)) =
        TopologicalAbelianization.mk _ x := hformula.symm.trans he
  have htest := congrArg (TopologicalAbelianization.lift t) hclasses
  rw [TopologicalAbelianization.lift_apply_mk,
    TopologicalAbelianization.lift_apply_mk] at htest
  rw [← hy, AbelianProPQuotient.lift_apply_mk]
  exact htest

omit [T2Space K] [T2Space B] in
/-- Passing from a retained cover to its actual arithmetic image leaves the
inverse original coefficient class unchanged. This calculation is independent
of the geometric construction of the cover. -/
theorem retainedCoverCoefficient_inverse_image
    (π : G →ₜ* Q) (hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom)
    (H : OpenSubgroup (MaxSolvQuot Q 2))
    (hfirst : topDerivedTop Q 1 ≤
      (H : Subgroup (MaxSolvQuot Q 2)).comap (toMaxSolvQuot Q 2))
    (eCover : K ≃ₜ* (proPMetabelianCoverPreimage π H : Subgroup G))
    (eImage : (H : Subgroup (MaxSolvQuot Q 2)) ≃ₜ* B)
    (y : (H : Subgroup (MaxSolvQuot Q 2))) :
    (retainedCoverCoefficientEquivOfIdentifications p π hπ H hfirst eCover eImage).symm
      (TopologicalAbelianization.mk _ (eImage y)) =
        (retainedCoverCoefficientEquivOfIdentifications p π hπ H hfirst eCover
          (ContinuousMulEquiv.refl _)).symm (TopologicalAbelianization.mk _ y) := by
  let Eimage := retainedCoverCoefficientEquivOfIdentifications p π hπ H hfirst eCover eImage
  let Eco := retainedCoverCoefficientEquivOfIdentifications p π hπ H hfirst eCover
    (ContinuousMulEquiv.refl (H : Subgroup (MaxSolvQuot Q 2)))
  obtain ⟨v, hv⟩ := AbelianProPQuotient.surjective_mk p K
    (Eco.symm (TopologicalAbelianization.mk _ y))
  have hc := congrArg Eco hv
  rw [Eco.apply_symm_apply] at hc
  change retainedCoverCoefficientEquivOfIdentifications p π hπ H hfirst eCover
    (ContinuousMulEquiv.refl _) (AbelianProPQuotient.mk p K v) = _ at hc
  rw [retainedCoverCoefficientEquivOfIdentifications_apply_mk] at hc
  have hm := congrArg (TopologicalAbelianization.congr eImage) hc
  rw [TopologicalAbelianization.congr_apply_mk,
    TopologicalAbelianization.congr_apply_mk] at hm
  apply Eimage.injective
  change Eimage (Eimage.symm (TopologicalAbelianization.mk _ (eImage y))) =
    Eimage (Eco.symm (TopologicalAbelianization.mk _ y))
  rw [Eimage.apply_symm_apply, ← hv]
  change _ = retainedCoverCoefficientEquivOfIdentifications p π hπ H hfirst
    eCover eImage (AbelianProPQuotient.mk p K v)
  rw [retainedCoverCoefficientEquivOfIdentifications_apply_mk]
  exact hm.symm

end ProCGroups.FiniteStepSolvableQuotients
